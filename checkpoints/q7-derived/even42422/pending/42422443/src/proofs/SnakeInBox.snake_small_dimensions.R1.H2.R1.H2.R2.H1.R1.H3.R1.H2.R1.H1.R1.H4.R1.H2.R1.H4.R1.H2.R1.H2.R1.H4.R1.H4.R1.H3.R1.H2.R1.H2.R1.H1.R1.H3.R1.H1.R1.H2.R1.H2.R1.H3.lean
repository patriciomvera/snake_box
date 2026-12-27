import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s31269 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3375413) (lf 15570108496) (lf 90119)) (node (lf 1319069) (lf 963883583041880142) (lf 1319069) (lf 1319069)) (node (lf 963883583311200390) (lf 8043645209526441345082) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 9076870068535266164902) (lf 1044909887320260616) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11476770955) (lf 3244397) (lf 9002902928456405270596) (lf 11476770955)) (node (lf 102815948431499) (lf 783705505637187600) (lf 102815948431499) (lf 102815948431499)) (node (lf 131405532717199) (lf 630578720997998600) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175194319) (lf 97865930522636) (lf 16175194319) (lf 16175194319))) (node (node (lf 10403094675) (lf 774704900767768604) (lf 10403094675) (lf 10403094675)) (node (lf 7852154901) (lf 85769960718364) (lf 7852154901) (lf 7852154901)) (node (lf 119311441748119) (lf 108858027065380) (lf 119311441748119) (lf 119311441748119)) (node (lf 113643749955258445950943288) (lf 846767993437601828) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14698373275) (lf 927837191689322542) (lf 14698373275) (lf 14698373275)) (node (lf 7010609527555859234970) (lf 819749695819005996) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827035) (lf 945863680263340100) (lf 1827035) (lf 1827035)) (node (lf 1958079) (lf 101166478721066) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1597587) (lf 3506497) (lf 134156257230956) (lf 1597587)) (node (lf 1466531) (lf 981902379597906006) (lf 1466531) (lf 1466531)) (node (lf 5436383241) (lf 1008911876090396736) (lf 5436383241) (lf 5436383241)) (node (lf 1080992019110461608) (lf 134149546344456) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 10537246859) (lf 3449251) (lf 990902974870585418) (lf 10537246859)) (node (lf 59927477723173) (lf 8265069165716397735952) (lf 59927477723173) (lf 59927477723173)) (node (lf 12396716473473078771728) (lf 1062924286098661384) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 132507192107241) (lf 1044912086343876620) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10537312389) (lf 963877533110681628) (lf 10537312389) (lf 10537312389)) (node (lf 31339772796967) (lf 7600842277067709333544) (lf 31339772796967) (lf 31339772796967)) (node (lf 66526963769431) (lf 14966669354) (lf 66526963769431) (lf 66526963769431)) (node (lf 16846315707) (lf 15570108452) (lf 16846315707) (lf 16846315707))) (node (node (lf 103914386186381) (lf 837769597188259894) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115557187757) (lf 927836086876094508) (lf 106115557187757) (lf 106115557187757)) (node (lf 1153045214564909216) (lf 122609103142986) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3219847) (lf 107764085456946) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10000375941) (lf 3440975) (lf 1098976173398556722) (lf 10000375941)) (node (lf 8486322024707295297670) (lf 123156242038880) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14698537163) (lf 8043744299713359953998) (lf 14698537163) (lf 14698537163)) (node (lf 16040943819) (lf 7305793433487435923464) (lf 16040943819) (lf 16040943819))) (node (node (lf 9731956875) (lf 105564055560256) (lf 9731956875) (lf 9731956875)) (node (lf 61026049810471) (lf 6715371533333206204444) (lf 61026049810471) (lf 61026049810471)) (node (lf 1089990970752647314) (lf 1062972117002059788) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16443662547) (lf 107762072190996) (lf 16443662547) (lf 16443662547))) (node (node (lf 14563860629) (lf 92369916166184) (lf 14563860629) (lf 14563860629)) (node (lf 9076653869361651826838) (lf 7600923341861002149928) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510733439179) (lf 1564752) (lf 121510733439179) (lf 121510733439179)) (node (lf 16443613405) (lf 972878680487821348) (lf 16443613405) (lf 16443613405))) (node (node (lf 270359) (lf 927843788759089210) (lf 270359) (lf 270359)) (node (lf 1564855) (lf 8855446056262632734764) (lf 1564855) (lf 1564855)) (node (lf 1990851) (lf 1062972121699680338) (lf 1990851) (lf 1990851)) (node (lf 3522833) (lf 127555697705016) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1122313) (lf 3277149) (lf 8707836081472738623544) (lf 1122313)) (node (lf 128105521160329) (lf 7895963147455695224848) (lf 128105521160329) (lf 128105521160329)) (node (lf 15906611341) (lf 131949449314388) (lf 15906611341) (lf 15906611341)) (node (lf 16175177957) (lf 9003056017858387312648) (lf 16175177957) (lf 16175177957))) (node (node (lf 10035389081661512728584) (lf 864780748316999696) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 133603213631667) (lf 8264925057125391384604) (lf 133603213631667) (lf 133603213631667)) (node (lf 48933972254741) (lf 1004418175557320724) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986896951) (lf 7969840197942238478356) (lf 7986896951) (lf 7986896951))) (node (node (lf 972878685320429716) (lf 94568939421740) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 12953526441) (lf 8265105207707556298792) (lf 12953526441) (lf 12953526441)) (node (lf 1567305453124878364) (lf 16375513183) (lf 1567305453124878364) (lf 1567305453124878364)) (node (lf 1007711) (lf 1062968266563715108) (lf 1007711) (lf 1007711))) (node (node (lf 1269903) (lf 107215269298240) (lf 1269903) (lf 1269903)) (node (lf 614467) (lf 1008901980485746734) (lf 614467) (lf 614467)) (node (lf 15638241477) (lf 6567707497755597504520) (lf 15638241477) (lf 15638241477)) (node (lf 3309861) (lf 127556503011396) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1138821) (lf 3424567) (lf 120960372670546) (lf 1138821)) (node (lf 1319057) (lf 1008919579315667022) (lf 1319057) (lf 1319057)) (node (lf 5436399685) (lf 927843783457488954) (lf 5436399685) (lf 5436399685)) (node (lf 8121032807) (lf 93467615510536) (lf 8121032807) (lf 8121032807))) (node (node (lf 11476885643) (lf 3285391) (lf 1062957271447371844) (lf 11476885643)) (node (lf 8633913991695816810658) (lf 7084369458605781860368) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1071978770998018190) (lf 12818907144) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16040911055) (lf 108861046964236) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161207443) (lf 783715955829489692) (lf 14161207443) (lf 14161207443)) (node (lf 3825508373) (lf 6420241649148895789096) (lf 3825508373) (lf 3825508373)) (node (lf 118211661586583) (lf 115455096930340) (lf 118211661586583) (lf 118211661586583)) (node (lf 113643749955257345633878072) (lf 882798990016725028) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 51129237020685) (lf 963865988708352046) (lf 51129237020685) (lf 51129237020685)) (node (lf 9224227823600260169882) (lf 819749698234925100) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332555800657) (lf 1044942872669577284) (lf 53332555800657) (lf 53332555800657)) (node (lf 8658034785) (lf 11409162282) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1409359877) (lf 3227973) (lf 7969822200036403380274) (lf 1409359877)) (node (lf 30239724216359) (lf 1080981571400237142) (lf 30239724216359) (lf 30239724216359)) (node (lf 7047159889) (lf 8265105220901695832128) (lf 7047159889) (lf 7047159889)) (node (lf 131957033566376) (lf 7453286321284087955464) (lf 131957033566376) (lf 131957033566376))) (node (node (lf 95118293082253) (lf 3187075) (lf 9003056061838852423768) (lf 95118293082253)) (node (lf 103915460059277) (lf 981863889644453904) (lf 103915460059277) (lf 103915460059277)) (node (lf 50033483997203) (lf 1004396184787566604) (lf 50033483997203) (lf 50033483997203)) (node (lf 132507124990184) (lf 8707836057283482812428) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 5838921751) (lf 1008913529384468508) (lf 5838921751) (lf 5838921751)) (node (lf 93696104730989123407855638) (lf 8855220874082240544808) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120901717) (lf 12819251250) (lf 8120901717) (lf 8120901717)) (node (lf 16846332141) (lf 846774590507466788) (lf 16846332141) (lf 16846332141))) (node (node (lf 103914654638221) (lf 927848737836482614) (lf 103914654638221) (lf 103914654638221)) (node (lf 12685107357) (lf 927836089292013612) (lf 12685107357) (lf 12685107357)) (node (lf 1892581) (lf 1044946171204460618) (lf 1892581) (lf 1892581)) (node (lf 3318163) (lf 120958225186866) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2617319431) (lf 3260753) (lf 7969840217733447778360) (lf 2617319431)) (node (lf 57727112241189) (lf 6346382602065745772560) (lf 57727112241189) (lf 57727112241189)) (node (lf 14698504331) (lf 8855446074954330406990) (lf 14698504331) (lf 14698504331)) (node (lf 15772246187) (lf 9002893888271801679880) (lf 15772246187) (lf 15772246187))) (node (node (lf 11745222795) (lf 734172510832263184) (lf 11745222795) (lf 11745222795)) (node (lf 131403384971431) (lf 7895963154052764991516) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327403610195) (lf 14966489108) (lf 64327403610195) (lf 64327403610195)) (node (lf 16846315731) (lf 115458653700116) (lf 16846315731) (lf 16846315731))) (node (node (lf 10805747849) (lf 1080956280485314600) (lf 10805747849) (lf 10805747849)) (node (lf 3825655849) (lf 8265006128515753967656) (lf 3825655849) (lf 3825655849)) (node (lf 9224371956933029675210) (lf 14497079384) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153058959936815324) (lf 972880879511109668) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 221199) (lf 963872585778118714) (lf 221199) (lf 221199)) (node (lf 11806492703664705601592) (lf 837765193840148526) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1876069) (lf 1062968266563772504) (lf 1876069) (lf 1876069)) (node (lf 3391773) (lf 108864268189756) (lf 3391773) (lf 3391773)))) (node (node (node (lf 92918464454791) (lf 3408225) (lf 882808886426894396) (lf 92918464454791)) (node (lf 1044936279962468488) (lf 6420241635954756255760) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 129757137682572) (lf 1008923972329013334) (lf 129757137682572) (lf 129757137682572)) (node (lf 16175177901) (lf 7969660049559096819724) (lf 16175177901) (lf 16175177901))) (node (node (lf 720655664502898824) (lf 89619862028304) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1089973376620322978) (lf 8855274910680699322396) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 64327672045589) (lf 1062972117538930708) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577781975) (lf 7969876226739257507860) (lf 16577781975) (lf 16577781975))) (node (node (lf 1269787) (lf 981891932693938220) (lf 1269787) (lf 1269787)) (node (lf 32439015923739) (lf 8855446054063609479208) (lf 32439015923739) (lf 32439015923739)) (node (lf 14832853149) (lf 1044932977064927282) (lf 14832853149) (lf 14832853149)) (node (lf 2105595) (lf 101166210285606) (lf 2105595) (lf 2105595))) (node (node (lf 1564823) (lf 981891934036115520) (lf 1564823) (lf 1564823)) (node (lf 1663171) (lf 1008901982096457774) (lf 1663171) (lf 1663171)) (node (lf 7047274567) (lf 7748299118475156291592) (lf 7047274567) (lf 7047274567)) (node (lf 3227943) (lf 13288210502) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1138823) (lf 3391803) (lf 127557845188696) (lf 1138823)) (node (lf 15100813457) (lf 117660831105108) (lf 15100813457) (lf 15100813457)) (node (lf 5973352519) (lf 1008908577555513402) (lf 5973352519) (lf 5973352519)) (node (lf 8121098345) (lf 107761266884616) (lf 8121098345) (lf 8121098345))) (node (node (lf 1155085) (lf 3482023) (lf 9002983993249698086980) (lf 1155085)) (node (lf 1417261) (lf 8264979093723850162192) (lf 1417261) (lf 1417261)) (node (lf 5436465169) (lf 1004411577682149384) (lf 5436465169) (lf 5436465169)) (node (lf 1974385) (lf 118756651761676) (lf 1974385) (lf 1974385))) (node (node (lf 7748434236364146507923) (lf 878304192388087836) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7852236837) (lf 7600833269868454576168) (lf 7852236837) (lf 7852236837)) (node (lf 9076798002144061571222) (lf 120952655151140) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8255266907) (lf 12616957988) (lf 8255266907) (lf 8255266907))) (node (node (lf 85837127537679366701088780) (lf 1008901980485435427) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 35738222026781) (lf 8264979109117012951084) (lf 35738222026781) (lf 35738222026781)) (node (lf 106390194929471084095471648) (lf 122608834707526) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8657838145) (lf 134151828045866) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 2483134469) (lf 3424585) (lf 7748479285549995622450) (lf 2483134469)) (node (lf 127005338443943) (lf 1080983764853276707) (lf 127005338443943) (lf 127005338443943)) (node (lf 12101532530699875680264) (lf 8855446067257749012544) (lf 12101532530699875680264) (lf 12101532530699875680264)) (node (lf 7315742795) (lf 8560090965708674318344) (lf 7315742795) (lf 7315742795))) (node (node (lf 11610988677) (lf 3383707) (lf 11610988677) (lf 11610988677)) (node (lf 103365704237196) (lf 8043744265628499492880) (lf 103365704237196) (lf 103365704237196)) (node (lf 102158438020455122562727954) (lf 1004413776973873164) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1990771) (lf 81369229459476) (lf 1990771) (lf 1990771))) (node (node (lf 1761431) (lf 774711505823563816) (lf 1761431) (lf 1761431)) (node (lf 135802102669491) (lf 8264961092519480180776) (lf 135802102669491) (lf 135802102669491)) (node (lf 1794139) (lf 12617244732) (lf 1794139) (lf 1794139)) (node (lf 16846266557) (lf 972875381952888868) (lf 16846266557) (lf 16846266557))) (node (node (lf 121508719730829) (lf 981891933365026870) (lf 121508719730829) (lf 121508719730829)) (node (lf 12684992669) (lf 1080958476085788716) (lf 12684992669) (lf 12684992669)) (node (lf 1876131) (lf 122610042732624) (lf 1876131) (lf 1876131)) (node (lf 3178765) (lf 103366441533496) (lf 3178765) (lf 3178765)))) (node (node (node (lf 10134560903) (lf 3293523) (lf 8560172056890246201400) (lf 10134560903)) (node (lf 31338833158153) (lf 8264843985735028801552) (lf 31338833158153) (lf 31338833158153)) (node (lf 15906463941) (lf 1008923970718318676) (lf 15906463941) (lf 15906463941)) (node (lf 13429734148749317144620) (lf 8560181037701221892104) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 13892968591) (lf 774708755769425936) (lf 13892968591) (lf 13892968591)) (node (lf 1071961176664260774) (lf 7084324429206577840156) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 51132995624981) (lf 882786897200971796) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121131123) (lf 129752305074196) (lf 8121131123) (lf 8121131123))) (node (node (lf 14563844233) (lf 783720904101576748) (lf 14563844233) (lf 14563844233)) (node (lf 66524279136297) (lf 7896134297435675148328) (lf 66524279136297) (lf 66524279136297)) (node (lf 9224371956382669815962) (lf 14967079004) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1126034063100707004) (lf 1062957271447273508) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 778255) (lf 1008913531397734458) (lf 778255) (lf 778255)) (node (lf 141300197728441) (lf 864786791604420654) (lf 141300197728441) (lf 141300197728441)) (node (lf 7852630117) (lf 1062977062656868447) (lf 7852630117) (lf 7852630117)) (node (lf 3359007) (lf 127555966140476) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11342520453) (lf 3514795) (lf 1044938474622943292) (lf 11342520453)) (node (lf 32438747504683) (lf 7600833256674315042832) (lf 32438747504683) (lf 32438747504683)) (node (lf 44535523139655) (lf 1080987063925211232) (lf 44535523139655) (lf 44535523139655)) (node (lf 1957999) (lf 882782497342259212) (lf 1957999) (lf 1957999))) (node (node (lf 87970662170760) (lf 981891930814890000) (lf 87970662170760) (lf 87970662170760)) (node (lf 3825623077) (lf 864776898415689756) (lf 3825623077) (lf 3825623077)) (node (lf 48934106587207) (lf 122606955348004) (lf 48934106587207) (lf 48934106587207)) (node (lf 66528440393817) (lf 1044916484390387732) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 10537361555) (lf 1080971124496269356) (lf 10537361555) (lf 10537361555)) (node (lf 94905178124558541550600218) (lf 6862972516317008347180) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101304989) (lf 1004418177973239864) (lf 15101304989) (lf 15101304989)) (node (lf 2105535) (lf 118758396592166) (lf 2105535) (lf 2105535))) (node (node (lf 8191210140627507527822) (lf 1008913531800387648) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15369543813) (lf 864791192066850870) (lf 15369543813) (lf 15369543813)) (node (lf 16577798375) (lf 9002677715489687502856) (lf 16577798375) (lf 16577798375)) (node (lf 3162411) (lf 129755660517446) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1204363) (lf 3375425) (lf 129757136912476) (lf 1204363)) (node (lf 319523) (lf 123158389325908) (lf 319523) (lf 319523)) (node (lf 5973270537) (lf 8265069192104676802624) (lf 5973270537) (lf 5973270537)) (node (lf 108807751488355205487820840) (lf 118756383326216) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 9887652997285959254020) (lf 3252619) (lf 1062958370958999622) (lf 9887652997285959254020)) (node (lf 33538124898317) (lf 8855301925681393827856) (lf 33538124898317) (lf 33538124898317)) (node (lf 7584096337) (lf 945830694914506760) (lf 7584096337) (lf 7584096337)) (node (lf 13577312605488510992464) (lf 134149814779916) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 46731190509573) (lf 927848736091652124) (lf 46731190509573) (lf 46731190509573)) (node (lf 11363716799950966112292) (lf 8264916056523206393896) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 53332287348821) (lf 129757338239012) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056427) (lf 655396) (lf 2056427) (lf 2056427))) (node (node (lf 85837127663781805736230924) (lf 1080959579020197934) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4362575917) (lf 8043645201829859950636) (lf 4362575917) (lf 4362575917)) (node (lf 1153045214564942040) (lf 990900776048754758) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 17248952545) (lf 8707746001783609655338) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 4630814725) (lf 3293515) (lf 9002857882564526833714) (lf 4630814725)) (node (lf 6715398561535624495238) (lf 119857707155546) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12175256455500754599946) (lf 981897974504915022) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040960235) (lf 7231970428395444469768) (lf 16040960235) (lf 16040960235))) (node (node (lf 1140973575) (lf 3539327) (lf 1140973575) (lf 1140973575)) (node (lf 1062952877763674252) (lf 8855446040869469945872) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 133605092909203) (lf 972854491702034444) (lf 133605092909203) (lf 133605092909203)) (node (lf 7986896947) (lf 93468420816916) (lf 7986896947) (lf 7986896947))) (node (node (lf 14429642887) (lf 878301994170105896) (lf 14429642887) (lf 14429642887)) (node (lf 135801968418983) (lf 837761895305265192) (lf 135801968418983) (lf 135801968418983)) (node (lf 51133398212635) (lf 13289119814) (lf 51133398212635) (lf 51133398212635)) (node (lf 17248985277) (lf 882806686598234148) (lf 17248985277) (lf 17248985277))) (node (node (lf 8117414157133615939724) (lf 1080971125167358006) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 516151) (lf 8855401020266358947884) (lf 516151) (lf 516151)) (node (lf 1892515) (lf 972892974609006674) (lf 1892515) (lf 1892515)) (node (lf 3375377) (lf 12348686392) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13355835527) (lf 3490135) (lf 972878680488017976) (lf 13355835527)) (node (lf 10920940896786378440712) (lf 6862945479326081286160) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 15906463885) (lf 1080983764853276756) (lf 15906463885) (lf 15906463885)) (node (lf 16175177963) (lf 1044909887320621064) (lf 16175177963) (lf 16175177963))) (node (node (lf 10035172900632860393480) (lf 819744752043212816) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1466419) (lf 8855211860285916020764) (lf 1466419) (lf 1466419)) (node (lf 51133264076869) (lf 909808494965243924) (lf 51133264076869) (lf 51133264076869)) (node (lf 2023543) (lf 801722102901522452) (lf 2023543) (lf 2023543))) (node (node (lf 14564139169) (lf 864785697394393132) (lf 14564139169) (lf 14564139169)) (node (lf 66524816023593) (lf 1008898681950863400) (lf 66524816023593) (lf 66524816023593)) (node (lf 51133398294557) (lf 15839256684) (lf 51133398294557) (lf 51133398294557)) (node (lf 1056879) (lf 1098987168514752548) (lf 1056879) (lf 1056879))) (node (node (lf 1319055) (lf 107214866939962) (lf 1319055) (lf 1319055)) (node (lf 1153027620231151776) (lf 927837186387722286) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7852564517) (lf 7305541231908302716936) (lf 7852564517) (lf 7852564517)) (node (lf 3178789) (lf 13153992772) (lf 3178789) (lf 3178789)))) (node (node (node (lf 5033271307) (lf 3309923) (lf 891820483728162884) (lf 5033271307)) (node (lf 90068884532266470469812234) (lf 8855211853688846254096) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 100949364644900102929432590) (lf 107764958093380) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584210991) (lf 93467883945996) (lf 7584210991) (lf 7584210991))) (node (node (lf 3422724115) (lf 1080971122617221136) (lf 3422724115) (lf 3422724115)) (node (lf 4094058517) (lf 963856087936303132) (lf 4094058517) (lf 4094058517)) (node (lf 103367511432038939215151126) (lf 122607894986788) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66528306077753) (lf 9002983966861419020308) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12550627475) (lf 878301994572759086) (lf 12550627475) (lf 12550627475)) (node (lf 103916399583387) (lf 8264925065921484406828) (lf 103916399583387) (lf 103916399583387)) (node (lf 778331) (lf 1044938474623066172) (lf 778331) (lf 778331)) (node (lf 2023663) (lf 9002812839971183280166) (lf 2023663) (lf 2023663))) (node (node (lf 6509830173) (lf 105564055994432) (lf 6509830173) (lf 6509830173)) (node (lf 5302181895) (lf 963870383869182006) (lf 5302181895) (lf 5302181895)) (node (lf 16040911015) (lf 846751500763168776) (lf 16040911015) (lf 16040911015)) (node (lf 3457325) (lf 127556905664586) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 155659) (lf 3391797) (lf 15838576720) (lf 155659)) (node (lf 10805813393) (lf 981897979403911246) (lf 10805813393) (lf 10805813393)) (node (lf 1035941177349128326) (lf 8265006138411358617658) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1908841) (lf 1098953083654012936) (lf 1908841) (lf 1908841))) (node (node (lf 13624254603) (lf 3260781) (lf 945863679390908484) (lf 13624254603)) (node (lf 102816082649227) (lf 8264925050528321617936) (lf 102816082649227) (lf 102816082649227)) (node (lf 1071978770998051014) (lf 666607518017028104) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16175194287) (lf 101164465455116) (lf 16175194287) (lf 16175194287))) (node (node (lf 12013707411) (lf 774708756574732316) (lf 12013707411) (lf 12013707411)) (node (lf 4094107685) (lf 8265123215508996046876) (lf 4094107685) (lf 4094107685)) (node (lf 135804250415303) (lf 111057050353700) (lf 135804250415303) (lf 135804250415303)) (node (lf 113643749955258445950812216) (lf 1098969576328445988) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 8043618171440365453450) (lf 927848737299611694) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9224227824150620029098) (lf 8043600165833586163756) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1827031) (lf 1004418178778546244) (lf 1827031) (lf 1827031)) (node (lf 9445859000902036996286) (lf 103365502009386) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 7158066364012550996100) (lf 3522881) (lf 6936804531906789441586) (lf 7158066364012550996100)) (node (lf 3020234789) (lf 1008923975214694486) (lf 3020234789) (lf 3020234789)) (node (lf 7047159877) (lf 1080969471202066496) (lf 7047159877) (lf 7047159877)) (node (lf 1080992019110461608) (lf 6789203534629336137736) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 11610988683) (lf 3473785) (lf 1099005860212703312) (lf 11610988683)) (node (lf 59926403915789) (lf 8855364976076177129488) (lf 59926403915789) (lf 59926403915789)) (node (lf 1728595) (lf 1062972116733624328) (lf 1728595) (lf 1728595)) (node (lf 141303419347177) (lf 1062926485121794060) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 85771907383428) (lf 981874339434151964) (lf 85771907383428) (lf 85771907383428)) (node (lf 30239992635415) (lf 783718699776720936) (lf 30239992635415) (lf 30239992635415)) (node (lf 8120901719) (lf 882798991828877354) (lf 8120901719) (lf 8120901719)) (node (lf 16846250203) (lf 15838576676) (lf 16846250203) (lf 16846250203))) (node (node (lf 88521223348365) (lf 864791194952532022) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115557187741) (lf 8043708252224643252268) (lf 106115557187741) (lf 106115557187741)) (node (lf 876645) (lf 1004418179181199434) (lf 876645) (lf 876645)) (node (lf 3227907) (lf 111062620389426) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13221601413) (lf 3457359) (lf 8560262125584258891826) (lf 13221601413)) (node (lf 1384489) (lf 123158389522528) (lf 1384489) (lf 1384489)) (node (lf 15772278987) (lf 8265105228598277226574) (lf 15772278987) (lf 15772278987)) (node (lf 16040943787) (lf 882780299124572168) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731956871) (lf 117660831105059) (lf 9731956871) (lf 9731956871)) (node (lf 11142328850567594852366) (lf 6862945485923151052828) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8929206034056095482002) (lf 81370236092436) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16443662515) (lf 108861583835156) (lf 16443662515) (lf 16443662515))) (node (node (lf 12416376969) (lf 107213658685480) (lf 12416376969) (lf 12416376969)) (node (lf 9076653868811560468630) (lf 864783493069537320) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510733439131) (lf 778320) (lf 121510733439131) (lf 121510733439131)) (node (lf 16443613373) (lf 1044936275599491108) (lf 16443613373) (lf 16443613373))) (node (node (lf 270351) (lf 927848738104918074) (lf 270351) (lf 270351)) (node (lf 1564847) (lf 1008900882584829996) (lf 1564847) (lf 1564847)) (node (lf 1990819) (lf 1099000918718709842) (lf 1990819) (lf 1990819)) (node (lf 3227925) (lf 129754720993336) (lf 3227925) (lf 3227925)))) (node (node (node (lf 2751602697) (lf 3293533) (lf 9002983986652628320312) (lf 2751602697)) (node (lf 101166412513416) (lf 8264898028930557345808) (lf 101166412513416) (lf 101166412513416)) (node (lf 129757137682628) (lf 8265123247394833252438) (lf 129757137682628) (lf 129757137682628)) (node (lf 16175177957) (lf 666609713080860684) (lf 16175177957) (lf 16175177957))) (node (node (lf 10035389081661512712200) (lf 878307490117713936) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 133602945163411) (lf 8855220867485170778140) (lf 133602945163411) (lf 133602945163411)) (node (lf 64327403610133) (lf 972858889748545556) (lf 64327403610133) (lf 64327403610133)) (node (lf 7986667575) (lf 7305793440084505690132) (lf 7986667575) (lf 7986667575))) (node (node (lf 972878684649324680) (lf 107213927120940) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 105565532897448) (lf 8855401018067335692328) (lf 105565532897448) (lf 105565532897448)) (node (lf 15101305051) (lf 860288695843356722) (lf 15101305051) (lf 15101305051)) (node (lf 974959) (lf 1098997064119549988) (lf 974959) (lf 974959))) (node (node (lf 1564827) (lf 963875884313002048) (lf 1564827) (lf 1564827)) (node (lf 680003) (lf 1080959575597416494) (lf 680003) (lf 680003)) (node (lf 16443613413) (lf 7231790284410349322248) (lf 16443613413) (lf 16443613413)) (node (lf 3326245) (lf 129755526299716) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1204357) (lf 3506487) (lf 127557442535506) (lf 1204357)) (node (lf 1581217) (lf 1080977171206242382) (lf 1581217) (lf 1581217)) (node (lf 5973270597) (lf 8043708259921224646714) (lf 5973270597) (lf 5973270597)) (node (lf 66528037642341) (lf 97865662087176) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 13624369291) (lf 3375473) (lf 1098986069003206724) (lf 13624369291)) (node (lf 8633859947400709554314) (lf 8264961079325340647440) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8781650092016033906830) (lf 14966390792) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040911023) (lf 111060070252556) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013756563) (lf 878297595318222876) (lf 12013756563) (lf 12013756563)) (node (lf 7852204069) (lf 6715389554328785485864) (lf 7852204069) (lf 7852204069)) (node (lf 135804116164759) (lf 122609640030244) (lf 135804116164759) (lf 135804116164759)) (node (lf 2056315) (lf 93463857414180) (lf 2056315) (lf 2056315))) (node (node (lf 51131384569877) (lf 963877534318641198) (lf 51131384569877) (lf 51131384569877)) (node (lf 1548349) (lf 7084387488397454164012) (lf 1548349) (lf 1548349)) (node (lf 106390194929471084095537232) (lf 1062957271447494724) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 8658034753) (lf 118758665027626) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 2483101701) (lf 3260741) (lf 8707691962986127622194) (lf 2483101701)) (node (lf 88859811120682653817520134) (lf 117660831383638) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5973352457) (lf 963875881427320896) (lf 5973352457) (lf 5973352457)) (node (lf 1925227) (lf 801715505831755784) (lf 1925227) (lf 1925227))) (node (node (lf 10537279629) (lf 3219847) (lf 9003074085033454960744) (lf 10537279629)) (node (lf 130304812884139) (lf 1008885487811330064) (lf 130304812884139) (lf 130304812884139)) (node (lf 63228026216531) (lf 12818939916) (lf 63228026216531) (lf 63228026216531)) (node (lf 140753663541484) (lf 9932406804) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1237139) (lf 1080953531236483100) (lf 1237139) (lf 1237139)) (node (lf 93696104730989123407757334) (lf 7084369471799921393704) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8120967257) (lf 12819300408) (lf 8120967257) (lf 8120967257)) (node (lf 16846332125) (lf 882803388063301668) (lf 16846332125) (lf 16846332125))) (node (node (lf 103914386137229) (lf 107214598209590) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115557073053) (lf 963864884029325356) (lf 106115557073053) (lf 106115557073053)) (node (lf 1925349) (lf 1062972121162809418) (lf 1925349) (lf 1925349)) (node (lf 3326211) (lf 127555295051826) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4764803079) (lf 3162451) (lf 9002857885863061717048) (lf 4764803079)) (node (lf 31338833174537) (lf 6420169578360718196752) (lf 31338833174537) (lf 31338833174537)) (node (lf 15772246155) (lf 1008919574282502222) (lf 15772246155) (lf 15772246155)) (node (lf 9224444023324234301610) (lf 891787498379329544) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13892706443) (lf 878287698908119056) (lf 13892706443) (lf 13892706443)) (node (lf 131403384971407) (lf 8855193845887406506012) (lf 131403384971407) (lf 131403384971407)) (node (lf 48933972369429) (lf 860285395295158292) (lf 48933972369429) (lf 48933972369429)) (node (lf 16846315699) (lf 118757188632596) (lf 16846315699) (lf 16846315699))) (node (node (lf 12416458901) (lf 1080971124227833896) (lf 12416458901) (lf 12416458901)) (node (lf 8120639543) (lf 8855301938875533361192) (lf 8120639543) (lf 8120639543)) (node (lf 8191345281055680184474) (lf 14496292952) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1153058959936815292) (lf 1044938474622779428) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 778267) (lf 981886984287633466) (lf 778267) (lf 778267)) (node (lf 96718788228421268288241696) (lf 8264979110216524578862) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315726437) (lf 1062972122102333528) (lf 7315726437) (lf 7315726437)) (node (lf 3473693) (lf 12617121852) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11342520455) (lf 3440993) (lf 8560172059089269456956) (lf 11342520455)) (node (lf 1044936279962468488) (lf 6715389541134645952528) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1062970471896088716) (lf 8855446081551400173658) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 1941733) (lf 9002677717688710758412) (lf 1941733) (lf 1941733))) (node (node (lf 720655664502898824) (lf 107212048072720) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1089971177395601554) (lf 864776895999770652) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 64327135043605) (lf 1098983322371915796) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577781943) (lf 891794095449096212) (lf 16577781943) (lf 16577781943))) (node (node (lf 3959660571) (lf 1008900885470511148) (lf 3959660571) (lf 3959660571)) (node (lf 67623924949035) (lf 1008898683561574440) (lf 67623924949035) (lf 67623924949035)) (node (lf 14832853149) (lf 1062954527366152242) (lf 14832853149) (lf 14832853149)) (node (lf 2105591) (lf 103365233573926) (lf 2105591) (lf 2105591))) (node (node (lf 1826967) (lf 1008911876090232867) (lf 1826967) (lf 1826967)) (node (lf 1728707) (lf 1080959576134516782) (lf 1728707) (lf 1728707)) (node (lf 7047274535) (lf 7969660047360073564168) (lf 7047274535) (lf 7047274535)) (node (lf 3326247) (lf 118760544075846) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1204359) (lf 3440955) (lf 129756868477016) (lf 1204359)) (node (lf 15101075617) (lf 119857706909780) (lf 15101075617) (lf 15101075617)) (node (lf 7047094343) (lf 1008908579166224442) (lf 7047094343) (lf 7047094343)) (node (lf 66528037642281) (lf 108860778528776) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 15944059559941) (lf 3506545) (lf 9003056050843736145988) (lf 15944059559941)) (node (lf 33538124898341) (lf 864770298930003984) (lf 33538124898341) (lf 33538124898341)) (node (lf 62128917192783) (lf 909801897895477256) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856946257) (lf 120955675049996) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1220629) (lf 864780749122306076) (lf 1220629) (lf 1220629)) (node (lf 7852236821) (lf 774711500521963560) (lf 7852236821) (lf 7852236821)) (node (lf 9076798002144061472918) (lf 122610311200804) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8255266875) (lf 13153894436) (lf 8255266875) (lf 8255266875))) (node (node (lf 85837127663781805736280084) (lf 1008901984982138926) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4094124077) (lf 8855274919476792344620) (lf 4094124077) (lf 4094124077)) (node (lf 106390194929471083827036192) (lf 945864779774967878) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 2105585) (lf 6789203553321033809962) (lf 2105585) (lf 2105585)))) (node (node (node (lf 4630618117) (lf 3162443) (lf 7969840214434912895026) (lf 4630618117)) (node (lf 100616656707719) (lf 1080983768276009050) (lf 100616656707719) (lf 100616656707719)) (node (lf 1663051) (lf 1008911877701107776) (lf 1663051) (lf 1663051)) (node (lf 7315742763) (lf 8707664918298619166728) (lf 7315742763) (lf 7315742763))) (node (node (lf 11611119757) (lf 3441023) (lf 11611119757) (lf 11611119757)) (node (lf 129754989961386) (lf 8265105194513416765456) (lf 129754989961386) (lf 129754989961386)) (node (lf 102158438020456222074355730) (lf 122604942393356) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7852679251) (lf 972858889278357524) (lf 7852679251) (lf 7852679251))) (node (node (lf 12282159251) (lf 878296496611885096) (lf 12282159251) (lf 12282159251)) (node (lf 101717107859607) (lf 8855256902879259574312) (lf 101717107859607) (lf 101717107859607)) (node (lf 51133398278219) (lf 13154902084) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846135485) (lf 1044932977064558628) (lf 16846135485) (lf 16846135485))) (node (node (lf 6936696433977169445004) (lf 1008906383028650038) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 864795044787617948) (lf 94566053740588) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1925351) (lf 127556167467088) (lf 1925351) (lf 1925351)) (node (lf 3244301) (lf 107764488110136) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11208302727) (lf 3391829) (lf 9002893914660080746552) (lf 11208302727)) (node (lf 57728185999397) (lf 8855139796094808195088) (lf 57728185999397) (lf 57728185999397)) (node (lf 13624713357) (lf 1080981565829988436) (lf 13624713357) (lf 13624713357)) (node (lf 1639371844329750572) (lf 9002902895471056437256) (lf 1639371844329750572) (lf 1639371844329750572))) (node (node (lf 7600842263877932630150) (lf 878296495001272336) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1071961176664260750) (lf 7600833263271384809500) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327135158341) (lf 1004410478975811604) (lf 64327135158341) (lf 64327135158341)) (node (lf 8121131093) (lf 134150351650836) (lf 8121131093) (lf 8121131093))) (node (node (lf 14564139157) (lf 819749701120606252) (lf 14564139157) (lf 14564139157)) (node (lf 4362543145) (lf 8265069178910537269288) (lf 4362543145) (lf 4362543145)) (node (lf 1810525) (lf 15570108479) (lf 1810525) (lf 1810525)) (node (lf 1153055660864929980) (lf 1098986069003108388) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 86441664369572614215221262) (lf 1080966176089964602) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 869299194305118368) (lf 8265006131814288850990) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7315693637) (lf 5460866824533992112136) (lf 7315693637) (lf 7315693637)) (node (lf 3473695) (lf 129754989428796) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11342585993) (lf 3539297) (lf 8117540273311982485564) (lf 11342585993)) (node (lf 32438747488267) (lf 774698306382430224) (lf 32438747488267) (lf 32438747488267)) (node (lf 61028331806795) (lf 105013293342740) (lf 61028331806795) (lf 61028331806795)) (node (lf 7584211051) (lf 76971182948364) (lf 7584211051) (lf 7584211051))) (node (node (lf 87970662154376) (lf 1008895936393117712) (lf 87970662154376) (lf 87970662154376)) (node (lf 3825623061) (lf 927827290783072284) (lf 3825623061) (lf 3825623061)) (node (lf 65426915254355) (lf 1564708) (lf 65426915254355) (lf 65426915254355)) (node (lf 66528440295481) (lf 1098959680724140052) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10537361547) (lf 94568939716652) (lf 10537361547) (lf 10537361547)) (node (lf 103916399648939) (lf 7084333445201925619756) (lf 103916399648939) (lf 103916399648939)) (node (lf 1810589) (lf 1044936275599810616) (lf 1810589) (lf 1810589)) (node (lf 2056439) (lf 120957419880486) (lf 2056439) (lf 2056439))) (node (node (lf 1318945) (lf 1080969474624847936) (lf 1318945) (lf 1318945)) (node (lf 125357547602052) (lf 8265069186607118663734) (lf 125357547602052) (lf 125357547602052)) (node (lf 15638257863) (lf 9127100424) (lf 15638257863) (lf 15638257863)) (node (lf 3244331) (lf 134153707094086) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1335435) (lf 3408193) (lf 134155183489116) (lf 1335435)) (node (lf 352291) (lf 131952334995540) (lf 352291) (lf 352291)) (node (lf 7047012361) (lf 927847084408291392) (lf 7047012361) (lf 7047012361)) (node (lf 132506789404841) (lf 120955406614536) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 86321394720907) (lf 3375481) (lf 1098987168514834502) (lf 86321394720907)) (node (lf 59927477723179) (lf 864770301345923088) (lf 59927477723179) (lf 59927477723179)) (node (lf 6510223377) (lf 972852292678778888) (lf 6510223377) (lf 6510223377)) (node (lf 13577380161132323242064) (lf 7969840193544191967244) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 5704491029) (lf 89620667334684) (lf 5704491029) (lf 5704491029)) (node (lf 11363716799950966112276) (lf 8855211866882985787432) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 5973401685) (lf 134155384815652) (lf 5973401685) (lf 5973401685)) (node (lf 2056411) (lf 14093533220) (lf 2056411) (lf 2056411))) (node (node (lf 86322065875085) (lf 1080971124630487086) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362575901) (lf 8265006130714777223212) (lf 4362575901) (lf 4362575901)) (node (lf 1013431976714764448) (lf 1044943972181205062) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 17248952513) (lf 1062942977796210730) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 9463472261) (lf 3342667) (lf 7969885250431186681906) (lf 9463472261)) (node (lf 8486322024707362447522) (lf 119859854639194) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12175328513094792527882) (lf 1008919572671791182) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16846266603) (lf 846751502105542664) (lf 16846266603) (lf 16846266603))) (node (node (lf 3154255887) (lf 89619861889040) (lf 3154255887) (lf 3154255887)) (node (lf 129754989961356) (lf 1008885489422041104) (lf 129754989961356) (lf 129754989961356)) (node (lf 1089990970954113218) (lf 1004421473555382284) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 7718199347) (lf 97866467393556) (lf 7718199347) (lf 7718199347))) (node (node (lf 14429905047) (lf 837761900606865448) (lf 14429905047) (lf 14429905047)) (node (lf 7010591510958326464662) (lf 7896044225443127574568) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 67626072694859) (lf 14966898758) (lf 67626072694859) (lf 67626072694859)) (node (lf 17248919773) (lf 891813885987192868) (lf 17248919773) (lf 17248919773))) (node (node (lf 8117414155484147122316) (lf 100066497855542) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 516143) (lf 963864886311043116) (lf 516143) (lf 516143)) (node (lf 1990891) (lf 1004421478253002834) (lf 1990891) (lf 1990891)) (node (lf 3408145) (lf 115461069619256) (lf 3408145) (lf 3408145)))) (node (node (node (lf 11208417415) (lf 3359067) (lf 1044936275599687736) (lf 11208417415)) (node (lf 101716168335497) (lf 7084306408210998558736) (lf 101716168335497) (lf 101716168335497)) (node (lf 15906611397) (lf 119854821228628) (lf 15906611397) (lf 15906611397)) (node (lf 16175177963) (lf 1062924286098538504) (lf 16175177963) (lf 16175177963))) (node (node (lf 82209907356971112272592904) (lf 878301992559493136) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 3959873587) (lf 774704905868115996) (lf 3959873587) (lf 3959873587)) (node (lf 64327672078421) (lf 1004413777510744084) (lf 64327672078421) (lf 64327672078421)) (node (lf 8121147495) (lf 7969795161945964691476) (lf 8121147495) (lf 8121147495))) (node (node (lf 14564139145) (lf 878307491996762156) (lf 14564139145) (lf 14564139145)) (node (lf 106115288719529) (lf 1080956277062533160) (lf 106115288719529) (lf 106115288719529)) (node (lf 53332555767837) (lf 15838576735) (lf 53332555767837) (lf 53332555767837)) (node (lf 1056863) (lf 129749620490276) (lf 1056863) (lf 1056863))) (node (node (lf 1564833) (lf 927847087293972544) (lf 1564833) (lf 1564833)) (node (lf 1153027620231119008) (lf 8265069182209072152622) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 6778560549) (lf 666607514057605128) (lf 6778560549) (lf 6778560549)) (node (lf 3195173) (lf 115461874925636) (lf 3195173) (lf 3195173)))) (node (node (node (lf 5033517067) (lf 3342691) (lf 7969885260326791331908) (lf 5033517067)) (node (lf 102816082665643) (lf 774698308798349328) (lf 102816082665643) (lf 102816082665643)) (node (lf 100949364644899552838074382) (lf 115461539487826) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7449731119) (lf 6936741460621285212172) (lf 7449731119) (lf 7449731119))) (node (node (lf 5570207763) (lf 89619862323216) (lf 5570207763) (lf 5570207763)) (node (lf 7852236851) (lf 981870486714220572) (lf 7852236851) (lf 7852236851)) (node (lf 103367511432038939215052822) (lf 103360468844580) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66528305946681) (lf 9003056024455457079316) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14698111123) (lf 837765199141748782) (lf 14698111123) (lf 14698111123)) (node (lf 138001394393259) (lf 783720901215895596) (lf 138001394393259) (lf 138001394393259)) (node (lf 778327) (lf 891820484734795844) (lf 778327) (lf 778327)) (node (lf 2023647) (lf 846767994779959334) (lf 2023647) (lf 2023647))) (node (node (lf 4362346513) (lf 107215269593152) (lf 4362346513) (lf 4362346513)) (node (lf 127008023109831) (lf 8265123229802647207990) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577781959) (lf 891787497707962376) (lf 16577781959) (lf 16577781959)) (node (lf 3359023) (lf 14093533264) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3424565) (lf 16375513168) (lf 77978150488493595035746308)) (node (lf 12953329821) (lf 981897981551394894) (lf 12953329821) (lf 12953329821)) (node (lf 1035945575395639430) (lf 8855301948771138011194) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 66528037642343) (lf 91268592222216) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 11476787339) (lf 3309933) (lf 972885277557784644) (lf 11476787339)) (node (lf 129204361715851) (lf 8855220860888101011472) (lf 129204361715851) (lf 129204361715851)) (node (lf 999912930287337614) (lf 1004384089891045384) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16040943823) (lf 103363488743436) (lf 16040943823) (lf 16040943823))) (node (node (lf 14161191059) (lf 774704902311346204) (lf 14161191059) (lf 14161191059)) (node (lf 4094107669) (lf 8855446047466539712540) (lf 4094107669) (lf 4094107669)) (node (lf 119311441649815) (lf 122609103093796) (lf 119311441649815) (lf 119311441649815)) (node (lf 113643491687329514818043960) (lf 11408850980) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1286173) (lf 95668451049518) (lf 1286173) (lf 1286173)) (node (lf 9224227824150620029082) (lf 8264961094718503436332) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1827023) (lf 972885278027612228) (lf 1827023) (lf 1827023)) (node (lf 2105473) (lf 107763548586026) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1089541) (lf 3547567) (lf 7231952437086679138354) (lf 1089541)) (node (lf 88255274378863047984037892) (lf 1008923977362178134) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5973254153) (lf 105561170018368) (lf 5973254153) (lf 5973254153)) (node (lf 128108541542568) (lf 7231925392399170682888) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 95117487743109) (lf 3506553) (lf 9002984000946279481426) (lf 95117487743109)) (node (lf 59927477723149) (lf 927820696129224720) (lf 59927477723149) (lf 59927477723149)) (node (lf 50033618231379) (lf 666609717040283660) (lf 50033618231379) (lf 50033618231379)) (node (lf 1153054011731837160) (lf 1098955282677628940) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1237015) (lf 981891931620196380) (lf 1237015) (lf 1237015)) (node (lf 65424633258023) (lf 7895990182247599030312) (lf 65424633258023) (lf 65424633258023)) (node (lf 6510288981) (lf 1044928579018416170) (lf 6510288981) (lf 6510288981)) (node (lf 16846250171) (lf 16375513124) (lf 16846250171) (lf 16846250171))) (node (node (lf 103914654638229) (lf 878307492667850806) (lf 103914654638229) (lf 103914654638229)) (node (lf 12953559227) (lf 8265069181109560524844) (lf 12953559227) (lf 12953559227)) (node (lf 876647) (lf 972888576562495562) (lf 876647) (lf 876647)) (node (lf 3285391) (lf 11946033202) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221666949) (lf 3490127) (lf 9002983983354093436978) (lf 13221666949)) (node (lf 31338833174565) (lf 131952335061104) (lf 31338833174565) (lf 31338833174565)) (node (lf 13893197963) (lf 8265123242996786741326) (lf 13893197963) (lf 13893197963)) (node (lf 16846250187) (lf 7969876220142187741192) (lf 16846250187) (lf 16846250187))) (node (node (lf 11745239183) (lf 119859854393379) (lf 11745239183) (lf 11745239183)) (node (lf 11142328850567594819598) (lf 7084306414808068325404) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 51133264076883) (lf 122605478903828) (lf 51133264076883) (lf 51133264076883)) (node (lf 16577880275) (lf 111060607123476) (lf 16577880275) (lf 16577880275))) (node (node (lf 14563860617) (lf 963862690173468712) (lf 14563860617) (lf 14563860617)) (node (lf 1515577) (lf 7896071247040891846696) (lf 1515577) (lf 1515577)) (node (lf 121510733373595) (lf 1826896) (lf 121510733373595) (lf 121510733373595)) (node (lf 16443482301) (lf 1062950674377408548) (lf 16443482301) (lf 16443482301))) (node (node (lf 778273) (lf 102265520816186) (lf 778273) (lf 778273)) (node (lf 1581121) (lf 1080958476622889004) (lf 1581121) (lf 1581121)) (node (lf 1597603) (lf 990910671653404760) (lf 1597603) (lf 1597603)) (node (lf 3293461) (lf 134152767569976) (lf 3293461) (lf 3293461)))) (node (node (node (lf 9740061023700435124228) (lf 3318163) (lf 9003002001051137835064) (lf 9740061023700435124228)) (node (lf 127555698237606) (lf 8855193839290336739344) (lf 127555698237606) (lf 127555698237606)) (node (lf 120959836651660) (lf 8855419057754612645974) (lf 120959836651660) (lf 120959836651660)) (node (lf 1974509) (lf 81373255860236) (lf 1974509) (lf 1974509))) (node (node (lf 79724190736521) (lf 927831143100301328) (lf 79724190736521) (lf 79724190736521)) (node (lf 133603213598867) (lf 783712105122873372) (lf 133603213598867) (lf 133603213598867)) (node (lf 64327672045637) (lf 1044916484390510612) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577880279) (lf 882786896194338836) (lf 16577880279) (lf 16577880279))) (node (node (lf 972878685320429704) (lf 963864889196724268) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 1531963) (lf 963862687287787560) (lf 1531963) (lf 1531963)) (node (lf 15101305051) (lf 882803389875388466) (lf 15101305051) (lf 15101305051)) (node (lf 974943) (lf 1099005860212703268) (lf 974943) (lf 974943))) (node (node (lf 1826971) (lf 963877535526600768) (lf 1826971) (lf 1826971)) (node (lf 1614019) (lf 95665565368366) (lf 1614019) (lf 1614019)) (node (lf 15906676933) (lf 7453151213295266594824) (lf 15906676933) (lf 15906676933)) (node (lf 3162407) (lf 134153572876356) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1335429) (lf 3522871) (lf 134154512400466) (lf 1335429)) (node (lf 1843361) (lf 1080977173353726030) (lf 1843361) (lf 1843361)) (node (lf 7047012421) (lf 8265069188806141919290) (lf 7047012421) (lf 7047012421)) (node (lf 62129454227497) (lf 101164197019656) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 13624500363) (lf 3441009) (lf 7969939303522319876164) (lf 13624500363)) (node (lf 8633913990596238000266) (lf 819734305072136208) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 6510223439) (lf 882780300131205128) (lf 6510223439) (lf 6510223439)) (node (lf 16040714415) (lf 9395896332) (lf 16040714415) (lf 16040714415))) (node (node (lf 14161240211) (lf 878301993364799516) (lf 14161240211) (lf 14161240211)) (node (lf 7852204053) (lf 6862963506918730334248) (lf 7852204053) (lf 7852204053)) (node (lf 9076798002144061571270) (lf 118753631862820) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8255332443) (lf 11945787428) (lf 8255332443) (lf 8255332443))) (node (node (lf 51131384569869) (lf 981880387217866798) (lf 51131384569869) (lf 51131384569869)) (node (lf 4362575931) (lf 837764094328520748) (lf 4362575931) (lf 4362575931)) (node (lf 106389051217826615441096736) (lf 1099000917779185732) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 8657969249) (lf 127554758180906) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 4630585349) (lf 3293509) (lf 9002839868166017318962) (lf 4630585349)) (node (lf 100617059377319) (lf 1008926174237950042) (lf 100617059377319) (lf 100617059377319)) (node (lf 7047094281) (lf 8265123235300205346880) (lf 7047094281) (lf 7047094281)) (node (lf 7449976939) (lf 7748434226463977652232) (lf 7449976939) (lf 7449976939))) (node (node (lf 11611021453) (lf 3416479) (lf 11611021453) (lf 11611021453)) (node (lf 130303739125901) (lf 1080943082922999824) (lf 130303739125901) (lf 130303739125901)) (node (lf 102158438020456222141603906) (lf 14966423564) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 140753663541480) (lf 801722100888141844) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1237127) (lf 1080971123422527516) (lf 1237127) (lf 1237127)) (node (lf 101717107957927) (lf 819747496795750440) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101272279) (lf 14966784056) (lf 15101272279) (lf 15101272279)) (node (lf 16846332093) (lf 891810587452260388) (lf 16846332093) (lf 16846332093))) (node (node (lf 121506572181645) (lf 963870386754863158) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953559213) (lf 981879282807242796) (lf 12953559213) (lf 12953559213)) (node (lf 1990885) (lf 1099000918181838922) (lf 1990885) (lf 1990885)) (node (lf 3350935) (lf 129754318340146) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617434119) (lf 3227987) (lf 882806687403638840) (lf 2617434119)) (node (lf 57728185999399) (lf 7084252365015470014480) (lf 57728185999399) (lf 57728185999399)) (node (lf 8634058124478159274122) (lf 1080977168320561230) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1941613) (lf 7969885227341442498568) (lf 1941613) (lf 1941613))) (node (node (lf 11745222791) (lf 756694357259911184) (lf 11745222791) (lf 11745222791)) (node (lf 131403384938639) (lf 756690507358601244) (lf 131403384938639) (lf 131403384938639)) (node (lf 51132995625029) (lf 860288693830090772) (lf 51132995625029) (lf 51132995625029)) (node (lf 16309182643) (lf 120956211920916) (lf 16309182643) (lf 16309182643))) (node (node (lf 14563942549) (lf 92369916461096) (lf 14563942549) (lf 14563942549)) (node (lf 35737953558569) (lf 864783495485456424) (lf 35737953558569) (lf 35737953558569)) (node (lf 9224371956933029675162) (lf 14967046232) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153058959936684220) (lf 1062952873400696868) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 188431) (lf 981891933633462330) (lf 188431) (lf 188431)) (node (lf 11806492703664705601568) (lf 8855274920576303972398) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7047258181) (lf 1099000919121363032) (lf 7047258181) (lf 7047258181)) (node (lf 3490077) (lf 118759872987196) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9731907717) (lf 3473761) (lf 9002893916859104002108) (lf 9731907717)) (node (lf 127555698237576) (lf 6862963493724590800912) (lf 127555698237576) (lf 127555698237576)) (node (lf 129757137633420) (lf 1008926171352268890) (lf 129757137633420) (lf 129757137633420)) (node (lf 15906676909) (lf 9395535884) (lf 15906676909) (lf 15906676909))) (node (node (lf 79724123619464) (lf 963877532305375248) (lf 79724123619464) (lf 79724123619464)) (node (lf 1089973376418857106) (lf 8265006121918684200988) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 102762974726248130400518164) (lf 1099000914557960212) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16577650871) (lf 7969885233938512265236) (lf 16577650871) (lf 16577650871))) (node (node (lf 6107144219) (lf 1008913530458210348) (lf 6107144219) (lf 6107144219)) (node (lf 94902964506261946789871642) (lf 1080956277599633448) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1843421) (lf 882806688410271800) (lf 1843421) (lf 1843421)) (node (lf 2105583) (lf 107763280150566) (lf 2105583) (lf 2105583))) (node (node (lf 1564815) (lf 1008911880586788928) (lf 1564815) (lf 1564815)) (node (lf 1613893) (lf 864791189650931766) (lf 1613893) (lf 1613893)) (node (lf 7986798631) (lf 8117233999950018412552) (lf 7986798631) (lf 7986798631)) (node (lf 3424553) (lf 120959567364166) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1335431) (lf 3506491) (lf 134154915053656) (lf 1335431)) (node (lf 1335331) (lf 119859854393428) (lf 1335331) (lf 1335331)) (node (lf 5436399625) (lf 927847081992372288) (lf 5436399625) (lf 5436399625)) (node (lf 7584161833) (lf 111059801817096) (lf 7584161833) (lf 7584161833))) (node (node (lf 24740957921293) (lf 3539313) (lf 972886377069412422) (lf 24740957921293)) (node (lf 24741897609229) (lf 8043645186436697161744) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750412305) (lf 1004413776705437704) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129722695761) (lf 127552744914956) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1946329107) (lf 878307490923020316) (lf 1946329107) (lf 1946329107)) (node (lf 7852040213) (lf 7895981175048344272936) (lf 7852040213) (lf 7852040213)) (node (lf 9076798001593970114710) (lf 127550328922148) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8255135803) (lf 13288128548) (lf 8255135803) (lf 8255135803))) (node (node (lf 85837127663781805736280076) (lf 1008901980485607470) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4094124061) (lf 7600923344060025405484) (lf 4094124061) (lf 4094124061)) (node (lf 141302345474265) (lf 972886377539240006) (lf 141302345474265) (lf 141302345474265)) (node (lf 2105569) (lf 846770193803214890) (lf 2105569) (lf 2105569)))) (node (node (node (lf 2483200005) (lf 3244363) (lf 8117414167024857743410) (lf 2483200005)) (node (lf 127005875364007) (lf 1080983764853276739) (lf 127005875364007) (lf 127005875364007)) (node (lf 50033081278475) (lf 1080969471739166784) (lf 50033081278475) (lf 50033081278475)) (node (lf 8255266859) (lf 9002812823478508863496) (lf 8255266859) (lf 8255266859))) (node (node (lf 6346382602072256233604) (lf 3473791) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 129753983303820) (lf 963849493148254224) (lf 129753983303820) (lf 129753983303820)) (node (lf 133605361377491) (lf 945832893937762316) (lf 133605361377491) (lf 133605361377491)) (node (lf 7852679219) (lf 1044916484390027284) (lf 7852679219) (lf 7852679219))) (node (node (lf 14429642899) (lf 783718705078321192) (lf 14429642899) (lf 14429642899)) (node (lf 135802102669479) (lf 819747499211669544) (lf 135802102669479) (lf 135802102669479)) (node (lf 67626206978131) (lf 13154115652) (lf 67626206978131) (lf 67626206978131)) (node (lf 17248985325) (lf 1098976173398310948) (lf 17248985325) (lf 17248985325))) (node (node (lf 8117288054694580748428) (lf 1008913531129298998) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 532543) (lf 8043744281021662281772) (lf 532543) (lf 532543)) (node (lf 1990887) (lf 129757338239056) (lf 1990887) (lf 1990887)) (node (lf 3293453) (lf 108863999754296) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13355786375) (lf 3408215) (lf 7969885253729721565240) (lf 13355786375)) (node (lf 57727112224777) (lf 6346436645261274316816) (lf 57727112224777) (lf 57727112224777)) (node (lf 15906611403) (lf 117655797940308) (lf 15906611403) (lf 15906611403)) (node (lf 1639370194860933164) (lf 945830694042075144) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 1187857) (lf 783715955024183312) (lf 1187857) (lf 1187857)) (node (lf 1071961176664227982) (lf 774704903452196892) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 46734814781461) (lf 891794096455729172) (lf 46734814781461) (lf 46734814781461)) (node (lf 13724918087124272316500) (lf 6936777493816350752788) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 12416458889) (lf 837764099630121004) (lf 12416458889) (lf 12416458889)) (node (lf 8120705081) (lf 8855364989270316662824) (lf 8120705081) (lf 8120705081)) (node (lf 53332555817045) (lf 15570821224) (lf 53332555817045) (lf 53332555817045)) (node (lf 1056891) (lf 972886377069330468) (lf 1056891) (lf 1056891))) (node (node (lf 1319067) (lf 1080971125435793466) (lf 1319067) (lf 1319067)) (node (lf 1153027620231151800) (lf 8855301942174068244526) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315693605) (lf 630578717038575624) (lf 7315693605) (lf 7315693605)) (node (lf 3490079) (lf 134153036005436) (lf 3490079) (lf 3490079)))) (node (node (node (lf 756683911430455428) (lf 3162467) (lf 8707836083671761879100) (lf 756683911430455428)) (node (lf 58827831894059) (lf 8043555114444149587984) (lf 58827831894059) (lf 58827831894059)) (node (lf 43435743043599) (lf 105015306608690) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584211047) (lf 972854491231846412) (lf 7584211047) (lf 7584211047))) (node (node (lf 1204243) (lf 1008913528579162128) (lf 1204243) (lf 1204243)) (node (lf 7852204083) (lf 8043708243428550230044) (lf 7852204083) (lf 7852204083)) (node (lf 65426915254343) (lf 1826852) (lf 65426915254343) (lf 65426915254343)) (node (lf 70926621122649) (lf 7969939277134040809492) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 12550643867) (lf 107213927415852) (lf 12550643867) (lf 12550643867)) (node (lf 103916399648923) (lf 783720898799976492) (lf 103916399648923) (lf 103916399648923)) (node (lf 1826911) (lf 882808887433527356) (lf 1826911) (lf 1826911)) (node (lf 2056431) (lf 127554489745446) (lf 2056431) (lf 2056431))) (node (node (lf 2214830097) (lf 1080971125838446656) (lf 2214830097) (lf 2214830097)) (node (lf 1630279) (lf 1008906378532257846) (lf 1630279) (lf 1630279)) (node (lf 15638257831) (lf 801715503818375176) (lf 15638257831) (lf 15638257831)) (node (lf 3309867) (lf 13556645962) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1597579) (lf 3440961) (lf 129757942218856) (lf 1597579)) (node (lf 1368227) (lf 131954482479188) (lf 1368227) (lf 1368227)) (node (lf 5973352517) (lf 963875879145603136) (lf 5973352517) (lf 5973352517)) (node (lf 132506789388457) (lf 127552476479496) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 95117487743115) (lf 3408249) (lf 9002983994349209714758) (lf 95117487743115)) (node (lf 59926403964941) (lf 927820693713305616) (lf 59926403964941) (lf 59926403964941)) (node (lf 7583965201) (lf 990866691188293640) (lf 7583965201) (lf 7583965201)) (node (lf 13577380161132323209296) (lf 8707709956493916209164) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 10182981046450943836164) (lf 107212853379100) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11363716799950965997588) (lf 774711502937882664) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 66526426882133) (lf 12819152934) (lf 66526426882133) (lf 66526426882133)) (node (lf 2056379) (lf 14496235556) (lf 2056379) (lf 2056379))) (node (node (lf 103914386186389) (lf 95668451344430) (lf 103914386186389) (lf 103914386186389)) (node (lf 35738221912093) (lf 8855301941074556616748) (lf 35738221912093) (lf 35738221912093)) (node (lf 9445746397716005191840) (lf 1062958370959122502) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 17248821441) (lf 101167015591986) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 10000343173) (lf 3359055) (lf 8560181060790966075442) (lf 10000343173)) (node (lf 8486285992611741450374) (lf 1080987066810892384) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12175328519691862294538) (lf 1080977167783460942) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 15906726091) (lf 7969840191345168711688) (lf 15906726091) (lf 15906726091))) (node (node (lf 5301739535) (lf 107213926793251) (lf 5301739535) (lf 5301739535)) (node (lf 1433647) (lf 1080943083460100112) (lf 1433647) (lf 1433647)) (node (lf 981902380672499858) (lf 990868890211549196) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577896691) (lf 101165002326036) (lf 16577896691) (lf 16577896691))) (node (node (lf 10134659209) (lf 864783498371137576) (lf 10134659209) (lf 10134659209)) (node (lf 9076653869361651925158) (lf 8264979106917989695528) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825608357357961242) (lf 13557555274) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17248919741) (lf 101160438923300) (lf 17248919741) (lf 17248919741))) (node (node (lf 8117414157133615890572) (lf 864793393975787578) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1581247) (lf 8265123224305089069100) (lf 1581247) (lf 1581247)) (node (lf 1925315) (lf 1044950569250971730) (lf 1925315) (lf 1925315)) (node (lf 3457297) (lf 118759604551736) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13355901063) (lf 3391835) (lf 1098979471933440056) (lf 13355901063)) (node (lf 128105521160359) (lf 7600815242275805528080) (lf 128105521160359) (lf 128105521160359)) (node (lf 14832672909) (lf 1080987063388209236) (lf 14832672909) (lf 14832672909)) (node (lf 1941739) (lf 1098953083654373384) (lf 1941739) (lf 1941739))) (node (node (lf 10035389073414974177288) (lf 837759150552727568) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 7718002739) (lf 7084333436405832597532) (lf 7718002739) (lf 7718002739)) (node (lf 51133264076821) (lf 122605479264276) (lf 51133264076821) (lf 51133264076821)) (node (lf 8121147479) (lf 8560090972305744085012) (lf 8121147479) (lf 8121147479))) (node (node (lf 828750302433935496) (lf 927836092177694764) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12953526455) (lf 92367030485032) (lf 12953526455) (lf 12953526455)) (node (lf 1567305453124927572) (lf 15839518828) (lf 1567305453124927572) (lf 1567305453124927572)) (node (lf 1007735) (lf 134148203872292) (lf 1007735) (lf 1007735))) (node (node (lf 1826977) (lf 927848738507571264) (lf 1826977) (lf 1826977)) (node (lf 1597507) (lf 927837188803641390) (lf 1597507) (lf 1597507)) (node (lf 15906709733) (lf 6272559592575707807752) (lf 15906709733) (lf 15906709733)) (node (lf 3227941) (lf 118760409858116) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9597722763) (lf 3211625) (lf 8117459212916736180292) (lf 9597722763)) (node (lf 96218878664843) (lf 6862972500923845558288) (lf 96218878664843) (lf 96218878664843)) (node (lf 131405532717255) (lf 118760074371160) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194347) (lf 7231889365801174908940) (lf 16175194347) (lf 16175194347))) (node (node (lf 5570453523) (lf 107212048367632) (lf 5570453523) (lf 5570453523)) (node (lf 3422855189) (lf 1008892084881096732) (lf 3422855189) (lf 3422855189)) (node (lf 119311441748167) (lf 107758515421220) (lf 119311441748167) (lf 119311441748167)) (node (lf 66527500640313) (lf 11140382756) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12550627467) (lf 864786796906020910) (lf 12550627467) (lf 12550627467)) (node (lf 102816351084699) (lf 7084369473998944649260) (lf 102816351084699) (lf 102816351084699)) (node (lf 778319) (lf 909834883244310596) (lf 778319) (lf 778319)) (node (lf 2023615) (lf 8560136018197622521894) (lf 2023615) (lf 2023615))) (node (node (lf 6509830161) (lf 113260637093966) (lf 6509830161) (lf 6509830161)) (node (lf 118211393151111) (lf 1008906380142968886) (lf 118211393151111) (lf 118211393151111)) (node (lf 16577781927) (lf 74772159692808) (lf 16577781927) (lf 16577781927)) (node (lf 3408175) (lf 14496235600) (lf 3408175) (lf 3408175)))))) (node (node (node (node (node (lf 1106053) (lf 3359031) (lf 118761349382226) (lf 1106053)) (node (lf 15100813469) (lf 1008919577168183374) (lf 15100813469) (lf 15100813469)) (node (lf 8486466157489704943750) (lf 864793391090106426) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129454243881) (lf 6936723444023752441864) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 13624270987) (lf 3342701) (lf 1044942872669454404) (lf 13624270987)) (node (lf 6862972516324592599178) (lf 783705508053106704) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1071978770998050958) (lf 74773166325768) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16040943791) (lf 107761535320076) (lf 16040943791) (lf 16040943791))) (node (node (lf 12013723795) (lf 878296495806578716) (lf 12013723795) (lf 12013723795)) (node (lf 7852236857) (lf 1080949680529866780) (lf 7852236857) (lf 7852236857)) (node (lf 135804116164807) (lf 14965932068) (lf 135804116164807) (lf 135804116164807)) (node (lf 113643749955258445145505848) (lf 846770192460890148) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 33537050976269) (lf 107214061338670) (lf 33537050976269) (lf 33537050976269)) (node (lf 9224227824150619963546) (lf 8855256905078282829868) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1843297) (lf 990899676335603775) (lf 1843297) (lf 1843297)) (node (lf 8658034801) (lf 108863060230186) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 872488965) (lf 3178821) (lf 828760193340211250) (lf 872488965)) (node (lf 1368103) (lf 1080981569252753494) (lf 1368103) (lf 1368103)) (node (lf 7046995977) (lf 8043744292016778559552) (lf 7046995977) (lf 7046995977)) (node (lf 131957033582760) (lf 7305712368694143107080) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 9731940485) (lf 3539321) (lf 9003002018643323879512) (lf 9731940485)) (node (lf 11068532865973856059404) (lf 963849490866536464) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 63228026200147) (lf 122604942032908) (lf 63228026200147) (lf 63228026200147)) (node (lf 1153054011731837160) (lf 8117540246923703418892) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 3691175955) (lf 1008895937198424092) (lf 3691175955) (lf 3691175955)) (node (lf 65424633159703) (lf 8043564134837543878696) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526963769429) (lf 1062972119015325738) (lf 66526963769429) (lf 66526963769429)) (node (lf 16846119099) (lf 828760191729549348) (lf 16846119099) (lf 16846119099))) (node (node (lf 121506840682645) (lf 927841589735833654) (lf 121506840682645) (lf 121506840682645)) (node (lf 12685107373) (lf 8855364991469339918380) (lf 12685107373) (lf 12685107373)) (node (lf 106994141370981130044981282) (lf 1004421477716131914) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293443) (lf 118759201898546) (lf 3293443) (lf 3293443)))) (node (node (node (lf 882786900221427845) (lf 3539279) (lf 9003056040948131495986) (lf 882786900221427845)) (node (lf 22542605918217) (lf 131954482544752) (lf 22542605918217) (lf 22542605918217)) (node (lf 15772377291) (lf 981897976518230094) (lf 15772377291) (lf 15772377291)) (node (lf 16846250155) (lf 8560172030501967134728) (lf 16846250155) (lf 16846250155))) (node (node (lf 13892722831) (lf 13087211555) (lf 13892722831) (lf 13892722831)) (node (lf 96218744414351) (lf 756690504942682140) (lf 96218744414351) (lf 96218744414351)) (node (lf 48933972369477) (lf 12819005460) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577880243) (lf 9932767252) (lf 16577880243) (lf 16577880243))) (node (node (lf 14564139159) (lf 1008898686447255592) (lf 14564139159) (lf 14564139159)) (node (lf 4362543159) (lf 8043645199630836695080) (lf 4362543159) (lf 4362543159)) (node (lf 120410684874907) (lf 14966997074) (lf 120410684874907) (lf 120410684874907)) (node (lf 15906611389) (lf 1098979471933243428) (lf 15906611389) (lf 15906611389))) (node (node (lf 221207) (lf 107214866645050) (lf 221207) (lf 221207)) (node (lf 11806208975238779568160) (lf 7084387489496965791790) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 8929278100447367282850) (lf 1044953867785855064) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375389) (lf 107764756545596) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9731907719) (lf 3375457) (lf 7305793462074738245692) (lf 9731907719)) (node (lf 127554691580040) (lf 756683910288834576) (lf 127554691580040) (lf 127554691580040)) (node (lf 129755929673868) (lf 8855446079352376918102) (lf 129755929673868) (lf 129755929673868)) (node (lf 16175177901) (lf 6567707499954620760076) (lf 16175177901) (lf 16175177901))) (node (node (lf 88520417976457) (lf 927848735286345744) (lf 88520417976457) (lf 88520417976457)) (node (lf 837769598262853778) (lf 837755298235498524) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 51132995510293) (lf 1062954525352886292) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577880247) (lf 7748515297854340235284) (lf 16577880247) (lf 16577880247))) (node (node (lf 972878685320413320) (lf 981879287706239020) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 33539064487979) (lf 8855419032465845207080) (lf 33539064487979) (lf 33539064487979)) (node (lf 1810651) (lf 1004413779524010034) (lf 1810651) (lf 1810651)) (node (lf 115457138689183988937637950) (lf 97867675353126) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1237135) (lf 981890282822516800) (lf 1237135) (lf 1237135)) (node (lf 1630403) (lf 8855446057362144362542) (lf 1630403) (lf 1630403)) (node (lf 16443547845) (lf 666607517010395144) (lf 16443547845) (lf 16443547845)) (node (lf 3211559) (lf 111063962566726) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1597573) (lf 3359035) (lf 120960775323736) (lf 1597573)) (node (lf 12953329809) (lf 113262784872526) (lf 12953329809) (lf 12953329809)) (node (lf 4765294601) (lf 927843785873408058) (lf 4765294601) (lf 4765294601)) (node (lf 8121032805) (lf 103363220307976) (lf 8121032805) (lf 8121032805))) (node (node (lf 7453250302387237781643) (lf 3457393) (lf 8117513256112264724548) (lf 7453250302387237781643)) (node (lf 8633913991695749628042) (lf 837748701165731856) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7583965263) (lf 891787499385962504) (lf 7583965263) (lf 7583965263)) (node (lf 8855513644349823500462) (lf 115458116829196) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14161436819) (lf 837759151358033948) (lf 14161436819) (lf 14161436819)) (node (lf 4093943829) (lf 7084324435803647606824) (lf 4093943829) (lf 4093943829)) (node (lf 8191327264458147414166) (lf 122610042732580) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8255332411) (lf 12348489764) (lf 8255332411) (lf 8255332411))) (node (node (lf 85835946946058649289785356) (lf 981891932828155950) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 35738222026797) (lf 8043618180232095678508) (lf 35738222026797) (lf 35738222026797)) (node (lf 106390194929471084095537184) (lf 1004413780866187334) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8657969217) (lf 129753781469226) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1409392645) (lf 3342661) (lf 846774591849726002) (lf 1409392645)) (node (lf 96218610196615) (lf 1008926176385433690) (lf 96218610196615) (lf 96218610196615)) (node (lf 7047159817) (lf 981890279936835648) (lf 7047159817) (lf 7047159817)) (node (lf 8255283307) (lf 7969795155348894924808) (lf 8255283307) (lf 8255283307))) (node (node (lf 10537246853) (lf 3359103) (lf 10537246853) (lf 10537246853)) (node (lf 130304812884109) (lf 79172890951696) (lf 130304812884109) (lf 130304812884109)) (node (lf 102158438002440724053245970) (lf 882782499154460684) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 140753663525096) (lf 891794094777729044) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 1499287) (lf 107212853674012) (lf 1499287) (lf 1499287)) (node (lf 101717107957911) (lf 7896026211044618059816) (lf 101717107957911) (lf 101717107957911)) (node (lf 15034163414) (lf 12819333180) (lf 15034163414) (lf 15034163414)) (node (lf 16846266589) (lf 97861903990820) (lf 16846266589) (lf 16846266589))) (node (node (lf 121508719730837) (lf 981884785264377910) (lf 121508719730837) (lf 121508719730837)) (node (lf 12953559197) (lf 1008900880974118956) (lf 12953559197) (lf 12953559197)) (node (lf 1876163) (lf 122609640030288) (lf 1876163) (lf 1876163)) (node (lf 3293449) (lf 134152364916786) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9597689991) (lf 3277139) (lf 7969876246530466807864) (lf 9597689991)) (node (lf 57727112241161) (lf 702640712344371216) (lf 57727112241161) (lf 57727112241161)) (node (lf 14832722117) (lf 981902372551442516) (lf 14832722117) (lf 14832722117)) (node (lf 1639371844329750628) (lf 8117459179931387346952) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 13892706439) (lf 878294295977984016) (lf 13892706439) (lf 13892706439)) (node (lf 855780147877691534) (lf 6715389547731715719196) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327672045651) (lf 846758100181942292) (lf 64327672045651) (lf 64327672045651)) (node (lf 2007157) (lf 127553281785876) (lf 2007157) (lf 2007157))) (node (node (lf 12416360585) (lf 107213658980392) (lf 12416360585) (lf 12416360585)) (node (lf 66524816023607) (lf 927833887852838952) (lf 66524816023607) (lf 66524816023607)) (node (lf 9224371956933029609626) (lf 14765514844) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153058959399813308) (lf 1098981670956531748) (lf 1153058959399813308) (lf 1153058959399813308))) (node (node (lf 778263) (lf 1008908582051905594) (lf 778263) (lf 778263)) (node (lf 11806492703664705568800) (lf 837765196256067630) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7047258149) (lf 1044956066809110620) (lf 7047258149) (lf 7047258149)) (node (lf 3522845) (lf 120958896275516) (lf 3522845) (lf 3522845)))) (node (node (node (lf 92918464454789) (lf 3490145) (lf 8560181066288524214332) (lf 92918464454789)) (node (lf 1400875) (lf 7084324422609508073488) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 1080983765390327898) (lf 1695823) (lf 1695823)) (node (lf 1941677) (lf 846753699786424332) (lf 1941677) (lf 1941677))) (node (node (lf 87970662170764) (lf 981874338628845584) (lf 87970662170764) (lf 87970662170764)) (node (lf 4094107699) (lf 8855301932278463594524) (lf 4094107699) (lf 4094107699)) (node (lf 1761367) (lf 93464864047140) (lf 1761367) (lf 1761367)) (node (lf 1112522164304265398) (lf 9002902902068126203924) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 6107389979) (lf 1080958479508570156) (lf 6107389979) (lf 6107389979)) (node (lf 94905178124558541550665754) (lf 6715398563727063498796) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101304989) (lf 945857083193573432) (lf 15101304989) (lf 15101304989)) (node (lf 2105567) (lf 11140726822) (lf 2105567) (lf 2105567))) (node (node (lf 1826959) (lf 1008911876090257472) (lf 1826959) (lf 1826959)) (node (lf 11953940565910645915652) (lf 8265006136212335362102) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040927463) (lf 8707529810309797806088) (lf 16040927463) (lf 16040927463)) (node (lf 3457321) (lf 127556637229126) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1597575) (lf 3350935) (lf 127558113624156) (lf 1597575)) (node (lf 303139) (lf 123156241842260) (lf 303139) (lf 303139)) (node (lf 7047159879) (lf 8043708263219759530048) (lf 7047159879) (lf 7047159879)) (node (lf 8121032745) (lf 9127460872) (lf 8121032745) (lf 8121032745))) (node (node (lf 9887652990688889487364) (lf 3277173) (lf 1044943972181082182) (lf 9887652990688889487364)) (node (lf 59926403964965) (lf 8265006115321614434320) (lf 59926403964965) (lf 59926403964965)) (node (lf 62127843434513) (lf 122604673957896) (lf 62127843434513) (lf 62127843434513)) (node (lf 111225898279995991999184976) (lf 129751768203276) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1946329093) (lf 927831143905607708) (lf 1946329093) (lf 1946329093)) (node (lf 11363464596172407341076) (lf 8043555127638289121320) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 1777753) (lf 129749620613156) (lf 1777753) (lf 1777753)) (node (lf 2056435) (lf 13556596772) (lf 2056435) (lf 2056435))) (node (node (lf 85837127663780156267462668) (lf 1008913530592428078) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 33539064438813) (lf 864785692092792876) (lf 33539064438813) (lf 33539064438813)) (node (lf 123709890961569) (lf 1004421477447696454) (lf 123709890961569) (lf 123709890961569)) (node (lf 2105537) (lf 8707709972986590625834) (lf 2105537) (lf 2105537)))) (node (node (node (lf 4630683653) (lf 3260747) (lf 8560136024794692288562) (lf 4630683653)) (node (lf 127005875298439) (lf 1080983770423492698) (lf 127005875298439) (lf 127005875298439)) (node (lf 12175328519692063694914) (lf 963883575726997582) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7181262891) (lf 9002839845076273135624) (lf 7181262891) (lf 7181262891))) (node (node (lf 1171471) (lf 3506559) (lf 1171471) (lf 1171471)) (node (lf 1062952877763674252) (lf 8265123208911926280208) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 120410953375891) (lf 1004418175020449804) (lf 120410953375891) (lf 120410953375891)) (node (lf 7986896979) (lf 91269397528596) (lf 7986896979) (lf 7986896979))) (node (node (lf 12282159239) (lf 819747502097350696) (lf 12282159239) (lf 12282159239)) (node (lf 100617327796375) (lf 7084387486198430908456) (lf 100617327796375) (lf 100617327796375)) (node (lf 67626206978123) (lf 14966882372) (lf 67626206978123) (lf 67626206978123)) (node (lf 17248985309) (lf 846777889042399268) (lf 17248985309) (lf 17248985309))) (node (node (lf 8117414157133615939732) (lf 1080963977066709046) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 516155) (lf 8265105209906579554348) (lf 516155) (lf 516155)) (node (lf 1892547) (lf 134155384815696) (lf 1892547) (lf 1892547)) (node (lf 3326221) (lf 111063023042616) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11208351879) (lf 3424599) (lf 945857082321141816) (lf 11208351879)) (node (lf 57728185999369) (lf 6420223621556246741008) (lf 57728185999369) (lf 57728185999369)) (node (lf 14832722061) (lf 1008926169741606996) (lf 14832722061) (lf 14832722061)) (node (lf 1639371844329701420) (lf 972852292208951304) (lf 1639371844329701420) (lf 1639371844329701420))) (node (node (lf 44531361882121) (lf 878297594512916496) (lf 44531361882121) (lf 44531361882121)) (node (lf 8781505959233624260750) (lf 8264916049926136627228) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327135158293) (lf 1004411578487455764) (lf 64327135158293) (lf 64327135158293)) (node (lf 16443654372) (lf 7305712375291212873748) (lf 16443654372) (lf 16443654372))) (node (node (lf 14563942537) (lf 878304193461829676) (lf 14563942537) (lf 14563942537)) (node (lf 8120639529) (lf 963862685006069800) (lf 8120639529) (lf 8120639529)) (node (lf 53332555816989) (lf 15571083368) (lf 53332555816989) (lf 53332555816989)) (node (lf 1056887) (lf 1044943972181000228) (lf 1056887) (lf 1056887))) (node (node (lf 1319063) (lf 102265521111098) (lf 1319063) (lf 1319063)) (node (lf 9445602264933595545760) (lf 864786794020339758) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7852564549) (lf 76974940848136) (lf 7852564549) (lf 7852564549)) (node (lf 3522847) (lf 108864805060676) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2885787659) (lf 3228003) (lf 9002983988851651575868) (lf 2885787659)) (node (lf 90068884478223274941366282) (lf 8264916043329066860560) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100949364644900102929465358) (lf 105015709261880) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584211023) (lf 91268860657676) (lf 7584211023) (lf 7584211023))) (node (node (lf 1543675923) (lf 1080953530431176720) (lf 1543675923) (lf 1543675923)) (node (lf 4094058533) (lf 8265069172313467502620) (lf 4094058533) (lf 4094058533)) (node (lf 103367511432038939215151174) (lf 122607492284452) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 66528306077785) (lf 8117540251321749930004) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14698127515) (lf 819750800632234030) (lf 14698127515) (lf 14698127515)) (node (lf 138001394393267) (lf 8043564137036567134252) (lf 138001394393267) (lf 138001394393267)) (node (lf 794719) (lf 990895278490615868) (lf 794719) (lf 794719)) (node (lf 2056415) (lf 134151559610406) (lf 2056415) (lf 2056415))) (node (node (lf 4362346525) (lf 105561169854499) (lf 4362346525) (lf 4362346525)) (node (lf 5839118407) (lf 100063611879478) (lf 5839118407) (lf 5839118407)) (node (lf 16040911047) (lf 828737101985251336) (lf 16040911047) (lf 16040911047)) (node (lf 3375405) (lf 118760812511306) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1335443) (lf 3473729) (lf 134155988795496) (lf 1335443)) (node (lf 1400995) (lf 13087211604) (lf 1400995) (lf 1400995)) (node (lf 7047094341) (lf 981890277923520576) (lf 7047094341) (lf 7047094341)) (node (lf 131957033582820) (lf 129751499767816) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 9731940491) (lf 3424633) (lf 9003056051943247773766) (lf 9731940491)) (node (lf 33538124849165) (lf 8043708236831480463376) (lf 33538124849165) (lf 33538124849165)) (node (lf 62128917192721) (lf 1044909887320743944) (lf 62128917192721) (lf 62128917192721)) (node (lf 13577380161132188991568) (lf 8707745985290935238668) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 10537312403) (lf 963859940924637212) (lf 10537312403) (lf 10537312403)) (node (lf 1499191) (lf 7084333443002902364200) (lf 1499191) (lf 1499191)) (node (lf 6510288983) (lf 12819185706) (lf 6510288983) (lf 6510288983)) (node (lf 16846315739) (lf 14764703780) (lf 16846315739) (lf 16846315739))) (node (node (lf 121506572230805) (lf 107214061633582) (lf 121506572230805) (lf 121506572230805)) (node (lf 4094009373) (lf 864785694508711980) (lf 4094009373) (lf 4094009373)) (node (lf 1153045214564941984) (lf 1062972120894373958) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3195139) (lf 103366038880306) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221568645) (lf 3408207) (lf 9002902918560800620594) (lf 13221568645)) (node (lf 8486322021408760414342) (lf 1080987068958376032) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 99740291233317385788735498) (lf 113257751412814) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906726059) (lf 8560136001704948105224) (lf 15906726059) (lf 15906726059))) (node (node (lf 5301985295) (lf 107215269134371) (lf 5301985295) (lf 5301985295)) (node (lf 25841409253391) (lf 6346436651858344083484) (lf 25841409253391) (lf 25841409253391)) (node (lf 1089988771729391762) (lf 1044912086343999500) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16846332147) (lf 103364025614356) (lf 16846332147) (lf 16846332147))) (node (node (lf 12416376981) (lf 878307491728326696) (lf 12416376981) (lf 12416376981)) (node (lf 9076653869361651925142) (lf 8855274917277769089064) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584825608357357895706) (lf 14966931530) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17248788669) (lf 945857082320945188) (lf 17248788669) (lf 17248788669))) (node (node (lf 270363) (lf 878307492936286266) (lf 270363) (lf 270363)) (node (lf 1564859) (lf 8855419034664868462636) (lf 1564859) (lf 1564859)) (node (lf 1925283) (lf 1062964968028889170) (lf 1925283) (lf 1925283)) (node (lf 3490065) (lf 120958627840056) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13356032135) (lf 3244381) (lf 8560262128882793775160) (lf 13356032135)) (node (lf 128104447402121) (lf 756683907872915472) (lf 128104447402121) (lf 128104447402121)) (node (lf 15906414733) (lf 123153356161108) (lf 15906414733) (lf 15906414733)) (node (lf 15906726061) (lf 9002983960264349253640) (lf 15906726061) (lf 15906726061))) (node (node (lf 10035389081661512728588) (lf 878304191582781456) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 102816619585683) (lf 783712102706954268) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327403610181) (lf 945837291984273428) (lf 64327403610181) (lf 64327403610181)) (node (lf 8121147447) (lf 828743700665794580) (lf 8121147447) (lf 8121147447))) (node (node (lf 972865490509791368) (lf 927848737165393964) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 12416639145) (lf 8043744278822639026216) (lf 12416639145) (lf 12416639145)) (node (lf 12839366271999406669852) (lf 16376127604) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1007727) (lf 1044953867785797668) (lf 1007727) (lf 1007727))) (node (node (lf 1269911) (lf 105564055699520) (lf 1269911) (lf 1269911)) (node (lf 565315) (lf 963865983540953134) (lf 565315) (lf 565315)) (node (lf 16443580645) (lf 81372987424776) (lf 16443580645) (lf 16443580645)) (node (lf 3260709) (lf 120959433146436) (lf 3260709) (lf 3260709)))) (node (node (node (lf 10403029131) (lf 3178861) (lf 8560181070686570725444) (lf 10403029131)) (node (lf 129204361732267) (lf 7084333429808762830864) (lf 129204361732267) (lf 129204361732267)) (node (lf 113813078204559) (lf 120959097626716) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194343) (lf 765688907835981836) (lf 16175194343) (lf 16175194343))) (node (node (lf 10134659219) (lf 878294296783290396) (lf 10134659219) (lf 10134659219)) (node (lf 7852154917) (lf 1080949679992766492) (lf 7852154917) (lf 7852154917)) (node (lf 135804250415315) (lf 122608700391460) (lf 135804250415315) (lf 135804250415315)) (node (lf 113643749955258445950943320) (lf 801731996492808228) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 14698111115) (lf 878307492130979886) (lf 14698111115) (lf 14698111115)) (node (lf 138001260109979) (lf 7600878308063751618604) (lf 138001260109979) (lf 138001260109979)) (node (lf 1843423) (lf 122608700489796) (lf 1843423) (lf 1843423)) (node (lf 1958111) (lf 97867943788586) (lf 1958111) (lf 1958111))) (node (node (lf 6510092321) (lf 113262784577614) (lf 6510092321) (lf 6510092321)) (node (lf 1035945575865442498) (lf 864793388674187322) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15503777959) (lf 972852292208590856) (lf 15503777959) (lf 15503777959)) (node (lf 3506479) (lf 14764703824) (lf 3506479) (lf 3506479)))))))
set_option maxRecDepth 524288 in
private def p31269 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a0c35351bb841203c28dcc20b07b146de02b91af047946d63c182cd03e146ce02f85ff080d46be06680c9004542362bb87910b1d3ba67668fcf030e3a4a773cee90992138c26f8ee69deb0e448d74ee99dea135c2698ee89deb3bd4275908c897f0fac25f51b1873a46be2ad9184a35b0f0c06290eaa35707dc1c8816b032546a60bf80c103e121563c4857b2346129442d885d116222b443388550dc2070427c51a78bba18928d2c7890a4e156c8c887cf83f221cc0c988250f9d46160ff9184a34705bc38a84a50a79468638e83828b2715dc2c943f3807e0fca8cfc5830afe14ba8cec5f50c49466e33f867d0b8d46661e0812f0675465e2bb87890dc2465637f919390d6227e450889ea32315dc0fc855b0b1d463e2fa8620a31b1dac3b98748897f1b3425f518b8f26199c3a551899fca3b4c26a900c897f043c25f51878ab2156c63651858aee1e442c791250799460e1f486490b8d46062db8017047d0e161df8384a2ff07540ef815ca2fb45c48bdc20103be06da8bcc1050981344e6898d0b098a343a8bbc053047d45d62c08583097545ce2fe85f90f0545c6100815ca2df0a94736516d87d6041425f516b8e3a0e1288dc793223545a61f584be8f5f21943d750dd8412059243dc12f06811fee1f385f3080508ee10e85f504751eb686e87fa8d7302ec16245ed8bda1ae419285a704561eb443d516784060ea42b99162870f0efc1c35165877e1c741c3516382ea06e28b0c649011a0a3216ac3c305a9457e73c8e8505363a5a8aec2d10fe31a2c34385c684f3086c03b82788f630a743f843db8f3a0f6a2d0c633043601dc2d0827921ae1ec28adc1310a2145660ea81df02bd2fc61df86bf0d860e0a43bc21b00f609e2416c5d307dd1fc62e9863307be086c03b803304f21fc41f747f390ca20b23f4c1d503be05923e2c8650f891ef62ff8bf08f4f046c0c946e18a4e163a093c49f03fa1e342bb8679077602ec1b2886710da22c444887d10ff622bc3de888f22aa0b1406f80e10d361a7413785eb009201dc01386330b9609e43fa87f310ca22643d388770fd200142d3822b024e1b840e9876702d21c2c1c351578f3a084c1ec51558cf20eec05d82c2a2a703140775151875e453e3cb83d8a29b15dc3c6849f0b21443e10783d88b4301dc88741678ba21952079c79d02cd03b607981d901d9059e2bf82130b41058e0b181d702cd452e08784c286530ee41945123876a448a8a4c02302660b8c19f51479032451645887faa2873aac1238eb6a28315dc2c88191227f21a43e4c8ad0f9144f60988164a277437441e51398e321c5c2e35137818a03c289acf191ede091c70b51338c821a3a11ec21d04792fc610e8bf0a2630ef41ed512f8bbe1882896c71b0ad61d3a895c16d0a7d44a633c869c890f16140688486a24f15dc0ff91230b224496410886f90e221ba891c1ff079d448602080ff0045447e097820b06ba059288ec71502de0dba88dc67d0f054466366810f05d506f635e86d6837706ec0ea81bc90eb169c43a8654a22f1a0c35551158f261d22889c8810fb9444612a8224a21f009c06b8096a21b169c43ac87f115221d2885c695221318c4328510784020582882c0b50336068c0f8510386f207c2880c65521ff20a4440c899110143e60d480e701691fc687c87f0a1fb1bb409d833ea1ef01fc87b50fb883e417a87cc8a9104d43de03e90f5829204f40f850f38bae00dc27583eea1e31bb409d8510906720cc45487b0a1df1a0435550ed83b2075c16a8779068143ae34182d4a1d31c6c2a650e7810202d232bc57f0b41194e2fa825d0666016c11f45a38cae168c32950e582961abe09f81f08d531aa43b686aea1c718c432a40ff820203fc0f844878d1a121a870c3c305a51d4e2c2868d09151d463a887690ea540e611090388fd7161424347ad8f5a1faa455c8ab0fe1437e3b3869d115e4376458888aa1b722a441950d791521fc243ec63321ad213e09881f08f4b1e9442747a18f4221f286cc8351132213286bc87f0ca9435632a90d3906622ae454887e9073040c85947e791561f9a167c3c3059d1ea63d488388fcb22a43f250d187ca0fca867c1050245433607190cb90da432644887bca18f04d409c8022826704dc0998022825b04b4095802287b30ef41ec50c58e3605dc2a650c381760382860c6ab0bba1ab25f8c05f047d2cd62c08441090d0e8e1d1820507b10f361da83cc80df040c175406980d201bc0114b2b96560d541a3835316692cae5958bf106922d32595c34b06ae2caa85fce7905463e3a600ce6d1e460a747824b9185463a625c7cc0107320e345c78b910aaa2e32600d0bd18020e4c5cc8555173530066018555180142f65cb839317fd2a9e5578aab0a422a9a81cc1030d860baa7a7c1d703be06e27a3c201025e059279bc1d903c206e2112c21704493cd610e85b505c20902794cf351e6e3ca47a782f120713cd67a3830705de0c0c79a504ba0960c1c1818f249e530bd41858f28a1773c4417f8f9e9e6f3cdc7a3cf4705f60c447934f479e8e0bdc816504b9e1e0c447e24f379e6e408c17f904aa1731dc43b790b780ae016c0f850b586be04bc0b150b38082048a6e9d0b31ba6009c0158e629ba742cc6ed80311ba542ce014802f006a3752858c2a5053639e2857c29b05423c12856c1ff0795) (ReplayFast.packedGroup 6 0x11da937c09524dd49063c79240a4e70b3c16a8687051949c60f090e8a4df02ec13880df22aa49b68a287b8a4d7079c0ae52698f264892933c795042247aa932c1330681498e1a2815ca4c302fc23c525f8f2a489292ec79b240148ee3938550a403082c91d40a583f2127c04a914d240221b40e490c901bd0276052809d0045496e056925980e603b292bc6690d5149560399253841203a2928c49f23f1493e097833ea3e719dc8f9524d817a11e420d869ca4971e74109923aa49302ec923c3cd2412037a172c72102f20b941c452458cf24902921c27b21c14906907923fa3ce1a6a91ec1810a9d48ee1b091309cff0a8c73f523982de1c541b85237832a1f2c06f5235851e0ad2919c1d903ce057a918c20901dd48be029823ca45b1a0406390ef01de11643f5522b8ce21aaa914c5f50479489e90483cca44b15b4911c20d0b3d48862cf87470d55474e34080c70d5a43048e98488a43f05dc2a7521d8cee11da876d0e1101e43b290dc4410a9d48668898654a40307e490052178156080c905408f888a023a90ac0ab01dd484e220921183021c9c2a7469f8ef2144a34cc69f0eb21a62907c1f7241b1e3c1e6520b818e03ba904c7bf1041481e06290e0a40b1e441e6520383123b3a900d14d23ff44fc0ca51fd8cca43ba8fdc0c523b547e63c891f5079947de0b1812f06c547d68928590a3e702f423b51b3818e46ca8f8c5df0c4947be447869ca3db02b423651eb8ada167a8f4c67707ee11e28f3c82311294796108859ea3c747742c951a9840246a28f0c05100e9477e2c891dd90de224a8edc68321c1476634690e0a3af19ec16251d58bc2474e2f98624a28303848a0869c8f9743243e551d18f4a20aa8e7c1e702c947368a691cba19603828dbc24f1e410f6e1de83daa36b02ac0da51a98ade167a8d1c7d510cd0146027805103e1465e2ee8620a2df082c89850cd893e43348a6515d83a621e28a4c0df0d3645063e08894a2571a042445127817a038288dc4d31d8144163349116a1f31a0c16850ed84de0dc2861c10f0d9a0bb2856c0070026048a093c3bf024d22e61e191b4916f010488248b587824522169c21d05a5215636e88549167149c8cb487b878221ea2f6c2190bd922c61e1915c915b07e48a048a9843a46da370c7890dc122861da9126913316048d448978af2468a2d0c29d0b411c6638c911a905b0a848b746b987761ae21efc3df105922463cd86aa90e315e4895486583b643b21e7c03b21f10b0e1da83ce84ef0eec161421b843609da21fc3e1087d21160fd90c28b2315dc2c8432b87720caa115c21904550b161dd82c488770f8421d4825876a42b21e5c3b507950f261da83c8878f0ed41e343ef87be0fba257c3e3095d12b61f184ac89670f8c259453f8af214fa23bc57d08ed1f4641287d090472094411480d904a20323e0c8250f81074e43881d28f9b21c43e6481790e221123dfc8710f7d001640b80048fc7205c3f147b7902e1eda431c86510c51ed643287b490a32194428488f9122223a421c89110851fe644887f88fdf22443f748059142201242bc8a110ad20c6450883090bb22b442e4853915a214a408c8ad1021200e45688028fab22c43ea47ab91621eaa42dc8b110b520f6458883c901f22c440748079162201a444c889112d2186444886090bf226442f4835913220d23d9c8990f65212e454884a8ecf22d43b348af91721d9a43cc8b70ecd1f5e45987668fab22bc3b345a790f2169a0e9c7d503a51f4e3e981d28fa31f5c0e947ab8fa2074a002c7ab00091e8e3d180048f3f1e7c002436d876e0db21b7c3b706dd0dc61db83708a7b15e429e44f78af613da27cc57b09f113ee2bd84fa88f715f423d44798afa11e221cc3e1087110f61f0843c886f0f8421b44b187c612c22c7c5770b1d162e2bb858a8b1b15dc2c6508d83fe42328d0c3bf23410fce1f283f2a1d3160487443db84260f6a8bbc21d22ed456e2c1915aa307087c8c1516b877e45aa8b3c0ab22cd45e61f59178a29b07f48a651238f22448a43bc63710ed47261079152a2971b348a550f387be43ca88ec3b7223943ae1e190eaa38f178486850c58ad64312168c3c305a10b5e1e182d6891716142454287843e0a1a145c21f05150a2610f82888a9316042a4444d87d21132037c22100dd12162c284848907161424144898b0a122219ec3c106790d061e0834086870f041a144bb87d612ea1c4c3bf07110e0e1df838287030efc1c0423f843a08fa120c21d04810a3610f828c85cf088417342eb84420baa261c3eb098512f61f584bc8473087411c440587ce101228ac5830a29144e2c185128a23160c288433b87820cea19fc3c1067d0e8e1df83a285d3088417442ed84420bb2147c21f051d101e1f3840688070f9c20143ff87ce0ffa200c3e7080113061f584c08a1b160c286450f8b06143a1eac3bd07a90f5e1de83d687a70ef41e9459d8afe16728d9c681166915462c085508a9b16042a6454b8b02152a2a7c5810a9d166e2bf859a8b3315fc2cc459f8afe167a8c0c3e7236545d61f59174a2c3087c8b045c58b8a46028a8c20522a143c62c190f0a233088488c50fd878243f2329c21d0ca5471607891c380ae08f2169c239047e17e416951c1833a07c23f6c8a10fd9202e405885990e22162404c8a1101146fe02b81f0a37b)) (q (ReplayFast.packedGroup 6 0x97c64493bd1a3a4e9c9d18d32a77b34741e083c30bea090400391c6a77707a40ed8164a747103c69c47a1877e0f041e1828927460a1a30cc7a10c311eb69b987ad0d714ee61a68bf6a76f1b048b653b5877e0f041e193b385d20b9c2da801304814ec6040828ea75f01dc04b53ad8c920234147485990b221e29d5c63708754ea62be80bf03a54e9e1e083c3274b17fc02f8240a74716cc0088240a73301e49cc53a18d2a19429cfc4fd273b0154202443d80f618dc21e539b8fe60fba9ccc7e10f6a02629cbc045238d4e563d98096a7270efc1e19384a7230efc1e1928aa4c707a40ed9262a71f1b0c174538da56202629c5c07701311ece3d987dca713011494453878d824b7a9c2c081050d4e0e27e916ca70317cc202537f808a43429bec5e707e54dee2f083f2a6f31b048bc537787820f0c9bac05304714dce33c869aa6e31e3c9b7c1fb248d4db62da840326d14dae10f821d05a14da625c8514a54f1b2c95353679dbe417418a8f3c84fb008c8d7827ca6cb1e648f2427fa1c20b5413f82310b8d4d8e10681310b3a1dac289536184224d7e3cc8656a6bb07643f5535b83be1542955c0bf25554d66098815ea6af1dac3bc86a6a6ab02ac10181b8a6a7082c1e9535183021c9c2a6534f8182030c011534d82e605c4960c06d258147ae3ca91eaa413482416152ff84264bfa9a5c6eb0685081e103859ca6931e449a350b98eda42e416a52d183fa1254968534783fa126c2c9534584a23c829a1ce0d1f82095478751218102087c890534183f205b42ab91ffa3fe163a99fce9505463c8299ece8305463c3a99dc61116d139a60c5818d1cd14ce636e9333114a21bc42c8593038213e299bcf1d20260a8c7485335827614525c8cf2517224082999c6dd0e050426086810903e14cc60dc916302e60a32626c3bf02ea07c21c3c175070d2a965528491093a3132552cabd091e2a92996c177088e153a3fcd27b265a1fe4998848f18954cc624c87f9a4f61fe4638848d18994cb690b932ca65f1a340688488a65b1fe493d932d1576126455e532d893a126c638532b852a33ca047c1730196023a994cf111d0a0a547c1444982521122993c38f247309c491c532586e24ae694283cca40b09c41c7871502de48141b892859022206a609c08117bb18fc14547f98f261fe4101922d0cca2f72607d14704ed2f763fc82030f264a1494c927b0d521aac30d861d0eea19f45ee8c0f075205d48b592790e960884361828b003a171a607cc13091a303a93cc3a925712f7693d87f904061e4c9428bdd25324c94355867d06ca0a2493c4bdd97d212345ee5325978612345d4527984e202ac93c532383fe481293cd0bf18011fe693d93228fef159c93c42a784e20e3c15387f70ff2451440f82770eb20f32991c7930cca43bc9918abb0922312a991c49b091a2a9294cc3b125314c860ba916a951b0d1c546531f8d861b5a98ec1fb22aa1e3c8a2881905854bd60b685590f4d48f60bf8181247a0e1a95ec71525e918a63ea92bc8c4f189c2d48628a637432c06f52cf8f1a07f496747d38fa6037a98cc03b016908ae024822aa5fb1a3497e5317859e079c1a153158c8e0a32093d28d024d4c4e17f8e20a6231dcc37386ed22da1532987c84310d94c3616d911c901b04a4406530b82060b9a984c13b0a2522be0988512901b15ec1db86e305b60ca440688aea60f46bc16a530587d60fa42a5530385b63e7a97ec0d105a94bd6138915525ea0dc2224c6e3065105fe224817f0a9d4afe33b87b90f7e20f444992bea4ff110497e4841a4fe2102980c17b03e14bfe3ce859ea5fb1da43b692fb8a9e4be60f087eaa5ef0d6c89892eb8ed61db497552f590221ff2979c04121cd4bc602080b484fb09f487052ef82da14f2976c1e10a9d4ba611682d1059e1de497452eb845a0b54974c1e706814b9e2ff805f0809490e1d09242a3b303448ec52d7a5ae098a972c5df21a14aa61df92a8a5c700f40288022a5c3078407852df8bbe1b5a90dc71b24354b7633386aaa3f307fc8fc52db818203ba96cc5ab0b761b5a91ec28b050e192491e52d781e209b4061861b0482171c37388b4a58f0a04963485d90ba21a296ac3cd032a4b4e3e68820a5a302f406f52cf8cee02f48a452cd8f324412965c79b23714b260ec83d8a58f0b7c011510f8f36443a962c17102e6008a961c17903e14b060338022a57f11e420b869ca29f083c8a747d3a1921f4a41fc85d107d4af6445869aa57718540319140a57305d48b252b78bce1b5a94dc6790176219c43691452192223c8aa929b01bd4ad63b587730e9d4ace32a92b18f6e221a957c2711f054ab63728782a55719ec23b52a98e420e14953c6c70f054a9610292a38f360f62950c67b04ed4a7e1009162a53302cc94c529d88463f1a94dc29d0d354a6633782ba8f53208443785928b4f1ea42d352978066026215bc66f056d4a5638d85650e9d4a4e0b5839103294a4605d80dea51f1e5c8dc5243a37209ec3b4876d070e0784921528d90da223c8648867228a02ec33c91290d72093c070528b8c7e0a22942c683018a1ab494280f0a513179c868484f8b06213a8d4c79923514a1e090811f00454a1612f90eaa5071e4c8fe528184e20dc293fc85709f549f6296913ca4f71e548d452798e3649de0bb921aa3c7478c34d52758866) (ReplayFast.packedGroup 6 0x425e0bb84b50ad2153255cc013026a4db2551caa31572124424e8c4895732a8c550848f15711906320844ca10f18e42ee85c69547126c24c848d154541fe2b484c0a0f317dc20150478f021de42c181390a26410602c81f09cb308cc1a0425784ae4d12728cffd1c97386406b8e909c8f391c76d82f71d65391e18782f91e61390e1e391470d7139067208e431cb2106c7284e439c82392c72184131c8d39067208e5920823942720ce4b1c81410672c842d20f1394672890869cb3108472c503fa07e103420490a2a07f427c20f909a9df73bec17e831520813bee77982ff1db13b5e76b82ff05fa3bba76bced7062a40fa76ecefb208e0c5476e4efb85fe0bf477d4e59884e103c84b4e51885a105483f4e4b9ca239642068e4a9ca3107c2048e50991308ec1238c88a87b4a9c176480b8b0a031c0f8444982521b8c1a382db09f2202c224543b8aae163a888c521222150e642f884c9c7b37fc71782f71c7950de16d831aa49b19dc05e8821103e1efc40b888f249a0382a1ac3ad229d50ce34285c6a863158c220942fa4fe167c0ea81d90a9e1dd43f5542d8176127c98d914c91431e444505429817a125c33b84788f3b084c3ce859ca843020414653018eda1dd43a448998412226496085812601504610880eea7fb19dc9f753cb82da4a4a44bc519112e21742c6534183f2064a949c1f9032945d60fb9292a2231e24999510d90e6208c8914cf7862a0c0467b50cd81f64f2a6d5c1ab01020aa49784da7a6fe33226cfc789268130f661e8c5d092a2ab26aed3e71a15351626e84d11b7534ee1d4874c9a5b040c0914d27800e4342674c32d06c532a600982ea994702041454c8b8b021614041844c988f32a4a038cb0977f07f48664bb99b5614cc6e04217842e33d23d8c3650f6112ae00c8122842f311c6ab8c8b042e33a49fe8d9f0836105c65181511b95085e6648d27188e501c6458cd71aae02443bf876f0d4e0ad4a1682170b9e12ac9fe8d3a895718cc2f48d4507c6160c2c08695221a2ee42558bbe9a4f311c690d4071a41335e15182951a4d322e6ab8cd7188e114469b4c47988e332467a91110062355c2e78d3f1aba0a8c64586312431322e69c8da704a634b4645511188b634dc66b8d569a5b053c6964da78b9e44426c7c5cf04492abe5808095155d33e60a98cf899bb18fc1464cd7884e103420f8d912816325a642c1ff0f220b0c892908c988f311c6424c5b99ae316a642cc851aad335e62f85571601321666e841319ae502c2168c84992b160c2c09174988f50846a88c951b1e467c9f28581188e369c29984c518b5369e2bf8dc309b6317c2c48dae988f15fc2c085851b7614cc6368c47091a36c26c7cd51284232549f2919f0afe160c2c08d8f1b9a370c26294289b1f02446ab86f71b76133ca084c959aae32548cf8da6992b10bc20b8c952816363aa16d3e51a8d50ae29c853722b950a62998c570a42313aa13c045284b1794868542199924e24a105423899a34daa10c09108c9504629981ef0afe07742c085851872315ca10858908e212546cb9411155150862bf858118ae160c6278db1283f148462d44b18a6612c2a0ec6c32837040c17653358d864cd23ebc6ff113e1f5aa0cc573036d505e3d18835087550568c98706a82706c43a55411a81603aaa07c6310a6610da8bac4bd22ea503600585ad21a1502e2c185850ae150262498c58a80f16042c29405811a192422654038d860bb2a00c01101694ffe2c1858122954ff62c185810b0a0ffc20085b3002211329fdc37307654fe63378748a73700e49cd5247892a07f405e9246a54302fc95053f783f24fd69f68590a7e719943534c0f817e19ec60753f1a3de0b0a9f7c78d093e45349f6d1dd0d394fae3c783c8a3df47bc40f53e9874a0a329f2c5830b024f929f3c6c122e94f9608284bca2970fac8a5457180aa1002103c7950ae2081a9f1c21d04c94f861af8340a7bf04248b44ddba7be0bfc1808ddaa7bf378418a8df4a74300fc71093a1007e4f7618a8df2907720ec86d87e310fe089432882430d22188a9d0c03f008a377a886d10d27414f6e38d8548a7b316d411f53d7851616cc11e53d580f2025a9e9c159028e07c299ac37305d910ee03c8631087509e6319829d04f14b56196823e8fcf17ac115479f8fce1e7a86ac32d05d535ae37693349ac701e431890d50875353e8e883ee99d71e442c84ccb8f160f2c45387028d7734cc9e98cf3274e32ac66586ba99cf1b0436b4ccb998e139c2758cca999b07dc96a4ccb9abe1d146a746bb8d76347c15493928d7734a435d82ff05fa33aa35dc5db00721aec66583ef105e1f8c66682970e86339a35dc6bb05fa1d0c6b544b181fa12c2666c5db00720f041de822505e2090c1b18ccc8d770a5c17e85db00720f041de83ef105e1f8c112830904860d8c6b144b18d7612c29e9cd2f19e64e9c17b830f19954f463198654a79f0b0c453c823114d4f363c582c2a79714cc25853a7a74e33ca9e4c6330ca14e6e9cd8224a78f0efc1e0938ea78b006417353c3877e0f0498553c18476089c13153a7877e0f049858cc7077e0f0418a82e90d86357a9cdd39b0fc134e615182249a3b444c328423b9a3a4e9c69c823b0826350211dc23b1aa94efe04c92b121c54ef63fa87b527154e8e360916884770f0468e83c30476))) (q (q (ReplayFast.packedGroup 6 0x52b63c0877f020e52b2108c2112415545e0448e56aa2b184475a55138b7216fc3475511818e1212a87c7890f1630c2a47c557185d42563c5948ea10b016ca7b4e578c860a3a722ce451cae42142079094aa1b177ca64550b8bee0ffa074c1d701d154062d495009007200c40d4709a98e1c22a84c78b0796207444f946b0e0e1b744d654db83ae536aa83c21f0569541605680ecaa071774a6455018b561a3a969c1f7073652d4969818ea9ef1e043ba877f0eda53daa77c07f00fa07c2a41c7810efe0b241659482a2071e043bf94ef2102440aa7fc00702452976531848d14b953f6085837505cd13ee02c8402839b1b741fb81cd09f553ee5b5851f16c95216a2f9484a9f302240f854f7a2e60902a7ac2ed06854b860ea92e0a9e707841c45497843e08844f39497137953660eb94d8a9e304941a151a38aee468ca1d54ef8c860a22a76c011019a49ca98bc21f043a088498b52f587364bd2a75c48d07ee164c9879260a9d3126c5384eaf802a100a0cccefb0332105475754b583ee0e6c1e5503fa07e52d2a73c21d04c5539644f8704a9c707f424a8592a9570d54a5554e18b6a16ec34754df815615cc33286a908da4dec076433d8ae619949804137867e0cf409b823ca9bb05f414554db83ce03c2a6cc1e701dd535e0ea83d8a9ab049428a54d38cca1d223d3c16b072a1e9aa68c21d04420cf2a67c643194553368c98704a99717bc31054c98bde187aa19c689286521062488840a9630d1ca5841398a22143409c8402a98f0fac1f3850ca5ef08841f586cd0b8d21961ad92f7045a21924bac97312ea171a4b6c96b12da171aa62c34f28d5530e1808f309777530c5e1851f1775530e2958523176d5306a6085230a362ecaa60cbab0a522eeaa5fc6110c2e2c6a3abc21f043a518a384d0c70a251c1638487570e0952f61a8946aa96f05dc0da4a4d81a607c244ec1f9149920062b3854e86330b6c36f8319113a20040e394b6913b0c644008803101e22741b787550e0152ee36f946b05b6505444d81c1296f201c9b64a71891a29c2752cea50b1952ce28994b70a194206042828a908304a41fb86e3108140fe81f9093082642028e2d22f238952462b5921ea8f30dcc14452938f7e205289fc7890b253d9609d83429cd7084c8f544f9825213e2733d47924e5398e7318e6b05fe399a3e7c7cf0b213cce24f849314e13b763c48b6c9d6b3b7475a8f331ec93bee77d8f5d1d620c047974ea5a27e4a4a0ccc19929213a8675086f91d493cce18083151e6538c624c94b29c03380417f8e309083210423c54b9841a195aa5bc135098152d681f908a82f7153c2a4817b22d1422630881ff211147d63c891f510493b5e3c685929d6b3b7475a4eaf9dae3abaa59c611211152c61cd9472839b073423c5483a90607c2a57c48d28e5422629586969cb7422472d46978f1a1a5c2c954ad821607c2a55c39b28e9523609d8340a133126453b5089a112103c84c4e3383624c02195c807065537c6085948c9bdf124c58c47b380624ebc3d982249bb737bc17e8e328333376c6f882fd1c69065e0cb81bf033152a60b591a582364692a53c403019a0b3aa2ed49500be5172544c34b151152965a5834f1665528e5328a5d2943124c531549f80b608fa757cf591d5e0c04796548980fe5222240c48108c552768618342a9371e24a0a54998ace1d22a4bc1810711525602f823c8667016c1995479819251e2a49c76d240152466ed8e02a91f0f2c4538706a9070784a4182cea91b0dd41765401800e5002a45cf5d05ea3cbaa3ed47d17120d1c5cf4eff86023bfaa44c1a10169521e130862686670ccc11f548582b6050c289547383fe51caa3fd47f1621520e1bc808924e552061bc828ca8ff0fdc58a547d86960d545be547b83f25052a3cc081059d51de36f870281d3079c0745475a11a449441254738f221ea44125471841e44c28d1c715234551be00c80b48987042426154158a5650542c9546d845a4f82a35c6df0e0d51a602a87fa974f12545d35467a326164aa32c1750709518e06282ce8d2f21b44478696a8c30b243475459a8b22c6aa2fc055080551763469078a8b70d7c03754598c222c72001c003013132a61968ca925a9515e0b88110a49b127492653dfa7ce4f7a13ed36b04f909fe3f8827ea673148499c52bf891e4afa45ac5c11169390e0fd8e42912f155444b54558ba21b523d6c6790f59514e99f901ca59f125c967523d8e4e48f2922c78f248949260fd924890ab148442a50878bde421aa1dc1f9287550b60fe942ca797155c9e54d39806234e2866c4d12199514601983eea89f174c871510b8b96442a9d4c3bb275142e606690b8a89b07ec94851e9891e47a2928c1fd24a11b862bb86e0a8971e6c8984e59826e3962a24c39d241d1f9e12787e6a7c304bc9f053698dca4da29b1c52d26c54cb62b4932ca437159c90d527d841a49f293bc56924ed20963c8882498270ab4609512b818e44aa862c5812189511e0ea81e101dd51160d78122a88703fc0915441888a032c24253098dda4c22a1fc5ef0be21e0a9b6c6df06514d16040807d21c1451e2c8930f08f115360bb854c953f2a7c24d849118892a7e55b848d153d425e2db85af0c3d41ee30b86111291393638f90969c8b3914210841520f5391672684091c89426e0ef81d70369) (ReplayFast.packedGroup 6 0x3bc6097815c9dcb3b9477855df9fca108480255dda00a0c5476355db8b6a1b5aaecc5df0c3e16d496f41cd902e0732aebc6c10975575635e92deaba7098cae8c5f50c3d573eab385f30c3d42f63c58c609efb42f41cc838d17193d2e30887069cfb39f47be8f4a9d5f16e47575227a44e038aae6c5b509f5569ead38fdf203613ac76655cb89ce3f6aae4c49726e13e6e7e08f9b1e1d571e02a8074ab8b2d743088b5aab87402c7f084d51d9d56ee7ef900909aa3b32404c3b10cde1d42194d4212b760a320e3c81d1032202440781c7065157061d6928eaab31e1c24c9558a93b04ec98490f1292a52723d4c78b03fe448c29587a8ab7f1dd43b486aaa64b04bc1a141bf871e09c43c78679037e09dc0e181c9264906fe3fe9145102220641b881bf241956f695092ab102e1ffa91fc61b0c3a44e21e4c78f247e0f22addc08903714fde2f98622a40702cc05588b6a1531e349fb509da152106c84e418d8312063475f4eeba4063a52772cee5081a3baa7adc3e71eb556e67908f1908263c52adbc2c9223556d674a82951f19416e826842320b548160ff920490ab155442a4e7f8c8639faa87c7872a1d498633d926095731b9455c4d398baa34e2a48c71b29215236376948ca92b17fca4a5369826a4da2996c72326594c861d493209077175441d542b8af250aa95dc49d257555de7e08fb3081a3ed27cbcf971dad3dd67ba82451e4151766b590bf8bf25172858c6a12aed3e6e1248f689eb717dc2e34f098f12163a783d54d0df61bf480f4e9d9cde3a72600cc012b3a42fc14a8e969d4739cc7cd8ea3052a3d6a73ecf4b09be13847694e7b970208a45ba4e719ce20a8c14e8f089ce339f414b8e709cdf42c47838e6f052e39ea783c2a31e0d56ce02a9078ab63050c0f855af8bde1a3aad6cf1d202209247b855ab98422bac2ab8c1eab53185434b506f8812107c8375189a02e104c7f6511b80a6561a414c85f1051151e0458547030537be6f78b1a9c0f381c88d91889cef3a541248e76ab47568c7e855a7ab4e3b4c2728ec0ab4f13a42738fe4ab4b3c6480082491edd568e78882491ed5568644385a29f3739cc7cd4b2d869e2cb2accd599069a0d645fe51df8f1a477c34d558f95ee0e446065575ab1e5552a30d575169539fe2fc94609ce739cc14b8e7e9ce739cc14e8f0aab3f2c3c58e834f161556766008297217d3c1e14e82a51e0d37be6f78b10ab37563c906559998660d445f74b3196922cc41a78b6aab2f07fc0fc8ac4ab2b3f047d984271c19564e27283eeab23185c30a8c60ab1f479caa953ab80f64eaaac6cae91739562e10f82b2ab130d641a88b7c9c0b094470250ab8b9e42aa49cc94f12720d3c49f55878bf208f2ac2c5890ab914262848550ab071a5470f5581852e3ae28dbcf8b052e404a7bed01509d63b2a7a5cfe51fba138c7604df99e0238746fc8df29e033c048db8efc9e0309541238f749c7f38741298df29c0f462426b84eb1fb537e612a82491c09093e1278e3f1bf20924703424f9efa3d2c1278f009efb091c12a8f7caaff387c704cdf3052e3822ab3d5671fb255fc7085567aace55fc2048e12aacf559c70b557f882a10847eb4e45aaf63912abece191ee2091c78e557baaf610ac20e8e10aaf7385c2128fd8aad355a47fe5579a0060a5c7c455778bde465aabacb3f07222b2aab8d5712ae7385c80084271fb155c6ab8841f085a3842ab8ce1d08423f82ab7d4db25c203c440584faaadb14bcab5c1310a295296a528b6ca7eb1e349fa54fba9f638ee291852b16c138e6ab58e3f1c72107c71d556baad610b42139068aad741ac21090708fe71fcc1ef55699c3210847ee513388fa44ca959c12d02c91e7e07d879ea4330a8c90c4a8d8d9a2a3204bc633053a01dc9598096aacf103c7f455659f663ed42078e0caac73f8c7f8840f1c3d558678c82a31d1947be8f795611fde102c7f05561882e108c7eb51ef9fd63f7420690109f1f3e3c8f7555f9c3a10947f0555d9e423e3414b901caaa33e1414b8f129f0f3c5414b8f86a15f42bcaa88fe108123fba857cfd91fd210348004f8fa15e3e3c1498f22aa830a648588f8ea3df3e0c7e982971e213e5e3c693ec9e9b1e3c8f7920e9d3b3a747cb82951e9954de3c5953705852ba6aa08ad9071e2ba2aadc2712541556676b861127d9555e308869ca113126484455558f1e0b0aaa9c78f0d35446e88d8ec8aaa3104c20f8fd6a3bb477434c554f8f52448aaa6cfbd20221be480a51e38f1a478aaa5c1ff2a931e442c991252645551e3e6818eaa8b11042425543a3ce4832aa0c39d07222e4a3d9c2950f6553768d094dd22d513de36e84f6aa7f02b4233553d84f60e9c159553b8a5a195aa33c7890a42519c88855178f021dfc321828f2a2e02140f841c7838e0dbaa9cc56d08d954de4538704aa530b9c00c9528aa6b087c15855338cd20ad2a94c2e7002654a2a98c8a7266554be0ff8592aa5b156ca55466d8cda171aa95c66f0e9d46fe136826500d60902842c7810efe42148df8240aa53034ca564a8d821e1302544ca8d15122a6a546c3551519549e27d8514aa4b1b7c1a79094a9cb1b4ca72552383fa1e2424d9414a8f71e24246947aaa3f07dca8f55038d42540aa90c63110e9547e1cd9094aa3b07dc84a551b87d20f942335519821e35aa603c395180d)) (q (ReplayFast.packedGroup 6 0x84421f80f51ac215e42bb87a50b2a315a632cd9b081236223d2c57d0af215dc62280f50f4a15dc2bc857d25063112620c79321dd2ac63698c6c8f4b31aca64861f093a17cc55b8597818e12222cacdcf09ca13a46c4937f19c9111e2bc85770af6497c63142118afa15e42bd8577088e115c22a85971882318c2ca87a518ca12741088ab08f4b15e42bd857d21de31022cbc57d0af615dc2b184411885111e223844f1a6912b60639230888f14b42b384470b2e12b4045844d07d235842bc857718ae108427584d30f4a13f466a47a5884210240f08d93021a122434085790aee31ac516843f01ea10243d245978ace35842bc85770b2e32942108c5709d6134c66ad643193132d63bc847d0a29329607a843f0ace15f42bc85770b2e31140ec84fd09121a0451683e928664da46359441081210843d2c49d1b36323c55b8069299512b62b3857d0af215dc256852d188912b625684fd0f4a07b43c084888f4b159c256850109fa0fa46b085790aea15dc0f880870a5a28b462b84eb0aea10242108cd5191e041497144ad895a159c22383e9087e03d46b0857d0af215d42bb84570f4a134c6de8c7b196a14b45168c45097611146528515218e00f40748c9901ae2ada652c50508fe07c23d2c5790aee14b462b44ad9ac2175c22b8cd909a612b43d2882b21e60fbc0198ca499b3358466f83151a1133462108c9e897717c437285c6888f111c25d48378f261aaa31ec40908423674a348ca0897715f42bc8577088615b4622443f887e358407a83f321a201142168c83062a321a250c3f3191d10fe20f8d3487e3010c86841678c7a171a03dc57d0af201ec31b843e81eb358466896410bca17842d685ab0b9216a42bc857707e234540b38dc70856104464f8d9b007e517c07a844f0882373c26d963518ad059e2f083f11a2a0c54672830b02a635ca07acda90c62212441b90db0f4a218443f81671af203d46de84a11b9e11a468b90e309d20a4414b8ce51a4a45e49089420894350e46b640f58af215ec3598dc5095a12cc6e784d701ea511467243f18b9210b4214869507e212846498d031b4a0c540a88cd8894318c442490db10fe193a1f8c429085a104c1f885a9097616b425044bb990e3404686939f1a11128625d8cbd0882128265ec3ff28be326c27e8c988977323cb228d948943128464d84bb193112869ce84a11b7245e418a8ce2894313f418a830b19be054c6b743f188a61a5421684130b6216bc2e485a90af215ec35983f11b8a113c65e8d11193a3664151803100aa517c25084450f4a008c07a84b2ac8317946ad4d6d862a35b2a1cc315062233940d78d789adb433c67241678542059a668ccd11ac112ee27e84ba887315f42bc84389a2f15e42bb855c895b15e42bd86b30959334668b8cd10842107c20e8c9f1b8e05440ad8ce5061a35ca668cd170b523624209842d085235ec6468d85273a13f46c0857702a2056c2968cd11ada135c37c8c5e9b8b15e42bd86b3099e3714a1c84ac9b8b15e42bb84cf0ab936fe04180229a2f34d42d885af0b5a17242ba8421083a102468b8dbf1936365463e8d0d28d2015401c96411b72591c1f790f309ca338c8bc8dc5007a04142a18023019643d2b23c0550b6216bc41390db1092369418a8ce3007a041422280229b7f16b42d48dbf190e323c01c9641193213f4202801322d159062bc857b2c8136fe6df96451a01590626986b32c820f7ab22c31502a233526dfc5a9273a13f46df8d090b524e7427e83152c87054466f4dbf8b9215e42bd84d30d6612b43d2882b07de43cc01c81511985345e2ee85c90b5215e42bd8d9d1a2e32846e4939d007213f46df84d30d660fbcb20d1d1095958fe03e80830fd521262be85790c6210da21cc079087112862be85770fbe212411284a10486035403a563d820a008a404c573101158ee33b855b2c73124c85456378f1a16428fac1ff23e958ce02f9632ac6b08342cd50b7a16e0902b19c5ff080558c63748512a62b0dec98a56298d0643acb1482d0ac5f16cc2d58624ac5b4a9c17446c98d921b143c1562b8dca1e0c3648514ac53032414656278ff617cc27d805f21d558962fa823eac471afc35e8782ac4309748ce553183f61e2ca9882c2ac3f1c741c4561d83f60e3c1e651d7817e475aaa7c5dd0c3d19b63c781ff0932553a32fc65f0cd9586e33b84970d3545060fd961a906707ec05e878f0cee125c8a0443ba7aa20cc21d561ba4120382b0cc7990d59584e3c69612a79f1e241aa93cf2221585e3c3849f2c2621ac436889f111e1bfcb0ac7630d39584e0fe849f0b2520361a3880cac2319e405d92baac1f010c8e3555f9eea386480884271fb93e6e80a901b09b23f927bad55f085e108c70842539f3609367ba8253049a3bf2b06c15b23dd582e31e844cac1317ec3c15607a87e187ab02c61f27c5580eae98626ac0317d413155ffa1a211b2afec0d71d3157ee2d5844cabf3431438d93b70e91073629181ccabef4b9c16a868d2a1557ce1f395f282e7048408f83c3235e07c40b99286abeb1b5c3a655f387ca425c72055f1a6d6008c8d7805305a957be2268468abdb087416b55eb801a005403a55e983f6566aaf3c3e907ca11aaaf2c1fb0799578e0fd878f249a0f32aabc7872aad073633b87870c221a74446889310ae0732af0d20901bd) (ReplayFast.packedGroup 6 0x177c0b340fd81ea14b407e41e98d120fec244416798ca107c2098d7a81fb03d403d8517004a1b3c2bc81c50aee31b40988cb509120fec10880fd077a0f0463c8c2d17f6107c1a7953681fb009403d85770af228b40988cb509120fec0b380f50a060fa42ba87830c8a171c2ef86a518d612743088ab71b1236f42228209084213544278c9f19ca0404960407b81ea01ec01280fd0d821b0c2bc85750aee14b40988cb52c460f0411d8c7518e62fec190815318ed03f601286c10aea04c465a962318f613542688c79089e31fa03dc4870fd61a0401285ad299207a4358857901fa28c451a8c6f083e10b4307860900f6111c21c8d7c888f1ac49be8c93087318c42d3884880f700942d694c903d210b420f807b096907a601286c10d861ac40f4407b804a1b0436186b1083e10b403d40fd804a1b0436186b103d21a5420f842d096a01ee21c8d6500f603f221cc6c10b5a4df4868845b1932011464e84d1190503f62bc857b1afa360465780fd0966436421c407b8af215ec223845f1afa360469180fd0966436403d44b59b164df465044479826356a0f4c5790af636a46b48dbd01fa12cc4268835109201ec21c8dd11a4a304c65f40f5804a03d40f48779088e128e360915a888f1de4a638685004a52cc22385e721a200347ad4447804a128c250943283d303d401285750fd612240f483fb0422128c25083e9088d128e2bc8577297228b2108c3e90bce4344006844682cf0fa42f1816681eb03d459a41e9ac461b0435e81e90a2103d6251802504221b043bc94c70d0a1a2407a85c6894700942f384a18bbe10fe21f8d850852362221fc41f083a371a108c779187e340a07ac77501ea077c2208509090903d600686810f021dd43bc80250aee144c288847d21a250c493b8a3d124e127447980f51016150c0c0846508c6273c056896b072e1d0c69840f583aa486a012cc7d042203d4012843707e610fc208842b191d10fe6ca8415193501a625a843e804b01a4012443f8dca04e2034c211087e03d42f98dc70b2a10ac6c940258aee15f4012821101ea3584201800700d2312c2bb857d187643442948db909a63612034c403000e517c10880f5094643446b68cbd08423612012cd1500d2128425a83eb042203d4012843721a211040069433090510de21b8d850812365221bc411083a35ea012c069088212841fd8d1500d212d41f58211087e03d42be857919c60fcc868800d004a010ca19871f0b8e1fac31581e10a9e116c41d842b1b8e369465c8d0d086e372241dc57d0af2324c64f8c81190e328421bc437054620ea671cce3083a34d2671c2111a95128603482110882338c25085950be64e746b944a180d211046718211087e03d42508dc70be6366a671c57b0aee338a250c0f5082210ac250843f01ea36646cdcd27080936662f98d9387e6327a68ac069088234526b9cd6d1b0a108464d4d6d885610746464d159a0201a261fc77508fa4d6c2884069842203d42be85790af615dc0348c7d145e318c6228a2d1a060fec61f8d151ada1444063876b0dca2adc2e3849d18d635be32e86aa987f31f461f4d6d8aee31f42bc821100d215ec631857d188a340c1fd8a2d145e03d43f58d150a221b942234d158af215dc2bd813118c5340e287850d03ce1de42444ca5841a4d7a63ec21115631e54a5c4595842210fc6e3841d1b1101a603482112c6a15b403444b98f2a195a034c3eb042203d42be85790af615dc6318c45145a2ac41fe83fb187e01a40ec80c7019611fc55b849d18d612e42ca8c7d0b8e196c233804100764d6263ec5790aee31f22cac5770af228b41f58023020a39f462b44b9a1a215e42bb857b18c6011401f935880d315f42bc8577188a30fc3f5857b18c62ac41fd83fd145a0fac108843f01ea358422184450b8e12e462b80230b2a01a463ecc6d0af215dc62b85750a5231f43c986c880d315dc2bc8c6b0c46127455b80a700d116562ca8dc7089e137c6c440698aee15e4516806901d930fe2bc85770afa3114108843f01ea1a0462b94c90af215dc6e3852918d92ac62bb85790afa31142bd8c6307d6084455884890ef222ba558c5770af228b42be8c450af6318c10880f503ce58c428987790dca120c223c4430b8d08462bc8577088e084461f8ab11ac1319e24184850ef2079c28a455183c21542108cca50422319c2b38cde98cf084465284471a06345434086890f0215ec2bb84fd273e319c24e8ab31a2f0824ab74d158fd634260f0921a9a0708446528d018ace152a671c4832a221a04559849d18cd337e24184850eea4bb22a5c5490a961dd497c4cd9830248ea652c447187e35842bb857d0da6312a61fc4470afa15dc61d84470af615dc6288ca5088e084407a8577142e286461f871b286612d466ac5670a9132962238c378af215dc62b44478ada14b42238211285e14b421f80f51ac215f42bd8c370aea32942ca4c3f89061fac27e83fb03c2154438fc71f0e46171a3d2c6810fd50846108843f01ea35842be857b0f4a110461f8cd50b2a30da66ac57d0af630fc3d28441042215dc62180f50aea329261fc7a5042203d42ba8c3f194a33543d284410afa15dc6254c3f99aa1e942208211087e03d46b0857d0b2a30fa66ac7a50aee15f4220852d1ac21b4c61d4ca5a3d61e5438d81db29a6581a3d2c4470a5a)))) (q (q (q (ReplayFast.packedGroup 6 0x70636f81c0995f191c1bd828e99431a04ad9463b8c7218ec3c14a4da9de293264fcef91d660bfc76d4c9d86160c0c83b4c9b858e4b0c66e4c998fe2171c31f90e0974f29e45d38bc08d0f0a14343920699272d5424a8b68991f30fc646c10f21e1321e2b390e899071d142364c818d82130263cc63f18f131fe15d8081056531f63b587790d5931ee33382b298f33374144808505a931de06387a498eb05b442e4c73817a147c8f4930f2c2531be33286aa98db07e42ab859098cb18fc156942098c707f489f4c4b8cca1e4c8de4c49825e527a621c38b2a82457a416c82d1e460a7c74b4c3f8dda3d9261bcfaf05fa3b4a60cd3bd04f11d96308876497f716d45f9c5ad0c3d2f6e17f8311062a3b52450c55b11412cd60fd839d012a489a51ac6dd0a463d2a518c36126a522ae1c8920e90ef0a6c32a88ab10ed21760fc85572c6e217429e489b89ca5142429c3ad07b121364108817092e19dc05e9275017a125c410881f0f7e223c06f961b0122193423448498b064ab241dc5b50b5a1892414c3ad25452056062820324290eae10283aa900f03fc091814123810ca67a78f370402313419440e3807a58f206ec0dd0386038a383c787103a207c44f888f2c2a1c1a3b2c52b0f1a1264a5d458f89ba136c76944ed8b1e13b442988688ec302f4ae4453f8b22217429f43d58f360f523adc3ad26a51c8e1808f248e3f1e6ca3846bf998a33dc68d4137850e0a2400c81368d4b127c8ee914c8d0b0a1c04294f88c8b09141238e0c8c7b38147b4460f8cf21e34b09849f27d918263c69613093e4a6a2d3c1f524dd15a62b4906f20e104de2d985bb05da04da2caca8d1ad515ee30982588ad341ac834841320cd157e10f82b88a9b1194b05846c8a9716e42d8861e8a87041428845098b6e16bc31045058b7216c431044b7843e57b225ad309292a5232259d2c5036512867388f991ea20a5474f44478baa347469c432b807a510c0cf90f4838314ac3c4861706a208a4a35941511360704195443f869a08a47b4418da2621e6c313418b831a39940c58e8487f707bc2bf81dd0b0a03bc55142118b06161407e41cfa92a0344b1941cbac264494aaa41c58ab24bba0b3c1f923fd009692f802481fb17cc1ff407b807636fa012c3fb0af615dc2be807b188610fc10885030a2e58cc0e581670af2311401286cf0eca07140e7875b01fa180c2f98c4b0c4a187c37f93e124ba226c5f98c19100e0d3ca92936d0716563c16c818122d503f62bd85770afa01ec62183fb087e084428284fd1412281c2bc8c4501fa111c3b88793154622642b39270888f01ec1fd843f0aee15f407e95b30af6310c108850309fa15e462285750e36159c3c181e321d110fe0b390d107e6010c076807b07f6059c86880070ff641e455184378f264fca1fdc07b02ce009436b85770afa15ec62186c10d7a55aa1d5c3ab2545084603d8d73087e51a421b41cb80f615f42bc8577188a15a40e541e982620746100815e839701ec2be85790aee31140b381cb07e205dc868804503a1072e0e5802500f615f42bc8577188a059c5048a070af6310c2ba846d03d2303439383bf02f64cb42e386e90e861cd433787830fe248f20f4c57b0aee15f403d8c43140e00942bc8c4502f6059c504932d0b8e1ba40bb87610aea1d0c0dc81db040a306439a871b0cca19bc3c18c49174a1fc40df8bda83a308040da41cb80f615f42bb8761039607140e88091016602ac5d28aa103d219342318211052e0a841fd8c0d22c20dc469188150f7e108406c43fb8af615dc2be8c431412281c05080af218e15e4622932d0aea1c9c9a884b718760fec1d48d771aea139c66742118af615dc2be8c43140e15e46228a09265a028405790c7016615d4108872726a212dc61d83fb1a2233f42738cc287f70efc05780b30142480c0d591af21020e1a108c57d0aee2e940c2857922c2344467e8cef053633ec0d58cc309ce00dc2af882907bd07a603d857d0af215dc62281e908b252420f4c07b1b1618f420f8dd082cf00942ef85e70b5201ec0b3945f01f903d6582849d14a101ee07a807b004a1cdc93f40f580f61e542bb857901ea07a41088355185908463cb807a83d30fec07a807b0af215dc0f487970f2630b41088c6a83d30fec03d85790aee1e4c63585790aee15ec63180f500f60094348849d0c222adc39a80c71ba207a421cc5df0c3d084601286cf0eca07143ad869504210fee3ca807a81eb01ec3ca80f480f70fec2b3922500f630da1fdd22500f615e42bb8c57088e489403d80250aee11042a58cdf07d61b041fd84fd142e128497d87230e3e10e42f18462894300943428f5b08721282223d2250af615dc628807b80f6488c2b6807a82f71afc360854c80f715e42bb857b00f6318c01285670af215dc2bd8c630e3611040bd86c10a950b0e2f9939c81eb15e42bb8c6c80f703d403d82c30af215dc0638ab7093a47f463542c380f60764a9d40fd81fa33446c442118586229c38040f59a1201ee03d8b3501ea01ecaa284fd08fa340207ec41f085a323203dc0f500f603f43f584850a5a084221cc5e721a200342e342118d021a1401285790aee28b46358f5b093a179c2f185df156e119c231953f01562ef4581874518da0e7c3088d7881fb0fa403d81e901ea009410880fd098213f400f84892866) (ReplayFast.packedGroup 6 0x3c00e8d250ae627843328691012202d4102829113ba15b44f884750ace27a42bc8573122a05b40fa855307aa02944bf80bb077622fc1ee83e507ce35d4433886910da20f43d587c9219211e423b819101b60fe421a80f70232018400295a11cb511d624f849513ea08144ee440d83fa4c6c2c843d5814a25fc1f383e90ce219ec24189dc840b0f9c1f48d10814b081405283d519aa0cce8a783a5003a16f4a1a828d240e1dfc06292730f2e51c410783c3004216dc0c181f124020cca1eacd5b040a24542b789f103f20f543268d3513ba0294062840d091a35cc33289f50cee56a449f846124a9103610289150ade27c41ea8d3513ba02940b6855703f219342be83e507ce0fac2468d730b1a219c4368873111e171433289f50cee1e3434b8509081a423c6c3907d0a7611d41fb87d50fa2279436c94d4881b155c1f38427081a01cc72745c58aae0fa4850456fa4ce02921eac0a524ce2784a8d809113e20f541f283e908c6081448a856713d205b42ad895b03f234d44ee848d1ae60e7c752450993ea24fc30a869c87ab02941d1c3e507d254fa1c3c3e507d202ac2b9846a840b2054052c3871b32029430691510ade08144968d351232125c2e0831f00420bac00b85b7074608fc47f83491f7224b447f892f0a12184c6fc928f0e8a0eae0a78eb487470d842e0831f00420bac00e85bd001e35949a9875b0e8e0a3448380b51801081618f83d5040a497447f42058f361a0c2de820507560e8ca2596290b8a097435643d58f36005c2de85b7048608fc6ce95c107a91836052860d070d1ade19a823e8c1b1e5c8a8890d041633922a8c77905a102961c38d9911a615bc2b6818507aa1e5c69a92010f2e46e42a9838b074a15442b38d7d014a25c451b8a0d012a4b44303c7cb279502962bb81f507ba1e34052914d117a257c4b489571266219c05e867727fa05b438a83b70faa477c3068607107e217435b95208aa307d42e085af0b7a16dc4b68a0913a228fc04a80bd092e05ac91b43d98f2e45ba1eac01d0b7a0f64a2583d503b20e9414691da87b31e5c2e08021003a16f41ec886505d635941468d8b23b61d1c96443d98f2e00742de83e907d6236c1ec83a50e660a346bb855123b5236e34183c303b207746bc90eb0f060cd42e248d3ab820e1a43cc9b51ad628922b7c87911ea236c469856f1195234e4699157003a16f40078185016a0e943a3828d1801236e43c8d8111e921e643c88f911b61e6c88248db90f223e43cd8573003a16f400788d3016a236c14691db03b20f643a38c0091b721e447c879b074a46e243cc87911f9233e46d8d6b11d921e666c88df076e1e342a98573119607e469a88e70926164443786770afa36a4467886511b61b7c43c85670e2a23c266cc5731196490c66c88d29b53184c8544cd987d60fa466c88f102da0e7c8d288ea9b4b1e24295858a9b3b0eac1d196289b3706c46004d99870e45446c44d959b2a290c3c68a469b2b1e1c3c48a3e9b2708141d783d29b1746f412e96289b13250c00e800f016a0f941f48d858cde118a6c0c3ad22ad35f624a849f141935ee4868d6b124135e600e85bd0eea1c7414690e09aef008400b801d0b7a16dcb14828d030608fc8ed81d903de079c8988335117135b61f483eb27b535a63cb92009acb1e5c1d294d722d520fe90e883f10e1352e098850e870f352c4718d3513ba0f941f48d6913e235dc332846b01220e1c4ad80b3122a35cc1f483eb1ada155c6b243879a9635a44f883e907ca35dc4718d3513ba19946b9846b012200740078291016a0e1c4f489e10aaa35b624a81fd1ada16326bbc5730b8200842d783e5001e0fac09186d71c0e27826bac5530b1a35ce29289e09adb21b486492d09ad315b48d4801d07ca003c1f4846308ca19a405a4d65a7b627a26b0c52b2ab1352e6a580612be5352e4fa88e31ac21e346a589f09ac3238c4fa8d3513ba125c05e8d4b13e207f407090c910da4afcb094d4b9a6a277433b8497017a352c07087bf1126555c4fd4d5b99aa27a26a5c1f524f6245266ac3e907d61c6c66a4d358d1a0f9c1f480d10915349633283e507d2118a691c2711a29346e3c89349224a5872688c681090534363b9956c8ea71e64911438782ee4c12156c943055a05dc50a8175138e078493d8a191a222784686879101221d4c1c389ff092a02cc4b1838f26dd0e1e1f383e909161a344c39205070d34469528d109a2b4b4493692a09a230ab40f080ab11d61d4c93d8a1903fa02441f283e707d228743c6849f090a27fc33b84630c9a45223a9c3e707d202ec05e87529a1b02ac475494387ca0fa42324785935635ac508475393fe1d4c4c343878166258a156c5c10b5e0f9c1f48a1f0dae1d444a1871d070e4a7c3a682ad0f0a1db43c987970f2a258c50e89e114320e648b3848306aa07fc41288eb109a27fa4a1c5af0b821b5c50f802107ce0fac4e382ed040206dc7948153029e04fc103850f1432284436e85211c7a250c4d582db208a40cc1888f3092870d141ae835f13c2250c1c681ff212a09547a44d09a50a4472681d4032186042c8744d018f7a4bf267ecb0f19f70d5458e4cf784023132677c20b0f3633961ae913099c70804a5b4cd18d561ab42f991a6999f126c661c52b06aa51ca65fc3410bf61bb49ce4cbd82b656b265cc35d2331)) (q (ReplayFast.packedGroup 6 0x14ee24988e310ce4644a97895f1249071638a81c50af236540938a190da61f5a27cc4a509f107166ca812711c6071429d89a90a7a19dc33c89ff130621542aa80a5132e0d3c642453d9b2a071429d812707ce0fac29e84930b1a16dc36e86df0f0916de38a8579076e238c3ea91a310ce2474a978573055a0ebc002458d9b2a071429d853d092626a438a8579076e049c47185550b16219c43487d50f9204644c381f90f4d14f64d483b7024e238c4ff8855132e1b7c8d18119123114ee38a8579076e049c1f383e907d623ac42a855511da233c36f84a70faa219c6d2849318ce239a253c6770cf2239c69a88d6838b05bc38a8579076e049c47181fd093e584c43381c50dba225c25341c591c6584c4338579024e0f9c1f581c5142235ac4d586df094f1f5433b8679122a27fa0e2c8e32c26219c42d849f03fa15e42aa853f0a7a129c0e288c30a761b7c3ea86770cf2280469a898a8a77238cb09886d111e219c24f81fd07ba16343ea869b27de1b6c318860b0de621d40e58609014a25e20e2c8e32c2621cc43381fd07ce0fac0e2858d0faa1b6428a81250fa202ec05e853a8b1b19dc33c853b932e34d44bc41c58dbe07f430886d31165064e1f383eb0dba1b7c4b64127944a290c2bb887110ce064c6ca8a470a7628ac09387d50db2238c1f383eb0389049e2c6887110da223c8648867107a28945218a1f19aa28ec2aa8193148e14ec46383dd0e221c340938d35014a283c2db88fd2aa64b44928942927de0a942f485cb10e916de09380a519aa28ec38a89d910e221cc4118193148e17042d785bd0b6e459c497944912ea19bca9e412799aa28ec38a89d90e221634438886d111e219c41e9145144a290c50f85550326291c29d8d95118e238c4cf8ccd000a07fc8c2893f23c60e2c2e5812711fa26a450792ab10ee4a82666c99f19aa28ec38a89d90b1a21c40c98a47144a365452188c7074a049c8a788fc824f238c1ee81fd0c12049a515c3b5077602944cf458d8326291c5128a43093e1632438ca251486287c66a8a3b0aaa064c6ca8a4711c6584c2c5858d91fa124c4d48a0e8a13127c34d41c5aada1a5a0c9ccd51a4a28ec2e085af0ae61b5c497816d144a290c0fc8a1f0aaa081450788e3199a142408d81930f8e1f2442d8869232216343aa81c510e211c451541938cca1e4c1f383eb03260e2c686874a999b0084007812294570f941f38eef09a63b8a512c56d07ca0fa42318465003a003c93d92670cde02d2510c3590f51282630b83512a4527ee886952e93eb082c41449f183fa238c04a94ab073e4a440528d9f131d27a6326866f0cca25c4308869891ff123424c8a0c87a7170401085bd074a537447f83d293cb1e24a1d49e18f2e51c24eec21310a526fe7c08f0f052e3f0a304c1fd0c1126d67c08f0f052a3a0a4d8c0c52375255e33d94ea9267238c30b8933297a26e2499c49922511f5e43c895711c624cc30887d690f30f9c1f586dd0dbe21e24d4c3e707d254424d2c7990d55265e1f383eb135235ac50048cf87ce0fac467497987ce0fac4bc8d6b1315261e1f383eb0dba1b7c6bd497f91c61a5a4b6ca211ad626c24afd1510009256e494917513a1255e1da83bb014a265a4a7c3f724c1250e15d82b507420a3a49fc78f0d3924ce33b8679141234d44cb48e391c6146c2918a1e91c7238c50885291455245669a898691ff0d7417548e38a2e234a46dc7c910360f1a469c3e707d6352a45fc095199921964328f1c917b46dc78e48659f160a54748485d83ca1e0a41fc2a31e91205601c85db1a9e12c23e5cf1d048a3dc234bc69707ce3fac2048ffc8eb7176c9cd469787ca3f72306c3e507ce47ba2e2d02905fe418a2b7c02b0baa3474112454d8bb6089229dc6790cee283c69a899e8a130f941f58ee721223be426a90a488eb1dcc3a543f98c061a9a1eac573256907060fe87910936164c43690c9038201841f283e72acd070610287930382199488b41c1908a449c4c14191812203de326959c817f00143cb80a501ee02fc4cd899f01b719dc6b040bf891a1634433883d24c20fdc06d80bf0c2a1844900894e81ef1e5c63740db87ce0fac5238a291ad626e40e09201129502fe33d9638800b036c4f883e7000a0fa4a8889dd091a02944bf80bf0cf635cc2bb83bb07ca0fac66a80f7023227a448a855703f21634433883d0f5611e423b812507ee27946b58515134a1b644fd878903821f5449f853b00e6395420790828233335400e83e50ae602ac2a640f799aa27a4002816902da05bc48a89bf0ae60ea49aa40dba4ce001600e83e5001e0fa406d80f7000a361405a4005800a49ec4f8400581ee35b44f480db0122029400289f512fe238c05d801d0b7a07f423a942d01be155c3dc8915228a02cc8aa828b12b609c408c40f781b6024400289f511c602944bf85530ada50b44f840db81b627c42b6894281b700144fa88e3014a25fc07b8553285a036c2b389e881b7238c052800513ea11d40fe897f0cf2154c8ef80db0f1a453494d93ef0b96358c43391450d7217ac8aa863310b622fc1ee857310ea24543868870823349e44df40f791c611d40fe80a512fe00144fa86792bce19346b991e281b7238c23a81fd000a27d43c680a512fe19e405d8553229a4fbc8a3886d2192106c070400587ca0fa4332846711c6) (ReplayFast.packedGroup 6 0x157a1b6c3b10c89086e31e821b1012242210dc21b062f046c4c2421b849e25f41cd81f713321e3c33683cb103e223c40c880f103a2014379897b02d60a4436d92d306de0c5c18d836d0e161d7c31a85d9006201dc34b821b13261fd486b87b510fe4ebc9e8849f2aa51bce110821f074e468236dc24f12fa0e6c0fb89990f1e19b41e588210f9a46ac16d8977044208742a9863d0cde04bc8c683428d2f093c4be839b03ee26643c7866d079620843e691ab0aa618f43ca93f88cdb093c4be83551339191605995348c7b170c2d886d68c1b0244a8340a9815254d2305c3ad0b9b087c63d45c1843e0c6633782b2849f088410e824f197225da127c5c1049e16f44bd8221043e267418c82db069640b48118f931e4e1d0c1d685cd2055181628282528b9b0a5c4a84319841616f44bd8221068a0d8449a82db06322664414895104463c3218cc5bd12f6267416d89350b82093c11086910c26141418c903704460eb44a8424f849e17062de897b072a4544484424f8f2e082c898820b0b7a25ec110821d06ba0d844bb893505b617041118951075a20a45ed8505029e093a2e0c2211e1916f6110821f074a46821e9c18107a516de002820902424a1c9a7809b01d516be292866c8b1b0014104858d00ce4b0404e92da8b1b001407691bb018602722c5c2df071115a62fa825f22ed14f627e92e68a770e141c08647194513e633b838689ef031c07844a7876a1e2c36e885909ed0fe62ed85cd1e410fae765858f1d990fa680283e79d8e0c5478c43e5a1763f520c5c18b1dd10f760fc81f703ea2a5a1e9c221043e1c9c1c443a383ee07d447043878f1e4fc2199d24d2aa90ab63c889fa83830aa498a419382a209b20b3c6e309f1049e04882ba8233156c3d340bf817a12548e594e2814b02541388e788043191431e401d8eea1d3200bc6d306aa54c2007c20b06ba1e5c1d283d6800b003c00b80210cca425c30680210cde007466a8209000a0ccc1e9400587ce0fac512852f1ad6199484b8005024e0f941f38e4102b601ccabb835912710086010909707ca0f9c8574021944a0f9c1f583dd106d00764d48a2502ce049c47189c713a224444e1855b017d005e00789a90231003e00e800f07ca0fa42b98462801f28940b381270c9a003c46f88f50cca49e40c988f91826129c84480a4801f0fa4a488a2502ce005c1f2800f07ce199484b81930ae60244720806100ea00844e389d1139a27542aa8bbe804316bc38e83a924f24c840108c1328da4c7c3b5874c83270f941f4857308c900765128127003a003c0e08929119607f41568291016a0e1c3268665125a064c7184387944a24a40b38911123a33544928555055a0e8c24d812711c6318c435889f07ce0fac1c3956d266d0e8e471838b074a461400243878ef21dac0b389110e3a049c51289290f12261c471874b0d9e1bfc30186110d4e24b2156ca251252126c09388e318c621b4447816712221c742e085af07ce0fac34b890713d255b41d3876b0745070651288e303820e1c84b8d8911a62894093801d07ca003c1f383e907d6319c55182ad016a119c3a087471c8240fc0ad81512aee3b9475086f9030e15a2156cd890aa60e1c1fc866f05590fe684b801707ca003c1f380751c810ab61f383eb026214543b9876b0b8216bc9008005055a0e8e36b874a870f0f9c1f581310a2a1de43b58c6e855b28940b3812711c60e9ca5589d0840b1c741d3918a8043170401082eb264107163b9874c838314bc34b416799aa059a0c9c3e707d219c433b84831231059e512812703260714517816712d2081451781c113ea00120e0c8e3038223c2102c6670745059e3c488e307ca0fa43328205140a0ab44788467070e118c04889250aa605ac1cb8166855b238ca71886710e64514411961d014a556c4c741c58326049c0e288790cca1c542bc879306ca0edc1f283e908c6119c2a9857301220ab43c5895b0f8e48ac3ea42ad87d20f9433284630ae6119c50c8793003a003c1f5800512fe27d405a9471221e054c3a28e06838b08140e282ad11c6049c48e855713fe02fea5581f911c60f9c1f580bf07bb1de4ab6897e855b19944718573070e0ab447583af0762001468d8962838b19942e085af07ce0fac0e2857312fe55b436b918c838b155409388550f12081433287150af21e4c1db88e307ce0fac0e28987123224846b5890d07ba0294485867b0faa219c246858a87bb1e24846886b10ce227c3ea94c50ce20fe20e2c55503f2238c093858d13c9064e09388e307ce0fa41f58d950326287451f8a3710aa15545148d6b1372071433883dd0b1621ac436889f2192223c29d80a5000a266c3cb867b141a26a424588f903b224cc4a5836110a6364c4b889f1125914ee36f88e3069e51d4381838f07221b3c4b8880912590f761f383e907d6319c47f41c587ce0fac42a8a291ad626e436f87150aee15541db88e307d2468c3ea892d10ce1b840fe8c67023223e20c9cd95076e049c47183dd038a28544628a2f032615dc29d8a051a6a26a44c788f10cf207f424f96130c12183c43391e30c0a182c3ea870f0e2621d229dc57703260edc47186770a761f5438787130a7a24940fc855b2322163643487c90f4d14f62498677118a257c471952f10e6208c436888f03fe0f741e691e30d3a0e3c302860b10e9))) (q (q (ReplayFast.packedGroup 6 0x1c6cafa481b8f2a26dc5228a330f160d3c36f871b0aca57943a6881d0d9e227c38185170b311f5e3ca9294894303542e08221043e46844de801b001a02d43eb895887231f442508391072e17044ac44a18442087c8d087d1137a170425047d1a2ae0afa3b2c36b0c6917b63c58a40858326f40b58912857f0afc337958b057f1d94110821f2342086c10e87d112aa240c4b5816b03f2206c31a8f6b06d60b0415f82db12a617b494789589037088410f91a1049d17b62bb821b0776088410e87912646208440c81d30bda1f523e8c7650442087c8d0821b04e2273c110821f2342086c138824f043e3e3c11091a10cca274c24c8fca8ecb4a3c3b287d08feb0d7c19d47d18442087c8d085c10fa225623b2c2910442087c8d0824f0ec91f5e1cb86da8fa312847c14765843e3e0a1dcc81f111e20843df821b043e554c1dc944c8e4f4c8caf288f28cdb20648a28821077602ec0fd86b9064e074a13ac36f04ea0dc231ac2211f3d188e31195a28bdb1b64a78457d8166243a2a7c033271511e605586da8773193404882b8876b088410e8cb884eb09d42f64383848e383a1b6c0b50db50d9e04886348537466449b424f849e25541cf890e849f0e4c1ca89028437086c127829b0eae19b42be84950fa223da14dc24f0e4e086c14d8221043a087c3ab936b21f20b3c46687790ce21db43ba88f7016e078498b8389240223743c6821f11c207fc1b388d1071e3e2478c82972b350d9e47081ff11ba23642bb836706da0ec4464834723ea0e062ad88e886db0ee4110821d043e40bc7ca87d71ef50d9e1c586450dfd0a6e393821b0442087410f936b059e1de43ba81e1262e0e2414d893b126e0b6c7d2429b84360a6c9b58779262e1db41b3920113450d9e10d936b043a087c87c829b049e0d9c4f982210eea0b3c0f08389137a0db41a2876513f10db610f821d26d61dd43bf876d21f20f0c2d8960727c50d9ea49936a8537093c0fe80d50aee086c1b6821d043e1e4414d838306ce1a5c991838126d60b3c3bc8671016e4c5c3fa89a686cf0a6c110821f1f4a0d9c7c4438386ca0f1410f857d0fa20ed41c5831907050ed605e81fd043a087c9b582cf0ef219c43ba81e103ce4c5c4db83b5069e29121dac791076a20948fa94731042154c28b881708f211dc1fa84330a26153c5138a330dc604a4a15429b8436093c14d8221043a087c9b590f9059e1dd4a7989d28afb0db410e821f21f2282a14dc79103fa0db4110829b23f24c8c1c089c107a6280c2ab9321122d0e062a9884c85370db410f838b0702270414d89552a6a0acc048864d259d0a6e10f857d259e0a6c1508f0a8afb087c14c829f1e15093e127821b06da281c39389470fa228f433b857d0442087410f875726d60b3c479866d0ef21db43ba80b703c24c5c1c489b3139e1fd490089ec8feb0ee4110821d043e1e3c0fd8fa51f123dbc3ebc369064b0dac191832522b91f4610e821f21f11c9e10d821d043e43e439347c7ac3e0eca3c2c6d906851c9e10d836d0eae1c9c3c2866d11ee125450547858b6216e4121821d0c465692393c21b0eae090c127821d147a19b428295a48e2702f48a0466d849e086c1b687130cda23ca389c24f04360db424f8497140d1c367978f3d05e63ac237fc8e111ba0e444644697a4a247e4336c49311c912de25b8a2d124e156450b44b7896e248c2aa891a896f155c2ad8a12866707ec3c7833289431284481839112a912861c7839d121d0e0e4b789f3071e274a1c0c221043e0e041c181e10eea12da1b6c0d10d1a12da18bc8d112ca25744208952849f086c10e821f059e07648f5421b843625442d8821f001a0db418b824f0cca19b420e90d1094119b6127866506da086c4a8821f1d45093e4cc824f062e145c24c8ab11325093e10d8951049e25f4336890913320c5c1b6869711aa499c37f89928d2f512440f888f0f1e087c59a842f1802193434c43178cda24241b6821b12a20c5c4c9926711aa025434b8999093a3a3234bc31713260db42d8800d0cca4344a9c43178cda24243868317049e25f48c295490aae126424d848d131a266446a91b3130119b63868317049e25f433683c7104221bc93d89930cda0c5c127897d0dfe4d24a5786968dff14944c2469791aa485c4c0436d8436003400d836d016a1c3418b824f12fa499c4c987910d2e1f2440d866d07951a5e10d800d00360db405a9267132624240488697062e093c37f436d86da49ec4c9436d849e25f405588d5062e1c3434b866d078e206440788210f7e21bc110932112f606841b68091043a4b444c0921b131a4c344bb8c3f131231044cc851f2c251c4624d87a88e1f3b4479182fd1f591c36127897d03fe07dc4c9927b12110db634b82210e8619944cc870d121206ac1b68efa8e1b086c4a8824f12fa19944cc86970e7a11840488317003600340c29449016a20848f287cd13261bfe9e5898d07a60eca37cc2fd031d1a5e18b821b12a2087c36d86971f1d1b6e10f93288d2f0c5c10d824f12fa08842df821f012219944cc878f29ba3f2c7c18f9f1e2225ec1b4836d121219b417e92d286db02ac93d88d5093e264a18bc21b12a2093c1cc897c8437087c10d8c7b0cda0db448486f312f605ac10d86690716093c4be81f72a0e02441e388210f9a0c5c0c746358c9a541a2afc0b30cd2) (ReplayFast.packedGroup 6 0xd545ab86d3119645b425f86c52642493c8168b3b05b62cba465c8cb119f49ec5b048cba2a22d140ff8587276e43145af8b6516ae38ec2aa8355221a3c22463c0cf004523161c481f1058e470a461d495090e58ca29fc16d03f214fa45ac49f03fa4732459c4972941143628693090dca0baa458c5b90b621892428c851110922a62e387190c3d16de08f85b691371464aa54899876206ea44bc5f72c1100160028c988cbf001432f4879800a4c1a071c00501c501ee002807a8977001425d44b3800a12ca43bc0052be121ce00292c490e3001491f4173800a05ca42ec00524c9216e00292b290b300149634855800a50ca429c005113121360029086908300149604829800a4d3213ec00504f9206e002934e84ff001413f4815800a4a1a400c00522411fc600287f08feb0014971409d800a02723ebc00525ad1f4600288a88f9f00148cd47ab800a22c23c2c005227104ce0028132825b00140964765800a431a011c0050045171e00285c68dff1bfc10e8df904a61e140a787648f0b08746fc8253029e3ada37fc1130c7a088437f8eb504921c8e3918f0c8ecb3aac1248ece8eb302a437983b1121d1bfe110821d0dfe3c0c17e8f788dff088410e83151dfd1b6e110821d2332268a33dc7750d5919b60f1885c823307e408c4645899a205231ac679127d188e36f8a0880d316d403441cb83fe072a23cd48308f10c962e183248b1705e42c5454d807215322e6c7912a5d17066448cf28afb1c6c40045798bae226a0e0c081038100960128d428abf001415e821b235d14d60fc87ce89430d1478344798c86440a1dcc3552a3d0e4e28f895686d71b049ef43698f124ce2192c6e711690c8e2fc9084857f07dc97a424b80423bf4787824b1be50ae6abc8f18856f087c127c665180104a62e9864e8153086c10f824f056e4abc05482b7049e04a410d83bb044208742b9855f0cca0e4c1dc92b50af205bc15c88d1017607f415f8091064a257433d849525a21f4c3dc8125228a203c1a186b9223a0c8c4a94325a50602a215fc1290ae602a433285b1001a57fa15cc0a90f2604a4332912d0ae6006c2df9217015657ba054c2b7049e04a415f832501520ae41b4836b12b2254c23c896b26462064407935502ee4c344b34479a4ce0afa1b5c24f057e11e409443698ae604a215cc2bf025202ac15c8221043a04a42b98f4f0fe90ae615f812901520ae412785b1043a16e43118930864b453c15fc12922a20afa18cc16f25790afe10f8319049e18d415c82b704360eec110821d043e23444b78959017619e40fd878f241a3e0c7b58d3110320da41b587ab064a1f54092878512a50ae615b824f0436087c95742b7849e088410f91a104360adc46e85c112aa0ae44e982bf137a1b6c3c78091093a492215cc221043e468415c42b78252088410f91a10156128415b8954894304a405586db049f04a412780ab049e04a42b9944726a90e4606387ea849f0e441c6824e87271e4c094855f0cca44b44b3424f857e0e4412785cd072625621dcc1290abe46a44b543918442087c8d0824f05730ae44aa86651f1d0db673c82931cd90ae609481850442087c8d086670afa0ae2127c12922a2093a15fd1510251093e094927b049e0e341278221043e468410d88dd13a6273c0fd86790732127c4aa83b92aaa0d544eb424f8252088410f91a1137a0e4c322895882530afc933824f0252006c00685c106da240a127c221043e4684094890f057e1e54127838d13ba244a094c5c102510a9e00f800d0245074e08d88e8825304a4110821f2342006c00687d103a6234437f836c83a7499c15f4129857e455c1c880d50442087c8d0801b001a170405a866d0a6a17043ac84a107220afc153816d0af207d4110821f2342074c110821d024a04a44a9833b068a0f1c41087cd25ea2582094c12912ca0834296935e854f035400d800d052202d415347598a6a12841c880d5057e006c00685c1016a1d6415389670cca1f5a153c1f5043602ec10f80951cde0a9a3acc221043e4684336c6db12a9074e10d80bb07761eac0e988190ffe57943ac878b04ee275c13889728a6b12841c882bf0f2a14d4336876514661c6c2b2863d0e991d96110821d187e086c0fa80bb043e46841dd85c3003e1e3c906881d103234c444f914522aa1d943d5816902d6272c2b2916921d11d9610d86790442087461f821f23420eec092833b06860d1436c87d50eca275c110821f2342206a336c221043a14d461f821b09420e440fa80bb043e46841dd857902da19b433c878f241a20744108819113e074c092833b06860d1436c87d50e2a275c40dca35139119b633695e50f162912336c221043e46844e9821b1032203c99385c112dd14d610d84a1072207d405d82bf0442087c8d083bb043a206c2bc816d0a6a274c4db8a450e2a1e2c1a786df2bca20840e381d306463daa29ac16d0af214c410d81f50176088410f91a10776170c00f86790f1e4834410881903a6451435c856d1052268433683230faa40d429a84c1206120a610d8679241a20648a286b922aa203c3c7857901760eec993911d064a254c24e83b8903712841c882bf103634c42b6821b03ea0e449068819228a45543c78679057e1e54110821f23420eec4148a39139626bc36f82710faa259c385952a90530afc3ca85c30b62)) (q (ReplayFast.packedGroup 6 0x2a41c5818f077a0ebc1d683a50f2e249c48b8903121e15fc18c8271124656f48aa871b0aca10cc3ff87830f3a152440b84ff23d2247a0c7c21b01ee02ec02680970cf202a41c5821f031e245c4ed83b12bd24dc40c8895c831f03dc026809701520e2c0c795e31225063e02680a90716578c47640f7812e235c464409784360af402686912a26006c00a80d301ee065447288f311ba065c468816b1176061410d867901520e2c1108215075a0e8c47082a71e9a1e3c92283cd03a6172c41088190f9a205c8a2818f2556498495086370bd2025c43a803105ba3ab20cbc16b0afe086c33c80a9071609c4ade92a10f2a10cc3fe914510222064445837111561d54385871511c21a6c47783bd042619342b285490f061e743a484ff06d5065602680f7032a065c127821b017619e400a85b9080609cc4b5856d0f3a145c1da9363062d09ce0fa821b0cf202542d392910f7e224caab89d6849f086c4ac85a71379065e10d80bb01520e2c3c786c52bc625720cac0a9075a013407b81850442005410e85b9022a26f44ed82a7032a3aec16d89a3187e101c4f183f71d85065608d89de822b086c05d867901520e2c08a416d9da63aec17f8eaa822f141437f4115abd20d9c9b840f78de6013405280a9071603dc4ae83a52bc6256207bc04d014a07d410d809525221eec3e4801b030a003405a80a90716088410f961f02d21be2052c18501520e2c10d801b043e00341d383a5016a234447080f72489013646f8835009a029408a86f3139d04563ac81150c161bcc4de411581520e2c8fc855b0de62712052c21b014a02ec026824f11be02a41c5811702da07f408a89171226552c99188210f7e205c47180e0822b07f4054838b0436045413980952522432440f9323137a1c74a4b411581520e2c2ab811523f225620b6c21b01520e2c4b589cf124e02541e981f5252228b43dd816d0f9212dc0ca4117809a237c0548117074a273a08bc24f014a01340548117074a243a08bc1fd0436045c139809525221eec3e485bd032e156c4e2419781520e2c0cb811b138909ce4aa83d312cd045e0548115074a255208ac1fd01520e2c10d80950c0e4a42052c04d049e237c05488c911e623741e988ef0aae0e94054838b23f22382026c24f106a237c054838b014a013446488f30c1623841c091f8809b029441a860b056e07f42bb821b017602941b2824f106a02a41c583bb042a199c2f682c1122623044ed95070122037c3e98d150f721eec1399145107a1f248eb92ab031e4f2c0268117022a1e8a2f6c21b01520e2c3c8860d24910ade052824f106a237c054838b140e249c30589ed0cce0adc2f68726856f0874110821b03ea0adc4d98c3f11d50ade10d80bb01520e2c1a383c710421efc30680de814b029412788df01520e2c10d88c911ca23cc46881f902d609c495087ff0ffa21bc40892810eaa0e042c840a5849e237c10d80a5140e25ac493827103ea0254950926d2521029600d824f001a02d441a82b70436087c48b80a512b90ade05483650766006c00680b504360adc47887ff23ae49744988229076a254a478c1fd0f7e449c031925d1261093e05483af106a237c054838b0436093c47288f311c24c8c4108817255610cc473c0a904360ea41d8949111ba234490288ee849f02a410d88ed049e281c1d483b1139e25ac13895bd254210cc3fe949110224c9c516424f843602a41c5821f0f22492404888e70762093c4ae48e7843602a41c588e691db02a41c5821b13b60ea41d889bd12b209c4ade92a108661ff4a4888112472279a475ca231042205c4a7483591be20d44958a0b147a02a41c5821b075e0ea41d889f313a625bc9918271181d20d610d88f711be28f450580a9071620d44f988e7aa964c8c41087bf102e2114471c41924c120d6054821b075a0e944b789d3012a348a3d1c7a3106a10f246fd26911ee49ec49581f5141602a41c5821b0036003446f80b512de025494887b92192451440f92a104e2274c1d289f3054e0f1c73683091cc9237e3ca926911ee02a41d689f3143615b4106859d148a145c29686d306aa54c451346f99cda1be474048d7a4f623ca46ac4911415234e096815e919f017482048cb86aa07ec1c346c5812a4dba0bfc55b02fe2b2225fc7f50369081e0468649051505fe93d88cb14c2080c3628b51097e2d7c5b08207162a15cc0bf9151168a459c05581b5167605a41c79205164a1c540ff8791079a208440c886f101e0dc413791fb16c6124c467963691971b145a884bf16be45445a28b61040e2c5424a88cb16760e3c8fc88cf8aaa2d5a465c6c516a202f45b0849522a22d141038b150f2215cc0bf83a9037602441cc936e8d8b12fc5af915116c2081c2b9817f242e232c59d817507521b12465ca61168a1e4458a838f240a1c540b7961d164a206434680d121d912fe5b088cb07522cec0bb857302fe12fc5308203236912fe38d9151168a1e441038b150ae605fcb0e88210f7e338c04892d1097d232e0bb857302fe1b1610081b6897f49dc5a842078ae605fc059889882ff15cc5ab8b650da6047c0908201119645444a286c506c6054c09f83c1040e2d8471d90a71b9a15545af8177218a1c6c988817f03e212fc011805706851b168a88b4506aa2d5c36988cb20ca1b148628b5f0aaa233a362d151168a) (q (ReplayFast.packedGroup 6 0x15fc2c2874f0c9a1164332845f053a2a8c15342b78b021614a048c38854f16042c28da11afe36bc29984cd187231649678aa8853b07942a981dd03721ddc3b7874f08be11640db93e50afe160414e8da11afe36bc29984cd18ad0a760f2855326aa1ddc3b7874f0cca15fc2c28aa2838f1b8c1a382db038e0f2a14dc29b054e501c66b8d19053a33c2153cbb9054609d214dccc1194e32dc14b8533188d09d668285331a1509ce6878cf9198909c62c1858127ca4ffcaeb86be842f07740f281b5195a044c10b424f802201d210acdc3062a342a0e9c677033307fcacd41978a4e464209ac79325b904963f88878822f5834abb40fb8cb6198c2e340e181120554ad84097892a125c62e404d81f61354257401b8a1a04d4287401582d2486a006c00d00361a0400a804d11621ab2026c015003618f4110821d0ed61e6c99280e0802b18f408b80970c7a013447d80151482126c0cb404d803649740e9804d001a1a04054838b024a238400a88f303fe14aca928603086d005600d863d044200542dc820d26be14b40a9815b080a0662092c1d3009a006c08b800d0d0218f410a812504c210da10ad25d043a018413386030dbe02a4a91824f13da1e6410a424f8c0602a41c581fb2a4a10ac0cb42158d0208349104213841a145c9af41d3844208741af9198809b045c00d863d11b2497410d80bb137608744d1878b009a074c133806102aa056c8a0935f093626ca0e9c0a90716180c0e98ca5199e26ca0e9c0a907161e2caf2882110de07ec28b93492a1214b44d941178036088410e834524ba46640e9811706aa268a0e9c31f0696045a0c7c71b2931045e4dd834713f1007e110821d0535006e31e801b11ee23ec00f8117119a14140c74117803e006c47b88fb0c7a088410e854b04ce053ca8a401f803616c42dc9605043a1814466401b8442087400f801b137646641af81171299013604b83550db5006e02680a90716086c110821d003646641a2835f0a0a1bfc49e894903f60f1c33c881f111e1274aab418f8442087430983ab1bf1006e026863d00360382026c01f04360ed44db8679009a26cc0fe8d60809b0ed410e924b0a0a24dcaf58df8803f007c31e821b04420134114818f012e0d844a6850503a63c947868f210dee0c0478e81531d55074e0c7809706c208840e982ff20f6407a0e9cfaf1f561bdc18a8fa702a63aea0c7c04d0442063a0cbc22103233e9480282ff1e31007e31e831f04360134114801e822b39b474082ff1d3103861b18b2b012d007e31e804d0036045424e8948803716e42d8861f043602ec31e80a907160af4110821d04ce46fc030834502b6053c0aa8eb5003e07ec1e388210f7e038425c801a831f0c847d7830b1e19045610d80bb01520e2c0c88229134626dc0fd818f0cf2045498e957526e20a744a94191843602ec054838b127a25240fd818f0cf2045498e957526e20a74498404d84420874026418f86a60d1c49b4125844203da04bc22100973f1478782ff1f39007e4fc861113e5006e00d88f7093628f200dc49d093223ca006c04b012e003400f801a81ef37cc052d3131c1501367b38efd05fe3dda00fc4911cd6276a006c097009a012c46a800d0096025c8d4801b892203da006c09700360294025801f001a19a4248812313fa046c2e182211d563aec35482ff25be30da052c097014a012a00dc3c5012e012c05482210036087c00683b3016a587c0ea8125122e12548f58926824b087c11083c501520eccb0f81d502d2006c2df83d3089a007c00691eb0cca11a42a98745024604944b58a17012a046c731412581520e2c24a8791117e257207bc49b140d02962488916812f012c472925f091a23ca026c04b093a123c472404b81520e2c10d804d012e029405f80f7009502fe0fe80bb0f1a19e4423883d0f82219c44580e12c2610bc34e404b809a02940c8809703fa086c3c685770cf247cca14818f042a012c8ef91e30a6e14e4109404b843602ec02588b508364ff2025c21b049e07f42ab85370a72012c9688197219221b476b404b87c207f410d80bb0f1a15dc33c80a907160eec092860f1dae02fc2e58867251a009c0259145101e1f5460c8275058904961fa878d0aee086c33c83bb0442087428b84170d3a437c449888b0db213d49d49145024a074c162424f886a07f405d878d0cf2455468a87ff228a21bc3df888b18da03849b9869d004e172c9df4215812e02940fe804d0f1a15dc10d821f0c124a6c2c885370a72065c0488e730427145c1fa821b0cf20eec110821d0f5a1a6c31488930db213d49d4812503a70c9c1a185131359065e10d80bb0f1a4afc968418f814a01340c8942923e6025c10d878d0cf2063c3ff889322aa4dcc34e85cb032a105c3044195a7a2434c21e41918152086c4ed83ad075e0e944ae89170b4e27020c7c1fd043602ec05487bf01be063c4ed83ad075e257404a8916831f07f405d87bf01c221bc0c79612814b025c054821b11ca029447083af075a0e9446488d111ba09c495087ff0f9a046447440a591ca025c10d804d0cf202a41c58697264607fcacd88211032207c40b9145111e4aac95086350866172c47388c9014a155c46e843d04e2436c43e418f883250a207bd54b2646208440f87bf111e21142178634812f086c07b80bb009a025c15e86912a26) (ReplayFast.packedGroup 6 0x30e462c812901de2aa20b3c0df0ede1ddc2a987490cca19bc07584330b0a11640b381ef0afe07742ab8c3b175e066404b816e833307bc2bf81dd196602540b7c0ef1555059e32681ef0afe07742c28afd15e62bfc09480ef149d03ae06f857f0b0203ac0b3819902de070c0e3855b0cca31aa0e3c57f0b02123458141c38aaa15643328b0482df05bc2ac857f0b02161457a855b1889066607581670afe16042c281990ab2156c2478c44833303ac0b380df091e05be2bf85810b0a2bdc2aa8af482cf059c6d793e51b6e13a41394167899e36da075c64d01be154c3bb876f0afe16042c2874d0cca0e2c075816715fa2bcc57d8aff0a6e124c33b81992b560e9457383b70b0a2bcc33b857f15fa124c3c6858315f215d431486dd1601059e332864d0b02059c2ab81f9056e31643c685810b06313c0b7889310de507c2c9416f8b02161461c86770f1a1a6a0b3c57f0cca31742c08c570a6e059c2c2857f1876037c3328c5d0cee1ddc3b785530e9a0e2c3268581248256ac1d2816f076e30420b7c16f0b0a15fc61d86770c9a15d4314878718bd05be2c1857f18a21b7462f41678b0a15fc2478c3a81d7037c6d6816f1962154c0f7857f03ba19bc335816715fa2ebc04a8aab08ca03ac03690d082df341418a82ff19b620e46b341678cca059c2ab82b71b41059e33280df0b0a2bfc57984931b4104a633b84930f1a47cc89d850881bf037c69f855303ca07740e181b502521dbc3bb84590e9104a606f82c10aa607940ee81c3036a4f9c09484d109ce368c2298d8282530a743a1855303ca07740e181b5053a0b040558091038e161409482dd02ce0c840b78db5075e2a4c24a8c1482df024416e8585052e0e2c1d483af17fe2a4c60a871502de0dc494992d082cf154c0f281dd038606d406f8d0525b2322a094c0df0582154c0f281dd038606d40558091053a0e2c0c2857f0b0216145558c3b18ae15841d483af10c2304461088830e2a05bc3b083171a0a346464584530c5604a467f40df81be09c40b380df03d610cc2a981e503ba070c0da80ab0b02161413a8c3915521254683416781be07ac160857f0b02315c299816704e208520f5c2c109a2357414d416781be10cc9f3827481bf0b0419384dd09a2154c0f281dd038606d40558091038e0a7416280df071607ac2bf85830ef616041d483af180630b4614830905fa088c88e8b491026215c0b3836917dd037e26e84d103d615fc2c1877b0b020d9c06f8ab307520c241118a9114c61124545836986be0cfc8a58d7081bf0e2c0fd8369017a037c864881f06120f1a1b4c38b0afe16042c2836886cf0e2c2bf85810b0a0d9c0fd849106d331141d4830905fa303468483c686cf1374268857f0b0615d42c0858515662adc55082230a6e11c42398a63094e1fe2162c2c1064e13742a981e503ba070c0da80ab053a0e2c2bf85810b0a155416283af06122a5454f9472858b155416084dd038e0a742c08585058a0ea41d78c0b1a36305a162c55303ca07740e181b501220a741c580bd092a0b142aa82c109a213a42c1858106120d9c6138369185d0d9e1d7829c864f154c0f281dd038606d40558091053a15fc2c0832705ba315a193c2c10aa607940ee81c3036a02ac048829d0afe161429b8539062e0c841d785830b0a307460a8a93062a0c240fe849528ce3092190c38b06120bf4412882110321efc407911d06424b441d48a8e86430ea4604431787162aac18482fd07520ebc6088c2106de07ec94283c685bb0e2c2c0858518722aa405e8495075e307c162c79126dd0b060e18cc88537070c13984e909a2139c6e18c951b1909ce67684cf09ca338464a8cd2842f15fc2c1852b03a7148c62841c3853a06ac10b82c1038e0a740d582730386154c600940726fe11aa0e1c29d075e071c0e193e503560e2c2c085850c9a199414d8c39183e0adc0e98c588537351c67a8cad0a660a546908d3e84e7154c2ee85e108d6501c60042178aa6085a0e1c5830afe0b04628858118ae161461d93e5053a06ac08981c70716154c3bb876f0aea0ea41d78c1118420edc38a829b0e92199462e81bf0cee1e3c5f0880d17ea09cc6a3853309e213cc3ea87671032210c1e681c308f509ce2bf877b28da2d64111835304e50a6e3a1829a85834f9414e81ab038e154c16084c5099e467c65d8dcd0e86372c1518d1285834f9414e81ab038e32dc8cf8dbb09b6370c3a18dc10546342a153c4e51b05071e16281c705820a741c585530efe1ddc3b7857f03ba07942c281b5012202bc05580b314ee2e9415383af17361d845e086650e924f9c67084e71b064b9421b42c585820a749f283b1054e351a160c1c7053a16042aa82c505820ec41d78b98858b160c2c083b117690b060e385190aaa0a741c583b10b0216145d194af0b0216145d1879103fe1dec1a3835317062c5ca36839316ed071e14e8581038e0ec45d641c78afe0a74160838b0aa607740f2858507620ebc5d08b970f22071c0da80910156491c53941c7853a0ec41c583af172e160c5d5857f05821e441d48b8d0e2a07fc0e38b8103d61dec08982c5067e0b6495c911c858b160c5d58345104a207440c889f101e44745d9852122220bfc13942c187622eba153c57f0b0616045db8bbd094a2eba14ec55303ba07940db93e5037202449aa87770ede)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a6039820924aa03a406288aa91cf0cfc472876b0ef2430231dc8c505224964a678836858b0b1431d830b1de52396400833e91c7082ca2548e19002493a46fc321234d235e0a888d691bb0224a4048db90020d0a46cc789232a4d1a46bc15304c52356868846291a322ec13148cf81120a32172c5c705ca206a466d19d269523260208162918b1e4c88b48c19082206c8dd47258bbe1cb41c9472187121c8439248bf8106122a45dc5f506d122e62ee873d0e620e4a45bcc8d21f9225e2f996309053192c25d47fd8e420e22073c773112d026e07280e7007620a404d87fc8f7f1efc1d748ab97ba1f2c9c880c103e122a676f905720ba413487991d10099215e3238856912f192c40048938076020c03d876502121442441c7930d4d21f6335865d1001218687e92e690af0dec14447698cca1aa233dc7690cf5212616f881a908f0064069484586d61b5c2d486ee908712f411c4203840606d241ec29b06d1203622b918c8e671ccc40648399002095a41ac43d0801209601d83668fff082406283c306f21ffc0f880a700da03a240fc29b047d205e19a82568037446400d46e990921ba42e346218c4230ca2bbcc9f0aee530c7b148138b760a32392c7250b8d124e54e8493155520460849168901b1cfc12b4807886e100a400c6eb0dce171a3ffc2bd04360f0c14183790ffb04b40f847f986c209b23facc7905a11f5631f85c68fa70de41d947cb86f21f060448cdc8f7f0de40f847bb857a086c1e1873d0cba19ac1b885c68f731cc439e82568f5b0f0c09684f28f4721c43a7479d83b607b4078478381e207b4ab7477f840e119a3bbcaef072e30121c8c45f08b20e443bb477b828205340f84777ac66390229dc0810a760a1a3b7c07f01691ade2fe86b68ecf089c11d831706720f2c2e342bf83c207640db400581520314002868323f64b8415f8c648eb309748c7405b8102016c97842c58c763ac202dc081054e068c02d82c48eab0804427474d818a039c8bb887702f213d2393c73506d5038604280e08e47055438cc14303e1083e10780ee8e2b0cb49d246f9a9c22132379c157028a07c2371c87303e11b6e08180228c17182c39146d98f0a1d22364c309061a3c9235fc12d220d1abe2dd82e88c430d2c5f7460d8c42183234dd56120051a5e4578bba8d0b076c0f680ee8cc71dac3bc86aa8c7b04ac0884629825e18a231dc309061a3d72314c3410be2187a310d4e909222e92306ca7114ed182e18a8c368c133e1c7f84607a67a3f0a302c5d52212444c11245bd852230042de91608bdb34e42f4d1130b4517361518631088d021e0458087064d170e3e58fbc8b7f19f46b745bda6a250122d3c87b0be218922cbcf1d1d960bf47d34591831e060a238c471087516161508583853e3aa22c0c3bd0f360c822bfc30f06223b4a2bbcc9f062a0bf482245758aea0c241788ed88aeb3b7c17e90268ab33ec41878ebc8a970c0c1788f9e8a9303bca238111103514e60be8179004514de52e849109362d4a291d56f2acd147e1008067105207c406080e5102a06d2286c4990b99142624d82ac871f0e3caa5450583b249aa27ac3c1025e07c2279c209018a07c2278c4f10932123c531859716a513c65b48a65091a165c5aa43ff89761c22034c3ff00d25012261c5e10c4912fe2ee93f6897b016c02b81f0809b1acc02644b786b212be0cd81f0894f02240f844a5817a19dc95d447b9e4a407c12a8e2088e719a48f644498dda04eca4e8c8f0046206c0be81f081bf037c462443d81be233a21bc0df112d038606f80e0886b037c25f43fb81be22a21fbc0df2c590f4e06f8c9a879b037c52643cb81be18ea1ddc0df19ed0ede06f8806876b037c9e943af81be1a12194c0df06510cae06f832a8757037cb1543a381be50f21c9c0df2c0d05ce06f81728703037ca77437181be1b221b5c0df2c450da606f90b686cf037c8f0435981be510a193c0df21e90c8606f943e862f037c95342dd81be3132162c0df1001042606f81088583037c3fa42bf81be4aa2028c0df00a10ade06f88b8854f037c45b429d81be1c6214dc0df22e509d606f90f684e7037c872427181be1aba07fc0df01fd095e06f878283e3037c0f8421784ae38fa10ac1f70736236c15f421181be1b2426141c781be233c201419981be087439487350cba45cc2e340df81be071c0cc85830b0a102420e8571233e365a0e3c1c70afe160c2978d4c838f037c20581c71aae108c06f41ef80a6097c91440df81be354469b845b0efe1dbc35580df1aa234dc0f7845d07f507be8cf8db11a6e06640f7937b1aad07be0cc940b082e36420f5c49f16a507962da81e483bb147c62a4199a33e35340ee81991aae10a464b41998422066464841e58b5a18820eec42f083210ac6ab81c7842236420e1c03d0245066620c8411192d05be196930a81d7184430a8acc81bf467c06f80eb042e353206fc0eb01be15fc2c08c5a82cf0d649dc41298bbe20ec36b4097812e30ea075c0eb02ce179c09484d11b4d059ea11812981d64f9c0948d8309b2467c6dd412981d64f9c2f3812926fe3382094c0eb27ce467c6a240eb8aa61ddc3b785830b0216143a480eb2c16114400c84bd0252059c6e184cd1b19059e26782a682531dbc3bb85530e9203ac2c284590866193433281ef0afe07742c0816718ae) (ReplayFast.packedGroup 6 0x182e32d8663249d170e002829b004208242e18b110d5a12347dc41ef845a46b207dc0ed29b207bc1a0833b0ed61de42f886630442430407d458ba0b24154204904e8a47182c12043918dd2095a14dc58b04120a6c12d825d06be46ec07692e10d52031419183908537162c104860b044e08ec14d85f50ca648a4261852323f61a0ca23807f2c5e1d34a10429b8b160824305879318960a6a305c2270476014c97084bc8537089c11d91c5245219ec14d458b8b16001492e802122a22afc88783a5161a05ac1c58b1d0d5a4694589458ba4ce182c03982670c0608242e191bb01861fec076835f068a00142c58b8517862e6c36f8005178619940558663126a2b5c34b951c8b17182c03982670c0603b41af82090b860d14002876716fa2e7c5ca86df28f6162a3b3c60b00e6099c30182090b8646ec06187fb01da0d7c1a280050ece1ea4295848d16fe02ac36f83b915a51d9e07682090b8600145c48ba9091a1994055866315b61a5ca58460b8412170c1a28021000a2c3c588860b0d5b499c58c460b963a12343d445c38f2648b22c5c0ab15a11616089860a8b0352b417340218486170c35680210bea13de62485228987312410484c28043170c27b82430d5a1c7c0028021069a04bc1a085a7291a43743bc85dd134a14ba010c0211e1d13de35685c3048613dc2fa86530a47089c11d820925c2130a27bc2430d5a22c4291812f078246b410485c309ee001407691bb0702030c3fd80a7004616042c295668b031fec09782432c5e328c2c087672b7e198c2c58343218655b23b3c45f2acd03ee1e086a30cb603ec400831706850e0e78883831ed51606495957c8a471ab412188b110761d9c2e185c1041256fc48788910b021f3c2f08522921f090c1b147678b861ab4076845f0d42090c35189148d5b170c4d886ad048652542e180ed0d52117c72046ad9bf2170e104824300ce01b435687670b851ab63c98243121e248435648c98ee61ba23b3c1ef2c5e58948fd80c50ece13d2449c35706a62e7a2e1c90f26f6170c65088c911261ffa464c15b0ffd170e2e1936102b6224a2e1c9530b86224e48788930e3e0014464834d12962462464c1450486243c2d383410bba198a2e1c9530b86243c033895311261fec121962f116200145dd86970ed6430425d48938e3e090c458937b235a01b40338209000a44ac90588930586140c2f9815109fa23248f88e07087d25561bb82e892a7056c48782430412019c44987fb12374dec3ff48939162031c63b912b24160b0c8e9876b0ee2224a487c005121e1de433f868104a6056ca428cbd26c22eea487c25302b65864002892b2b591ffe48d890f0ffd10fe5c08b97087e2dd24a8c4bd0479253e75582491d6d252e9bd9469128b3ecc2048fb492832e141148b78927f1e2436994cd032d24ee1b592de925724ac2928529178524e61568bc2926f1dd43a7493587362b5a414c773105111261e0844882130424260493382f2210234bc5170d2d022e27a808b10810d36ac48b9f069a2e2229cc3bf0a7124c6376852e925f145c29084b5162924b611d829a92572ecc2958bae87130cb49eb8388872f2ffc1cb8aea800b199400245398a721bca494c0a9037206ec01e88728dff1bfc4a04549a9b21522493c2172685249620e84231b650eae1d596310b8d248e20e90fa92431a0c88d46459f663edc7df8f9d1f761914787491f9d323c9414a8f90923b39dc736491b9fd23f642058ffc92333c647b782451f71245e7898fe505fe3e8248accd12acd244e1df81f092233a1c78982951f09243e20e84111fad001600286a8921b01041ac4907959a2b041a78ac4919352341a0885d00ba020c63b84068b0b11749b245459cea161474d444d889a151423648c59192216a261c4f32389001600288c509860ae4abf8415084218248ea88fa8987231447b95bf09861e4c19044c3918a001415c84c30f2643bca2f8609081223ea462c0052c5e0a4448388c519451d3601d874c9217349c3fd4909825a008c07f81608b0741d42c18f60920f0a446008005118a58bc840923092073f1c2128e0e91ff32ac6ac82a319e523f66218e9c91f755447f1440f8c12558caa8840f1c1123de68f8d59052e33ca478c5f10ddd1d9e044828d051605e43418876800b0014354807324b2117cab840e99d7e0c547ea4005800a4964039845f0c361e744784005800a09748d6861b0c3a496403980e905223e3c9c9820718ee1d9c68b88f691df37cc2108f128ecf3f2c70784151f921fec003842121a23f1a002d25900e603a4054826d04c6187430d88ef08be1a8c350800529b623e43b3865b11cd23e69d2956691df01cc136861b04c6496407488ee91e758ccab348ef91de23cc2298c772c6623de47b8df31e2a105478c48f7854223d670f9003082a3fc2479c227047623c6104852291df3f2c70788ef08423f1a477c45318ee58cc20a8fc891db404c1508f1c91d7347c1498cf286db3c641498f8885334ca41b6829f05323c12474cf2108523c72416d011083e3f7231dc291272218ea172c82d1e223a141518fd281d31da4332861b0c3a4974039925901d20a443c992e123761aac33e94df014e0eccb0f822105c91ffe7ee84091fd518ee68f932b195503a631d80e918261ffc63240e9852203a431d4037806e3aaa455c4291fc1)) (q (ReplayFast.packedGroup 6 0x16e7a385dd11ce058c02d85a6831b06340b283710cb753ec5958fbc86e31ea435086a30bba04c489e889703b6001400686610cb60dc23d4c62704a2239c0b2869123b61ea44d08c0116322c744978f8b20263c744cf8e909343239c3d48f4702c6016c331887a8f53063412881650f52215a4cfc633088d215e42b8b19163a2c3c4c1cb0b162a0d3c2908fbc90af2cac4df47a98262225c31285e10b85094612886268eff087c473816324a643740208081025909460b188e702ca001415382510bba469c9c886a3233a17c42f9832121d622bc42b94fb10f2194a128c16311ce0014153818d0c0605941288f470efe53ec99b8b1d161e2c543d48abe8eff3d1c002818d02ca43f44c18b19163a29542958e5084a3058c4738005054e094409888970c4a178433185130f7a43ac3bf4251831a0942153c21f008202049c9812d054d09460b282510ca72c6458e8b1514aa1484728437186e2194a0c6c20b0319267658e834b1615239e0ec91ce82cb059449342519656181a0b2c1630c4e092c2fa8c4902ca0764100805b0416469c12888b12c5e267447389831255016e002940100b6476c914499d849646742f087bd1c89260e1728969076525f6825897d13063f521a4c35706922e224cdc36b0dad09461288fbc93330c842e349938d1a264a4cbcdff08363d524c9c0d105ad263e00881830979263670f8df30546375a4c5d05d05fe3cf2128ce1904a23c724c4c4992151261e17a8f0c930b32747a483071ec5260e1858f1093033d04824831120c525fe23982ec92fb412c7d8497b90aa120a41fcb6b093e299a2c1d33b16d515162c18545054a20fa3d0c1df0f4125e6396832092ef1a547684975835206840f840e78ef2039a4b9c2ed29c20e8a4abc9571d5511ce08384728eef2ba43bb958c92a71c7419048c99192254a4b8cec1099a3b224adc2d328c5244e761895b1fe5042e085810712260ba24b7c3151e3925b64ae8f0f1d7a0c547e2496b9dd6405a4b3c30f12cd25a6600837305c9259e17e8f9e915719bc15a82bb074e4eb2416c8ab105925967878ebd05fa3e724b1d4e106d525865ad849916b1257e5ac8b5b093e297a171c2e306852466148891892bb1b24755830b1da5256e18a8f1492b33c5c18a8ec492af0c4c79245858b0a3c82455c95711563f624abc41d12ab108c80040e981d23c42224c449044230fa496c56905d91a7e4968a728b0b3b3c18a901e82db16140b643ab8d3e0eaa464c617119230d24a9c8c9169520e61e088389297340499749459d4e061c77b48cd8072233249ac6eb245d243e214890e925b2ebc24f8bb09233081c60049158bca0fca487c4111fdd23b67d98ebd09aa3eea2c7cf9b0b1e3f74272900e8b1f137c26d8fde89c7163c1f584e32035239631d87b9053123067b9901704923c7a459c8c11fc103ae0758b070c2e2b2a250c4a12a9a3f0437b8fc483d7528c64994a3116607aa14fce951e420a7c7e848cd806639b2464c6150c222d32460cf6d04923c4a169d37700a64dd406282d290f33c74748829f1f9921767678f2105fa3eaa3d0c1d7036501a62da806880b71e8402d41998cd60662362c39d0d8914fe2ab853e8eaf04bca7a40178a3a005a259c0a9096505ce10081728df31a8437c40bf893e02fa247d36b10f1073624781cc84ff1d5c13f47ab8eae1eaa122c2451a551b2e365895489e70f0c27941978f12065a42cc49723e51f2e15587ca8eaf1d5c00646618cc21964002800d0b8d1eb6113892c888f0a8c223456b8ad657e238fc6ed29391ab60ff93ce8b8755ecab445b78442216214aceab1d720a54732458d8452390a2c5c8ed1f99158e7898fe305463a1a226ceab1da20a8c73243519d823c4c17e8fa082cf059c5f6835118490b167f28f13062a3b0214dc2c526cd093e2268466804300241274005800a495c0028669053600149bd80ad000a00849b2879921de2694a0880c12a7e158c3204133867e53440994021800a02b401044c391ca087419d4021800a008492b40fb919a1892010c5b70b165364010866301f60f041a185f5288e130a147c2b50ad20a3a2c5c0210b6e088407d80050b1a002c00c810b05be1eb405686a9000a58bc91a4569856a0dcc15d40fb800a19a435485c3000a19a407d41efa9a2217207dc005015a008435481ef01f5008635680208a832d745968b42895b0e9c1474473821607c2010c021015a0012010c02105350e869ea92b1221100861d0871f16560082122c23b048a33ca0e9c1d318bd0086010937b000a16dc15a80210ad20e8423984670cc653642569469280a1504ab68515118253ec2c548c1928a2462448c0a910351f5e7e0841f1f651ea636e83b88ecf0b9c55c82e88e9b391c7708f4905fa40ca374ce21084a3f92356c073053519ee3b285108ca723248ad43a1874200842e1c26105350e861d0910f06c50e8614d8005015a00842b4800506c60e842e1460b81120a3a2e1c005235a22c4b17858d00320a3ca9941dd8a4a14ac0ee45b78cd2001214dd5050009008692b8005800a0a6c104802100e63bc409794e7237603b406080411182040c30588e6800b0a6c2db871f000a51f2010c021000a0a6c38f8b0f19f616de14d85c300e6539c3b4861d0c3608248dd80ed25c21e7406080c3018a14142db80412166098c3eb810306d2) (ReplayFast.packedGroup 6 0x6e20e5cad115ae2b640e58a48940318fca6e928a86db0db47e549ff93e23dda165c2cb210127f631f908085f70bec786498f98e20ab461a48c58ed6263a28cc519118927e6493918f049522760fe889c86270c4c4fc8ed3060a3f524fcc307061a3afa189cfb11f8a0c4c75e459f890612143b6859e8d9b1b3408789f889c710bc70b43eb89c60fac80a84e9201d27ee2148eb493eb097412d835f090e26ec4fa49b3890e52544d949f9918e21543f549f58906121402b94f693e7377c767841b1d8527c675b83151df927b68048ecd09ae406a4f4d09d1cbd279eb1984871379279679089dd85fe3eaa4d4c9a9290e27724dbc9b706c5278e86a85b525a9277e0d2819d00a10dde198837704ad27764d489db82b620b24aac9551d8e3fec26a8fd892ab3f643ad8f18905b20b44aa496f92de3b2a4aacffd12aa3f6241ac80b1069196e32d8e8693b31e548f24065805601924ebc7ab274926a64d4957093ab17ccaa7437186e208f24d4c5dd2b9d26964d289a9083e108473047aba3b21eaa200d5f7019a034420049d382a6557a3d5c7ab2c6616a4a5349d19c920bfc71249cf9e4a3ddc1238e208b3f07642cf44bb897622ba4e6c7290e6a0e4a4e5cdf9065a05b22c0d3b307ee0b342c049c98abe0b3a2c9c1f90b25211e8568359108e048a4e3cddf05fa382a305c1b922c6182a4e2d5bb09a2572a4e1c32d27650be617c89671e1927064b186d6937b4b9c87893a49377099c1af93a493730e3456149b7900207724d9c4850906033cac349b189fa46023d5d1d92c661eacae682ce8aa307840ec81b285c7154417149af898a3f6a4d6cf192002095470b49ab8abe43821bfd15b0efa0e42171c7ab059e079c171855e865f0cbc198837f0cda07c24d4ce49085a424a4d3c49b09322992347c68f04ad231e06588c6934b428c84584271cb900763b6801c838b1dac0e241dda64a0d8a0e9c1d303ba14a428d8c688cef19e433b8b20879319e41e449a382be069e0d3819f03e11a3e3d6868e86ff07c41bf897e83071d940c180230a2a01640f8499d840226724d0d0f106c50e4609885110ed60e424cfc6130d310e463b98779072126760dd91632835151e0868546931f1dcc3bc877d0721249669989251a91042e08582ea83a707740e94893912633f24c5c81522e1261657e80951555260e0d7918c8a83225c8b843478a820d541a38bf68a832fb41a58c2482cf059c2a045a78b4e55c24c0d32d1c9a171a4bcc52f1f7924be4bc91f0920f1e143a548c597f20d1c615443d887a07c40e380cb00451886310834706aa2ff23d1ce851f96035c70746618f261e8a2d3c8e30b4e21ec37385f10cc2198a2d3c2631656169a45fc12d22e1129e04284a69137002ca3743498692267244bc0af014204b242bc141107f0e0497843a382060e8a3d4cab9038e100c00881828f47001400687a28bd317a4355477f90e2445237ecb19055a2c3a32dce95084e375a329c07d117d169e7d985a71c1917a687786408b4f10847dc4385954e0e14559851d1575151679582f51ea5142e285830b05ea37d2285ce3505e2380a25ad0251e720bfc82944a38d06123a1d5c5d5073b17a411243978c6215ba1c2c5270a322ad21b8c013131d0d361a6959e852718545e2418d9c1a3ecc2128fbc82cb1eb44a8405b8a16204200bcab107b2059402d8b19161e2c7400b90dd025e04c44c1401782ca016c58e83d9161e2c6452a8017031a2afa00bc16500b62c741ec8b0f2776239c3f48755162a005c589418d962605fe293952c80b70a4c0c6817f00b6239c0b287470e86494c22f8396852705940c690dd026253ec3bf8fcd1f160a4c78e418d87b24eec47381650fd206340bf83710e860e2c1ec805b02ca0e142508b6b159a2d345ae8a670ca62db21cbc4a10b1e2d721b8c3d92776239c0b287e9031a0f640bf805b02ca0dc40978385096a178c98f865d09850dc61ec805b02ca0dc425a83858cca05fa1b8c00d07b205fc9dd816502c61fa439a87290bc61d0481c83850cba0a9ca7d8fbd201e3f3459889070ab60e741cb42a782620e441d5877909463d6a128c98b204d07ce022835882ff4eec473816502c61fa412881f31e8e1d542a28371071606ac153817f16322c6c5878b151626295424f889a854f07cc473816306e206ac929417f854e4cdc2a08b310a322d8c5308b4502fe49421b8c0a90a8a07cc47393bb0fd21d547a3825100b60594a7d8b2b06e2417c8308b1916362c3c34a82ac8a8b364c0f944ed930a26021b8cf8f06e215120f9c3d903e61dfc2d341f387b213b41c5825102ca07cc58c8b1b157e2c3c52a92510ab62c4a0f9c3d904a200340b184ed0716016c473816502261fa41538b2b09ea07cc32d8b6b169a2b345b68a67107e1e4499186c5012a20840e495468cb7196c1b894530dfa4cda32dc8bd0dfa5572329c55b24a10a9e30382a7137d13b60b287e926a613b47c78b19163a2afc5879165161a2c4c2938ef48b4f059486e812f0262215a276d3530152094402d816502c6044c1b882e516322c7455f95972a1e12843678b130a4e156c2769011084e386225ac4a116d6299c5ae8b4d159a2db42ad839d24a10dc64738163054e020410488c484a3016c354418d9e8e1d5432d405b8c4e1ea412888e702ca00148ed818d096a016c32994fb10c9))) (q (q (ReplayFast.packedGroup 6 0x45842a389a105ad112604f814f003e082422480e50e3220b41f985ad0b62179c0be897f02d9112604f8391041203bc039834500da019c00f8005105a0fcc08685a9052648bc22480f3125656b445d444984120d8c22494c120210e4604f859500da509405683f30b5608248a9820f00e6179c2d885ad029e007c1b1839103c205f44bf85768723027c1048595015a454c03683f3284a16ac2f3814f09ea0304147816c841f083c06089428213517c2d4857128be3abc2d985b502120e422cac01f1059027e00f820901da557c02183f1013e16a42d885e711a607cc69680c709f624ca2c1c01f0412536c0af453b8baa486469c45398476089c133452380e6189a278c9fb225d10fe21f8b12880f108c1a8438985ca1f0414c434f8ff6391206dcb1d0a522c4a06ac4370809022e61f934b080d00a60148470803f007c10480ad22a61a1406a801f015a0824a6c944701da0e241a780050c4e022c296883501b6001427840db84120fcc12985a92389022e002834f0c4e007c05680ed29b20e24297808b04a5035600f80ad04125364a23880b01aa0d3c00280db09e3189c85740db81aa007c056820901de03b40a8834f000a15c427d84fd0a5a036c4fd8e0681ab148c002834f003e02b410480ef01da03541f985a92a0213ec93384f08a47007c05680ed02a20e24291801f015a19bc45584668a474df414d44f78c4e029c0b38fc0871f23244c785828713056ca82801e869f496c00f434d8c221c1200fd25f003d08e69be896c814f5644ae2401f800a029c0398627028a056c297808b003e278411c423f975e12645d8408b80e601b4104821d0116031440d81cf26ea546419f408b80e64ddc10e806710a6022c11f87bd0b6a17f40848514811701cc9bb821d041243f407884730116230a00fc0a702b6278400280a700e6189c0ad8253144a007c6a08d2b11b21264a52401f800a029c039862702b6094c297815100da007c06280c701ca036c08690af09f613f42d48e071d5e031c40d8ab90dad0436a1290d1180216ac840401f800a029c039862702b6094c0868389003e251c37f893d129a0d3c2d7410d814e1bcc0a2800500e6189c0ad8253041203bc1c08a2502a201b403385170a722104086896d26fa0d34ae188ed119203ac8d888d8869b189c4b0834c821308244298108869b059c16f898f1f810b7e5ac8b43071e2ce211cc005052628941a68fc081e3165487e40c391a209b2053c0a713c2148c00286272ae208240538523226e536c07680f10a0a010406080c30db60cfc002939704720d341498fc0847311744ec8782814f148c002862725c2082489b85230f3a029c1ae88430472051c1a280ed0a2e00146fc8b1d16262afc58d8b0b0f0e1b4c36f8703114a21bc0cb8b190a5a4bfc41a845d1c81029e29180050c4e55c407680a70412148c11c80f1018e030c06092e1226e1e740a38517000a117c22e82df0a5a434441a82930b5238747f784f71e0251fa16fc34505be37e44a893d706c60cb44fd87c70ea10b7e6f786fc8473148c00286272ae2148c11c80ed08ba4bfc3c142398a46001431392e1041244dc3ce80f10a4603b4ab88363014e030c060845f08ba0b7c1d988490e3a08e216fc0a91f1e206c29d82df270921261b180c7000a0ecc4f4918d03ba08844244783841203c40639137000a035422f83f10b5216aca8084f70f0642046fc84f1057122ee58e8b13157e24fc58c41f9884e55fa06dcb59169e2d745638b5b03f2036a291c0ed0412148c51480f10f3a44dc9708505008234b413188bb21fa47ac2974a29841203c406380ed0a46583c06191371452559a291c26d041244dc076835f04ce26ec720820907e216a489b852294531fec4dd4a27843a017c0114845908a095a512d48d0a5d27ee2d495da8a6b2ebcaa58b9686fb156c29a408981120df4409897e93d31ce44b192b6932f3b3c2138dde932739149c0955e9207240c7e6470da70210044dd433f86760cfc2fe91c48aeb15d43864293a8b252fc14942d7a5ce0b5c4c9950a86934cdc1a48fbc9267265c4994269a5ce09a24cbc9fb144e1064512493393d224cc4cb8f5e926724cc17f8e2f083640ea513ce011cc128967ab909f05fe40f24fdc417085e24cc71382ff1ca5265e17f90428d5f15a4357828e8e0f1844383498f8c2e18544c74583855a160a499c997085e105c6fd4561831215822a4c0ad0a910b4e039937522ee0b4c27985b3119d15de2bb89fb1df505f60be89329447523c5784a1f83ce04444634a1d8c760eba4a0c9411631286eada8f2080374c2400d48eb91d634ba50cc2f71d75285e11692fc942b377c9ee8e2093cb1bdc4f249679d7e259c78840a1801a008c05080b4942740547d382ff1e39284606b8114941f2e5ca398bae941b0bc47d04949a0a60bfc81248ff9cbe38bc17f8dfe8cd319a44d446439e323f2c1878ec681b307ec90480d8814321cc088408f8142023a31dc63b11fd0b2e32182ca8db7088436d47d5843e1f521c4c00d000a252211cc389047121163b5884481bf0efc06f43d380320f4a414c7791051022e104808a8e4b1ce439244b7808212da08bc1171c8124fe293893e91b3566459844938a56236204bcc3d012e124a505c31300de3ca2504c76d26b9281e5d38a059e6629dc24b8ba4812f127c04b4a0390e6) (ReplayFast.packedGroup 6 0x24ba43ac5e7133521b64728c0087a70f0c1e94581a76a1602366c2210d990be61c582f8907f07b441f485b8152241a02dc1e700b5215e00f8a5490a7129c145484981520804501479b8cca1e6c3544845884255fa420c301062a3c3241aca1301ee109448b422984520b6c7b3479ba5960e9467788352616001447183bd2b8215fc09f8153029e4544332879b04161aac88b866321de3294a8b8c011082144436cc60d0db23ff2420d387102e03dc0c88421122d20d6965925d0f360ef449792cb0f360e94677820b0cca0014355911721de54a40b6481ba1de034a40bc045219d204e8028f1910230c2c7dc480baba609b22fdc5110a1e17ec20147db8ae63cda3e3c6950add12b615d84ad05691f062d483f30d12120c2f9882d0b6a16a40ad81510dae25b23c0cf4308263cea3b8c01f14d1173634a85cc8b830bc47d7459d86be0ba226cc2650f5a46fa0c5c1bb0315133626689af1fb9133626684d9200d06b60d687508a7314444d0876b237107b69d381ed19e6357c17f8d28847717040a7824483db07b429c823b1a5514e60f683c1077a2caa11dc3c1207208ec113877d077a07720f6c77d03da054c6a48539270e57648ad82128a7307b40a7853883db08ec113826527820544035801f001a1e040f6877103b61df43e3859d0f8258fc24480e30fb51f066a4877d0f811f6e8ad82c28f8f4f040a884571a921e040f687710efa52e43f587c1a8d222bc0e947bd9e3e3a4c15190188f3f178c28f89cc8f3b54342ef86c10f9d1e0ea1088cf03651cde39b84e709c2403a39bcecb09b23b32393c1750752506238cc07927191c1600f800d0582216a200c401265d121624182cb09091c0e05780a0862f38dc17f8e2282170c5c08546ff9e861a5479e46fd80620a8c9ca8d388dbf105470c46d9994a074a351c6a311bd1b46208842b1c251a1e2f383f08d0b189c8ce85a68cb3007cae346578be62fcc9c1464780a618d601d80748c33014c03a4613829a007c42b45a59a72111c3ed85a50c3117de01d948900420f3c1b3457f8356052c09f883e81d303a42bf89568b7306f412b45b18dae06f4360867a80e701cc4414595823e515a23ac76b08e9160e39b872b06d626622bbc78b0e0115c62d985ab25b21b622a3d4210a8d1526113823b0e5a4b64347454791ba06d2056c0ad03e10a1e0189399050d0cbe9c592b127a1062e14c818b01c9042e197810a8a5316b42d48ca88a4709b400b410983760424072451f8f26177c39486590d421c9c4cc451b90e2095a28cd2fd2c4d03960728ad4855b08340e5c52d09710396072925f15ad03962c380e50a4a072c56c8519055a33bc5684519959e146455f801f1492188c56d451983962b6492e8ad1055b0ab41aa8ada83972b6c00f86910b0e14645688355039514666b48adb003e29240fe8ed710da223c4828901157e267c3098f972c2e1406339867509ef1744368887481cb039456b44f38e5a2112072c0e50936001452444e589ca1e3476e44e596d21e1c5b544b385ce0ba400c88128893550c31a43e38c6a479c99143919f661d6c78743599f663c3c7df8fc509ca1d6a1a7c76d126d09a69c0826886931e4cadf874a81bb432c06e4075803e01d219fc14f0b850cee0d5804101020aa416bc01f01690b4e12b833107ed084e10981d2850f00c4112421f843e04b4146828b0abe0eea138c5c712a6508211cc5730375086e005801300e9083e7d58e0b04aa3c32104c4bd0d6d080e97e868d102d06562b9875082fb0a2c143864728c90436073834282130424734894482133b8474d818920e503be3b1949a81cb126456c40db87c61e7a063c45f08ba1d42062c5f72265030649c8b9e815b140440840ab932e3b0204fc533032902762e885cb203d019e2e58194803f007c0558685003e02ac033409b833a09c2033c00500ce4964313406d8c420d1c293851880cf007c055809f00da019c00f82090136054409e811f013a24a428f819d0b7216c440581c707e647ba04dc09f00ce082400f806d0966511c101874512da027c00f8143015a039404d8975015102b600f809f029e511c2b98202813f007c05580ec813b06bc44881a680e71db43ba874a803f001400f85230139007e04e806d0412007c03987710cae35241df83c3124a0fcca1285ab013e24ac14488f6813f01cc0568684813b1e74039c073000a148c0398583272e007c0398583041203b4856890d018e0d3a039c209013e019c06080c500da007c08482bd0436242400c809d00e60d640b0812f018a256c07786870506508204ec2bd043602748a940c18182042404f807300da007c104820f027a0d6469680e502fa20b49ba9425021a094c06d8348841f027c08482390b2905f619d8935249d030604f806d003e030441683f3284a02b42d5820e8183042404f80c1013e042400f820900da0d640b0812f026204ac41683f30b5a16c408591690a910306039806d00ce007c104800503ce030406381610db620b4091833f07e604149ba8b2b09ee094c2d48fbd09f614a428d8d4b16c9042604f8449057a086c0a184f302fa03141c8814f003e0424733882d05a60cb41f985e702d9042604f8449057a086c0a184f302fa03141c8814f003e08248e4810923de0fcc2d6897f0bce15da084c2bd0436050c279817d018a01cc00f8109090e)) (q (ReplayFast.packedGroup 6 0xb4e01982d281ab00cc06a410b8066042a101c03304051ea601989c0813700cc04d4089806602220f9c03303e51dee01989a2818700cc061437780660dda3bbc03312a10dc601983708d1f00cc34741a78066069a0c1c03303051d560198846874700cc1d1473380661ea2392c03312751bce019888e887b00cc21e405b8066016a371c03310e905960198164854f00cc15346bb806625fa239c03308e519ee01989728cd300cc4ba464f8066258a326c0330f71186601987328bb700cc392457580661dea2a7c0330de514ee01988b88a6b00cc4034531806620f225ec033103d12ae0198842890b00cc3aa4437806612f20e3c033038d10d6019843681c300cc0704417806610d21fdc03307f50fde01983f6879b00cc1e643cb80660f2a1dbc033076d0ed601983b4875f00cc1d7432b80660caa1c9c03307250e06019838086d700cc1b5436980660da21b3c03306cd1046019884e864f00cc193432180660c82160c033058101460198050853b00cc14e4273806609ca07fc03301fd095e019825683e300cc0f840ad806602b21fcc0330f261c6c1904325864a171a1f0d27b01c90f0e0f3952687832c3c8fa8b18877f405478e8a13062a01bc765438d934e298c24e8b6886b33e3c5878b0d16160e349814347801212aa0ccc03303310b5634f853481df3584308849901dd0aae01982010dc50a6e14d938f0ae909ae019861b0cca00140068793053a14c2126c0330bc2434449d80090d06395a124c03306421eb413540eba49e0d1a045c7ab2611013e019804f011603ac7908359048637e41298155029e007c18a901f10ba0c3c36195a31be2092441282b4849300cc1ac808b1e42013c07582491166090c6fc825302b656b4270830f2b46053c42e8315203e40747c6801f043617dca0187b1123909261218df904a600fc32c815b049a56b2075c08b048637e4129815b2b5a03ac7f0803f0cb23fbc20895a481d7090c6fc801f01d6092446082ab055f00cc15785f685570fe46fc825302b656b41ac84e101163c8401a83ef105e1edc0278f8d029e247450d8eeb0a9d09263a380eb86b2022c790830f2b45022e6fc825302b656b421495a4809f013c1218df904a6056cad6814f0b0a27fc124808a809f090c6fc825306b2056cad6804f2b460c3c790808b8846105c7898f15007e1962027c2431bf2094c0ad95ad003e013c045827b0436500c075803f0cb2093648795a481d737e4129815b2b5a053c459842310b9022e3a28033009e0aa448e8359118206246fc825301c232bc155814302aa053c39c83a71132545c35382d310ba090c075404f8066094c6fc80e1009e4b64145404fa5b200cc1218df9003e094c070828d06e64bf40aa814305aa013c126800d074a0d8c4db808b077b179c08b42d5806611e416a87be86b337e4129814f129e3b3a087c10f1d9d0cbe019801f02ae0d9a177c99d1a590ac6997820709090a9637b8ed2850f426453c426f8066214a122c06b02b908ee60090031d1a3c647c481ed8062175419741e393b655c20edc01f154506ce2ea85cf2039061e45b8a2680f30f8403c941680670d640198d55030e34ac0a98d4908523502019d3970065061e1df83c1036634a49c781b31a524f0c0c38cc6836700cc0d9938905ea357a0d9ccc724c6061c9be8032830f0c346af41278cd20ad2019c1b300660efc0ed81e3078634bc68f812725164e4c1448d59195618ac152867b047614ec6794127824e07b40c386690575061e69781271a564f0c1778d28824f061c33481270d75061e1488245030e1aea122c3c3077e4eb469e8d330d7633cc12285db050d06ce1de826f0066076c0f186bb11d602440d982b10c9d0ef630c826f006634cc1df83bd03da08ec47582b11a5e33cc6558d590cca176c2a687b300ee1f843da9297030a1ddc24e8d408c33216c0f6823b0c9a00cc13788fd1a6633cc30c8caa90b71934137803303b6078c15986bb1f1e024433dc1b30c9f03940c3c187198d18ee0358071004500ce0198359998e0d649e38d5f062a33ca1accd2905fa33ca019c0331ab207b4679823b0c7619949e18d290e8e0bc44d4874306b100ce6998cf30bb608ec0f68cab006618ec11287dd11020efc1e186191a3e4eb4a278d3c8c33176c01982250fba22049e844fd8c6614ea07ec4fd01f908460f08177042117b627e93a28b9b231433d4003800604722e4c5211e111576afe9004805339447fe8e191fd63a4480980291fed12feab884bf2acd061e0c38d2e8a67199431345318cc218742c1885a89831b0c11085df07f512364d98aa2821f3b2c08784231d81043e755810f048609541248ddf1d6e104e01f8618821f17947688eab021e3b142298ec71cca113434a85ec821f173476684131d86179476885e71da63aac2d685c90c623b1c34a864f10fe221486d8863021e3b242678533281e12342ae410f9da6130408782ff1d7513067669169098213f42988ecb07d656122e6c5e51da23aac227845d1d8a3b1c2e68e648827104c76348ab87e616a49cf474f8b8e1e141e5874e8efb004c0058074896f07b425b461383da184a2bfc1ed0afd08263be82088cc31994330405b83ae016a13ac1ed04e922963cc90ee8b2b04ac2ca44af808202d40d181ed095d22760ff801f11391ea62da87a89123090c4fc488f8e72) (q (ReplayFast.packedGroup 6 0x6ac3ba876d0ef2031c94c915103ce0b2c0e089b506822caa063c0cd2532012400f800d22a249ec06387790eda1dd409b83a9035606940ce81a903ce0b2c0e0811f0242054c46389c910ca1be402783630e3e53ea0e0c2b702c906a602481a5013504de063810b8ae60072063c01f253201240668201027e042c32e866b22a20d8c09b873b018e4cc414c40c7809203340a78153018e14ccaaf41378242047c100800d107220042b987170e3a1e143ab82370bfe08d4424881510e6194c1e6410b819a45441b1864d01f7007c006887c819b4a6402481ad019a06541d481a501f6300404d811f024204fc2af8a1c81f701240ca81af231a06941c580cd2532007c006915124f603ec5898baf172e4c8c40c9145101e1d3404d811f024204fc2af88c7017a2e848eb8227068639ea07dc049019a4a6400f927b01f629dc53d81530da6149c80a40fb809203340a78195253206740d283a9068a06b48a8927b06c613d408f812102a6157c38f8bbb202a392c36980c0819b065402481ad253245440c283a9019a224c7878fc51f863a0c01885d903da3e048b08fb70e32438a06dc575002d033602481af231a06740d283a9035a4a6400f800d22a230043038b2b025e13d409b80cd02e5012602480db0f26189a06dc0fb0ae64a643bd80e90e92042c94c80e901b6007c00685f70a81042e84d8c01040213a207dc04901d21cf43988321232e012407487310d45036e8a8801f001a03a41d4804901b6080494c877b24f60d8cb17812f01f6178408586d9180217dc33481cf081d042e00f929901d20ea43bd80490402454400680db06c658bc313883b025e1e4c08581dd2c5246341378d9a82170cb435d82ed2c520064009881a81f704bc41d962f001a467407d862510021d5c86185f30016006410d956d11a5036e39e87310bba42c4b1782d3233a26da024c04902d9022e06d89be809325b48a8801f01d21dec024876d0f261cf494c83a90116042c0d4955d24f60d144e1804f0bee0e341998517071d06a61688ce912d9042e074808b03524a641d480490f26007c93d9385284216ec0b686bb058e034402781eb07d1036e9278b2a811703a4024877b25321dac3b6873f10da08040da81e1011205b2024c0490f7e03a41d49299040204bc27484a719ba1e6a024c1c102161efc3bd80e9075249ec48f8a1b052a012418689b502b62194a7d808b0e3d0126074877b052a247c18f83a91ba605b40df831513e2430c7368f051be608642f58f1b00ee012406d822a83831efc0df804e821749ec00f877b01d206c43df9151075206a408581bf82da0cb44b6410b81220e2c02782af26021d24353870b0e360704168816d12da257416c810b016e06fc52d8b3716962d1c18c8b1e837f06fc5b38b69167e481459441bfa7d6206440781bf167a296424f9370837f06fc88e8b26855f013c0b6895d2186133c22f82af14be2d645a18f750a111efe8a8836312d91ee6173816c8f3715cc3a4477b8f364a6493d877b175d1e6e07483a90f36430c0b6479b8ae6133a3bdd15125322e5c94c80e907164c8c40c880f02da1d361d48b8d07160b64861911d218a2eb236cc4a705191b163328aa28d2f27144b895ba8ccf509c86895fb08d106b60d581ac8bf7007c53b4491827e052c25b443d8bbe0dac2e341a390c2275a02ec05d002601040cd81a3087901fe03e807f0a9d0ee6323804e85df50743618d2d07520bba199d1f703a1080e0fd95e0839b007c0068121027a0aaa0cfc01f001a01c403582aa80b304c400f800d040207443bd811f0242067c02c88c7087a17ec2da917881e7007c05e80970406252a05ecbe5017a2f84079879b17a2007c540852b0d2d03ce5f28be10a56007c54081fd0db102f63a68be501e614b45ef86dd039a2f44199801f1502145c5ec80bd0f1649ec56f84910d8a2dd433383b90c061aa20e6c0f30a5a2f7c3a68bd917ca07343cd8be281e71d340798be486672f445ec801f15022f8c1998611039a0d144198bdf00c249f2079c01f01e632945e8835506651d365f2874d0a2e14ac5588be08e9b2f9400f8a8124be2f840fe92830db32f8c36c874d16461e261ab80ee8e9b2f945f0836126a60e2c308801f15021e249a38867101e07f424d8f972c2e03bc3af83a51b262f2456f82f502d51b6600f8a8117a21a5e1aa85088b071e4c63744f1886e12f2126c4f102131e4c39240ed8bc2497c9c4824d0b7a03b4b1786250c4e4754458867f0be21e4c2c182570e5a0b9434b810881db16f412693890bc2497c076874505ca4c7c495874c8b7b1d0c054879e81db03b4234413986e60b4a076c24d27124dec2f0925f08a203b43dc872d0bb61ce419090ef0cc6339c09c85bd0db11ee695a82e50cc2042430f85f30d2d093633787b90f260ad415d83a704991ee62ed82ba89a3098c00b44cf93da134476484cf1da51ece440910a86df0bf47d7416b82d60dba199cbd117c62f641998a808f2b03940fb81f514dd13a6253931489a327b426884e920191d863ca922284232d3c5ad8b430ec2297a019c03304211d3e019874e8e4700cc39144c180661302382c0330e091e7e019879e810f00cc04347b18066277a253c033094d13ce01984f28b7300cc2dc45838066160a28fc0330a3d1a8e01986a28a3700cc28d45f7806617da138c03304e1) (ReplayFast.packedGroup 6 0x4384ab6808f1375021e2b98201253200c404381bb07524b6404d85471801026e2b98087034e06540ad8201036a05c401881bb0e5a1ce41d48ce3253249ec64092d90a8e026c00380470bce16e40de815b0e7255b43d589bb20f243bc2ed409b810e15cc0dd82010062069c0ca81b50e5a1ce41af8345013613cc33685b90e4a140c1de409b803e15cc04392990376080401881a719c606d40b88c81032a145c1c5834522a249ec04d82d525121a5a04dc5170d024a243068697141d021e2b982010062007c006811f0242021c1af814f02a64b644fd80c3069e026c0ce855f018e0da400882670bbe4e1c1bf93891325031e06180870242047c1008573069e026c00f800d118e06743b68153102a411c2b58667067d030e94c811f0242021c09f803125b202646008153029e15cc177820124f6030c3b58739037205dc9bc915b17763c747e682f71f4d030e39286e32abd026610084a7043d021e04c819d00621ce408f85730402007c00680c30ef21c94043826c818702640ce80310e5a1ce4090857305de047c100801f001a493c12b80c3010f4df420b808708d5030e13680c30bbe1a0c5fd87f0813304842b98031109201ac136808f8cc2576203bc96705f22864755407384ce050c0a782bf033e099a018c8090ae606bc01880c70ea20ea40d6801f00e6026493d818508d2458448c80cc8063031c3a881a5033a007c01880772602463403981c50192030c131826d0bea036c065808f094e1114245813b0809036e018807700e6031c3a8918d038a007c00688148193003440a80cb064d031e00f807300ee00c400680c701924a2c06d873d033a069439881cd04ca09b429884370f5a00f407d83cb0cd6023c19241cd81b6026429d41c5834a06743d8810b9cb2030a06dc01d00e6032494580c700ee00c400f810b0092042c04780da8217122424184591e6d036e006826504da4e94973805f02a2038c87840c980e649e41d48c130c7e080430540c780e6007c04c80770062003493d897d018e098c132815126f6163c04b8812818f197439e819d034a1cc4347887d0a610266018801f001a1e4c04c833d27e50266332877e80e701dc018857301324a64063868300e6069c08f8121094626ac11791611092199406d4073a53201cc063c099018e15cc03b8031003e003493d80c92602042c8ec82d121c208bc0f3817315460a6a085c01f006201dc2b9809901921d44100916101b6151c0d385ab050a118c006804307e622fa06dc1ab033a047c090855f064e11ac9cb826c813308042b9801f001a05d493c83a9050602640db90b910290326018810b01b61fd411880c881b715cc03b8031003a06bc0ce811f0242157c06d41af80ee25b20d3c201036a426c0f0819f22fd032606382010ae601dc018801f001a1fd4870822f03c2079c0648173131606dc038873d13560fdc3dd863c821708042b98077006218fc6328085266223740da80db864e1cc439e826d0492553a063c2010ae601dc018801f001a04bc974946d25d61b9c37584a7231a026432f8cdc81331c7469d40778ae6026408583a90762031c06d8077260208040da81e121c245842344099803e026408583b1018e036c93d81a70ae611a448c8190834f01dc1f44191850e126c24e8bc0818f042c1d480770322031a0cad09b0402057c0da81e1033d0646398873d0ef20b4c0b640c782161934a8180db02160264335801f0c9a01dc3a383a9006249ec0c880c707e606fc1334191ab4e11941f4809708fa42ba04cc6650132042c018801f001a0cf430c877f1105042e06d80770471036e08583a9032a064406d81b1076201cc03b8031003e49ec0d390c3099e0fa404b869f058a03449c2846308fe102430441a787e216b42ce419580ee05b20c8c10b02df007c00688970cd1042e0ca80db80ee03a422f807300ee14ec1f480db0b0901ce33287930062007c00680730efe21c4a0940738f2601cc71986a681b701dc20f82c4818f509400587b8813315cc8c6407782a601dc0ca819d034a0ea44048099035a00c493d835f023e048409f809b029e157c1d780c718024e5c13389bb06d222bc2da8bbb077d0336503823a818f01dc2b981ad08d902664c1847480ef509c0a9833e809319944ea403180920334018814f00ee117c33284be80ef4a6402480cd01b6031c00f927b0ae6199479b83a90e7a047c090800d0abe231c33d8a07032100c606391512532224c94c80cd01b605bc1d480850e7a01240d7810b018e007c00681851f7e3e047878fc51d0601dc018866501321edc41785791f66012c02281030746506c2af88c729c105be08587db01b5042e02481ab12f9036e02480db018e033494c9151040204fc0a9809b034e0b74085814f1efa2c4c1f2816f0705042ea13858e81b7031c94c91511126454494c8fc5018e0124100811f0242036c00b8fbd039a0cac00887b100a600740e28fbf03de21dc26d843e81b70edc4be40c7a532012406381cf033a036c0e783a9009203340d580c7253202144da811f021502160428cdc8217073c1d4810b0092033439e83a30e6206740d280c722a204842af816523322caa0e7c0c712f906a6020932124f2040c2af8c12826f066c0ba838881b70c9c06d410b8216031c0249151075206940ce813703e204bc9858b2b009504de024819d034a))))) (q (q (q (ReplayFast.packedGroup 6 0x257c52f8b4309ca4dba057c1e113f607743e887770076010c16680ad049a38e204cc66900ed021e0338201010a01cc94c80310d9e454493d808701320eec0f8817702e23204057940304720e2c05684791802224c05f8b8d175a2e5c5d791231032203c9868b8106862ecc356945d175502fe0188067010e080404c81f102e20eeca019299015e08e4056915100e6021423c8c01112625943a2817719021a5c93d81dd26fa42fcab69158815f019c11c80310e8a019c043820101320eec0429299015e300496c8546815f00c410086bd00ce021c04c83bb0d7601cc94c876b010a1de439286a70526217204cc1e10aa21d140da40678ae64a6403980af0242047c10080850062454493d818501320bbc9908067017e06e40bb80c725b24cc2063c2e5018e2e3c7e98f111d0a07b47c140bfa642044c0428073253200c4367801f001a454493d838b0e721cb4056819d038219c423c81f113920d0c60088c7112602fc0668b73171608a45be40cd819a29dc4a08e4316f10336891881d100a0c6c18e80cd05b62dc42c68a6c819b448c40c91450f222dfc5358b6f092a1c4c12386b8817f224c58c8b0f16162c348918803286d019e090803101320bbc990929900e602bc08f8201010a007c006915124f61dac3b98779256a1c94353838b033a07c405b855f118e05941d7804f180207ac42b8b1316322c3c58d8b091622224c1e083e30aaa19dc05f83c9263a019c23b4099a53201cc057808503564ad404c40af827e03ea04cc19b0356048408f8201010a01cc94c8031003e00348a88381096e2054160855f086e02bc93c92d9013102be9c2940306860d640ee824a810b01cc94c8031003e00348a8927b0e821d0c06d80af020e010409f811f092211640d48085118e52443328aa306da0332083c20122f60afc0db83bb02e2500c03b40af8062178c057931f264102be06d845f040200c42f187430e8201cc8a880af22f645f40db8381007605dc0b881bd08b23204a0181330d2e059c32240af81b6080401880732532007c08f80af01f704f40a08016815f01042f18735001a12dc332855f015d036e10080310e861d04039929922a249ec0dd8f4f0372458c0bb8137112603347df8b8f1f6103369bc87430e82054c29c8106818f3c7c7e782f71f5101ce03980310072178c0de803100721d0c3a081bb01b649e406685e30e521cd494c801f001a454493d80c70d8205ec08580fb0185042e8ad810797760282063c03100721ca439a825707961d0c3a085e3003e00342e3884d0bf2031a06dc03100721d0c3a092990c7e0ca2066c03100721d0c3a0929900e606ec7a78f37026e08040f840c98d8601da039c03100721d0c3a082010192178c39a9299003e0034039835f025e4ba40838381023e04842578665015f231c3d44073806200e43a18741019249e494c801f001a01cc05780cd045e036c083d17d22f60afc0cf40db912e05ca057c073006200e42f187290e6a007c00680fb09b101ce06480310072178c3a187290e6a1d0400f800d015e036c03980fb8a3e0e4a06dc73508b219940cc89f50c9d02be93c803100721d0c3a09299003e0034066822f01b645ec15f80af0555036e09f8172819b399ca7681e702e60afa064c0310072178c3a187350e824a6400f800d1826319431f93210d861f541388231018f01cc1324025804a437a056c7390e5a095a050d00f171e3f32047c58b03564cda043c7a10e8a426a038d2990d1a533c93c82ed020e15cc1a784810cd100e606380a10ef2023c1d4803100720d7c9c78087034206ac39687390402007c00680ad00e2032434580cd04ce225c15b40cd82b64df4066407186be1a34191826700e2287c39140ad818e028401c835f010e023c0d080310ae6080400f800d0d8202b434688550646179c13384810e4502b601886c1018e028401c8087011e06840d58201003e0034064868b0fe2179c06d80ad02b60b3413340db819a07440f4812b22d10336a2f91ee81930d7c191826700d6050c1e640c7814200c4a86801f001a00c4043808f034200e40508261018e1a04b07950b2acd031e2f78779090a54343ce86810785028604780310e721c941008087011e0684018929900721ce41b5872d04ae031c0f8838107520d7c9c781ab003e0324050923304ce13fc21b8702814308041c0835f271e06ac038806b02b602849be850723dd0326018873906be13ca063c35f028604c447886ef0bfa099a01cc087011e06840d580310e5a1ce41d48201003e003493d80c704ae00e433484f5082203240408083268a192c26c85f108790326396873904ae0dac096803b11e209b201cc72d0e72095c1b5800d03ce01f42828161048a01c401180c9019a1c941324037807200dc7894039807200d476040cd8f5a08b4377858109fe18f2064c24502c21cb439c83cd21de176c49884d8818f021c04781a1035600c42b98201003e031c0f38505048a4df406484810799032634182cd2a1a0992063c08702de023a04dc19b0242047c100807d0abe2054160810a811f00c42b98087256a023c1a7809b2bb2066c090811f006208044fd80c706be1244039855f06d1031e061870504da04f41c040c382a6064a04dc26b1105023e2b992b5069e00c494c820124f606dc15f917b02ee05d40b8819f22fa057c64092d90f06) (ReplayFast.packedGroup 6 0x1832045c56d0cca31042b380f300621e4c29780db0c3a199430d8005001a198c2df83fb2ace022c3fd84fb02a605640038011076a1ccc12780b5040a0e9c06440f3a50603ec07980db1c3603cc07d861d12163ffc20a8fec81f703ec9cb80db0c3a1994121869108ba113c86880070ff6041c085811f0d36035c20a8e88823f047c06b8ff5072e3c6208fce8b072e39b2085ce150c62375c2238df2820f036c6e9866504861a44083898d023e18c40858dfb088e376208fc0db1c29042e3028dd508e237f2083c0db1ba6090c34881071e2a3a247f382a30baa0e82083c107082a3fd2083c631082a3a342238f1881f7036c30e866521a2001c3fd88f481e703cc30e90d1000e03ec3b5879925061fecab640fb8aa603cc30e90d1000e31bc3bc876d0d0241e4911956c81e7154c3328005001a1dfc30e90d10016186c002800d27461e7436084ff0f2602b43a740e79512126c31040db813e098406cc15112d9034e94193970c3a588412f808a8137026c9cb80cd8cca11b204dc61d2c4202ec069939704be199430d814d0a5e03340a08381000a003433180d90c26026c25740d98cc614bc0a680410166036447c822f04fa041407f80d10785036600286810d061d52069c0bb029a0104332800524f6229430992cd0ea903360208233027643f41c086da818f083427a408f8522023c97988bc81774e5c12f85c2815f054c01b866506c2186c33184c1000a003434883510e1e01dc0578291015a168c3ce88850d2e1fca057c6650cc6186c2ef874508da118c14e80830e8a001400685c70d8200e41d9879326a217a204fc129015e1d4c04f40af8ada027eaea861b000a00342ef879307f6146c3608ca12ad902664778f18811723cc2d340878bae564a042c081263101ce0398ac5072a2cda039c39b1371019e00f874300ce01c464140678d86019c03982ec80cf019c039c00b2511019e3a280710d860bac23480730bce37c4042806719ce43a2042c7450d860bac2f387390e5a08842b8883880e7179c03886c30e8a1ce43968221010a1eb40394085874e0dcc2f380710e721cb43618221010a0c8421a86eb0c021f3c42a804f1802497c5038e8d20063c6427e8f88810b1b0c2f380710e8a0884039c5c7089611a2038c03100e20e9c44d80850e7243bc36182eb280237c439689fb25be1b5c04391bd0bce0cb419b823d0a6a0f3413681d900e5021e04280710e7200c41d390ef0d86226c17594010e5a4b7c36b93570bce4f8429a85f71c810216361803100e20e9c44d82eb074a0dcc048874521661a1c98f85df010a47649098a8d0d2e02f4043808b04ca0cc49f0408b809e2d745a18355009e2c4c5ae8b5b1686297c47d955d0f0e02ec21380d8810f1a1c3a2803100e20e9c44d8373010a476498f85df0b521b0c175940104420cb411e826d00f6118a042d31f0bbe1a1c0188071074e226c85986c305d650041d2837301221d1439c838b010a0cb419c854925d218d400b892704221a5c4d88e40810b177c1d3889b21661b0c17583a506e602443a287390716013c04380ad06ee1bb413291690109021e2ef804f113642cc048838b2a022724167803b04ce084434b92330bda3902042c697042101ce2a791ee80e300c436182ed11360aa414882e921861d1411080710bce114c92f80e7015a21543e7960f15463c647fa8ffb1ffe400c7c481b3013d01c601886c305da226c14880190e8a340c17490c3283a1ce439684630bd201c403980ad05a60ce437580850d2e44bc129922312bd021613285df0c5101ce36182ed0e8a118c68180190442190423e88550bbe42ba038c6c305da430ca0e807104862552038c21b12aa55c489a85df231d019e361822108da19042f3885480b7001400687ce80670a4c0c890008063021c0488067040202140398031003e454493d80330d86016c93c9403271e430c35d8019002605c409580b70ae61b5c96f82bf0bce1ce4396869701161de403881c101a621ec87c804f057a0d140798a5f16861394101408b80ce007c94c80310066016c93c94030ae6430c361938f0dae179c34b82010d760afc396873925be0064005808500e600348a8927b015a1a9c16983390d7e094c28b8b1312be0b7a02dc08700ce080494c803125b21c9ca104033810e4a640189321018e016c019808700ce08040428073253200c48a880770e721cb40d881a10d0e022c4b2809906a1022e1a2808b1125026639b81470199016e04283d500624c840439299018e00c404c805b0bce06f202dc087034206c401886bd0066019c10080730d2e016c0ae80af02c1026604381a1036200c435e87790066019c1008073003e454410483630dae0b4461f812f09ea179c1c086972bae4e8c00987f701a500ce990808700ce08040428073253200c400f915124f60264360803306c64b7c09780770e721cb40d080cd0dda0cd49ab804f1626257ca7d82de819b07040ee40c7a5b25082019c06700e6454401980bf82ce2592019c099010e019c1008073025e493c87e8ef102c21dac3bc8033015f00ec1974099a5324544990808700ce080403980310b2a02644b28167249e3bc48cc86eb25b21de401d922f284226aa04cc595253245449908f7d010e02440338201010a01cc018801f24f60d8c0978099016e078405782090ed61de439286a7009e)) (q (ReplayFast.packedGroup 6 0xa742564175954604da015c03d02fa00ac13695d9009600f40be8263008205d400580090ad20b9c496822d02ed05f6022817d008205d401e80450016001c313883b0b4e24b4b1290fd2702559a0bac03d008a061c0ba81870bba00f40159602830f01140bec03d2ae105ee020800b001224b42b4828f03ca285c985404b8096034c4c38f2482ef16ec14741758bba1a120b9c0d304a105c6a4681870e1101460088007079e007ca44805082df1e2c3c38b9c82cf0544189416585fa377a0b0c1bf13fd057e00f8190827717542d2409f813e189a09bc13b200203c47fe84e3026e40149be815e827704ec0afc15f026e40142ef80f102161ffa09bc3e71e3204dc0b0816501e23ff4800814f09c50596408900482c34e2409b815f81e220b20aec5df13f6033209dc0f126f6385c2f08ffd0832042c7f441379e3204dc7dc830b05e20c0c8028fa500ce3f2a09bc14f272e03c42e1413584da006c2ef96028267179c673412f811632041fc862681e303c478c95dd01e2054c409412980365762078c1291d8e4e240784129822604a2095c08b0be617c492f956c81e303c4ab9808f2acd04a678c8ec70c860bf40338fa481e305440788ec6821717cc06640f19e32056c1848fb881431cd4394866b0cba003405085c712f60c8422890ae814303c415887430e821af43608bf10216167c66f8c672ada074c050410b801a11443cf90ae81e31d0c94740e786d6066206ac04f091a26b2019c66b0cba1cbc3a380a90e76039c41c846108aa15b42b386650cde007c06a90b1006603c429781d310f103c607888c329190356335865d0e5e1d1c054873b01ce20e4230856d0ace1994337801f02161d0409580d501e243f47ad82e1051204a206ac7410e8e042c00f866f0cca15b423080e7015219ac32e872f0e7620e4095887d1cb20354097812982520a640c8412f856256bc73f82648257285c551812881cf1d1c3a0810b01ce04a67e583072009039e3a3856d26a6007c073810a824b19e45b94121913a0f74576411f8bba0332085c73b0e5e042c2ee80dc8217042c22d8fbd20b6248c214905082171cec397874108b655dcaca8435273a4e7c27781510fae22a206dc0db2a9d04260f381d7006207ca083c5df01e717d406640ed862e37da071c5b30b56033206ec3210199036eb00862681a70c2c2e040cd8c4a006c30f40038f6a1f140c48002819725a42268841172102ee94e8fcc815f104c027409b803e0032047c5f3011710e400d91f0810f18dc12a82970f8d020e36594fd09e101c618882fa80d3006c3544055803e0e3201ccb9b08922de2016c0dd18c500ae00d826c80531cdc76084dd1fb9006e015801b005a4e5c76586650056006c016861d07e20fcc8688039266e001c30d879321de100c014403981da113cadf9114805b015401c801b24ba00ac3328005001a090c7658fdd00d239f426a802d200d01a678e875b052246dc2c593fb0b2d01560158ca500a900e63328038803700ac652861b005619940e9801b00d631042018663115d006e0e9925d0c3a186c0158665000a003402a90b503d221c43c990ef00e21d2c03483b3125605b400d89692802100a038d2d9054d01a6102876702d9015602a802b0176098c02cd397067d015602a802b04c2084c78e8fbd06160bc418190151f4e019c7e64055805602ec30e866504860014006869100b2404c78e85d500ba01542b786511c32221c13087e31f7a15341858fdd2712405202ac62b0c6218cc7fb8f8b011a0154131937f067d015601e83ff0b9a0154071405d811e4cda02cc06900e2016400887fb01961e9202cc07100d200ac30e86650c360014006805d020a4dfc041805929fd020e3328005001a008c020846680b3260440a805500b1017630d806900e2020c015861d0cca001400685110ed643bca348403000e004c86894ff1302016602c805d08d5020e0ef81d703ce1e940e34071826201a4015861d0cca001400685130a1e20a4372937f00e20204235856722f101c6332802b0a261874287937f020a1b94002800d00d220a405d8071000e0494041907f08da36ac059801b02f9020e002800d0056143c30e937f00e20414a7f407181c63912034c02b0cca001400680690082020c03886630e1101c60348083000a003402087650056199403883fd0cc6150c011407180d20014006861b0806004c02e90b280d300ac05d8665010e146448c8071005602ec28c861d0c36460c03482070d0204d2043c02b0c3a001400680870c9212ea043c665180201c615a892a805b1e74084402b819a01c4016802a80e3021c015808b0cca001404d82fd061219840388f9c8137021c04d802b01161994002866100e23af41788eba805b022c07980ae805700b4332802b01b6034c42282b881f7408414b8f9081a703cc332808b08c600b4148820701e6036c30e95670a325884069896c810f03cc06d8098805b1a4433280db005603ec0838df31e463c9401685a321fe021a083c0fb01163c7a07dc02b04861d6c04d80f30116569a015c0f30cca00ac7f1409b8116026c46b402b81e6036c12186911e2638442ea802b073a090c33280f31e26036c708802b019a041c00288fb05423f1c6d580fb06a1041e78980050d220eac47d82a11f8e36ac16240cd81e6022c06640fb8116019c33040c99802) (ReplayFast.packedGroup 6 0x316a04fc859261e453204ac0c101de2e6caaa87070181023679882f51ec5022e2bb88a72799016e0fd81ff14ed011eac08eaa801704a4005809f0bbe189c34286f301b900866f182fd1c49002e944812b001604ba00dc5f5019a00462ee85f500221784066401180360084b1984870f56004415484570ea100460048021045a0014a9e801b0f5657442d682e92c66121c046868d25ce097412f821d0022011c0da876502c645fc29e81108023002412f801b004258cc243868d0f560234068821d005606d400885c28043006c973800904ba00149d28021074e43f40028bfb283625b2010c25d25ce4e9487e805f2c660aec15980e3276216dc0bd83128037002412f95668023053407f40098c4e001600285f5023e20dc002801b233a178400d8921217e559a002c58300b600243c9801b000a1a8433f803101164c041a4845d0022169c010821b007603c40ab8367040a1642008c05b02b60024350867f01164c0422e95670d4219fc04580310d021de4002800d0f26542c83c80fd000e0044009940102b2063c102818280b7006c41d858300b617842e18ca10ffd002600287930036025406790ef0d5619fc045925f031e00242338641002200843fd956680131e4c355867d0cc6445c8778005238e00240bb828b019204da04ac6650f261aac33f808b24be1e4c35590ef0036063c04a937b0f2643bc002824b0a6e04da04ac0050b4e119c0108640805b00b400f8aad184602540078353039631640e68c5d0e2231820e6c5650ec1072e00f8aad00622bfc0fa8c23012a0e6c0078353078e208443781cb09360732016c031005a2bfa04ac0950397497c62e4095803e2ab424d8c61012a065c0188aff073e35a46618c22812b0254ae08c22812b07ac0e58c5318c20254410886f24be317429081ec839700c457f8c610f160254410886f039608340f18c5c8397318404a8821039631843c5886f18ba00c457f81e383c614ac2c940958f1600c4a5a8afe805b39ac62e81f10f2e007c55695c1032e0254630801f155a14ac0f7802c83e3497c0f141ef80c6480400741e383c631720f6cc5d217a007c9a38aac83d70d5463041e3803e126c55640cf8cca033a0e8d211243e0eca0c8c031102d033e4d48451019e078c0e885bd0322099a0f1c9a9019e178c1f94191a4be007c0d68174819f04dc067801f24be19bc0c88aa303a2078c22c81ed25fa081c48881eb04c2107c50d41eb83a207ac0f6853b04cd07b606781d104ba096cab841e3803e497c55181ad03da16a40f141eda4be007c551800d03a2078c0e787c104cd078e06781d1023e276c13340cfa4be007c55181eb03c619bc00681d10bca11440f681ef03c2033c0ce81f1039e0fcc13341f1890e07c44bd85ff0e2a1c820f8cf350ff907be92f801f154600342f2866f08a21fac42a86b10d1218e40f6845b08be11bc0c8937f123e05b414a895925ee0c547828f1b1e3e4eac86c90cc83db007c337925f1546114424381eb0c7e1f2c840947904e605b20f5c01f0cde497c0f5845f08a204dc5518191090e116c00e829913fa1faa0f5c1eb029e03a20f5c5c302a603a20f4c9db1c71078e1b081d1a4be07420efc63f04dd075e1b586d6817702ec7e841d1826e1994299801f15460e340d0853308a2078a085c5e10215073e5fd804912f5070e00f817480531cdc0148fde836f055c253863a830b00c40e1411988a6120a007c00f00622b2a007cb5b003e29940fa81a7001e2cfc0c28b690ab61b8443487c9023106160d38e6b16960d540d38e6b169606140079461039e2d8c36e8b5b0a3a007c53281f50da6332a007c1cf16c6069c36e8b5b0a3a007c53281f50da6003c7358b4b07360d54665400f834e2d6c36981cf16c6147400f8a6503ea2da4272855b295606dc5a5834b001e2cca0e7c2ad003e29940fa8b5b16d2156c0e781a709ca1b8436994ab10d621a45a5889f0f921e5c10587a7167e0e9400783d716660d14a3b41cf96d214945ad41cd83ee155c67541c1ab06387206ec6030cca0d242ef81c10f26073439580dc839b07343c9834f0e4907363c985df0e5a03720e0c665038226a20e3c041038b007c87341c188b6117c0e085bd27123bac33780310e860a7c07241c1a02e01247f6813726f6105470d4135a6fa04d20ddc5d5215506e62f8811e8247040c0188122832f065c92f8bc0832f2ec401880e50ab6065c5ce81b906aa2f120cbcbc50ab6007c53c81fd032e21a43e487a717260e940078a31170e188c58d41b9803e161c0c891f5006206ca0b9c25102e6522a063c7e911ce031a09fc01f029604fc41f41b78a424ccc8c985c8836b008c117848e83670e6c1cc80e483630b1c1da40fb81f63c920d7c0d30b8901c603890ba81cf1cd407341ad93ea26ca044c1e1011106ae4e589268317034c4a440f1803e17da044c1d5011102a6054815b01b102a605487410e6a488a054c09f0cca02a400f804f071a03c2054c66f00a6054432387290e6a12f43d6874301521d042f1815b03561f540c541ab8b761b0c47041a98dfe3d120d3c1a724be2daa0d3c137034e001424c8b6c834f126c53341a5893a04da0d0c9b3009d067e2158e1c833b00c41d9419b8bce4c7a0cac7b30fb9064e18483031d7d061e2669009201e131c7ef417d893630c2015c02b02a6011419f802a82ef))) (q (q (ReplayFast.packedGroup 6 0x25b2009c001058a16144b68427084628540ad896e800325b4009901f00023f944d2842302b64052009c0011fca25b4004826103d63882000c0b126f625b479280cf039604dc000960f1d31000679280e902da388406b8001048605ec0df801306ca0dcc0d040019a721bf43f080010f5e0192058d01f016200cc80a40b1826e25b480f842d02b63882041c569042500ce2148136803f06fc0b680e906c60f440414011800a0eb405180b10022019c0ae92d906c604b400f8233009e179c00781a70066025e0a789d28067184442e401f8762004439c872d13f60eb405180b1025a0d8c19a803302ba019c3a282a9019e0d1414881d9003e00a2019d0b3215a04040a582b7047900a601b8351005218cc7828eb905fa3dfa014c1e50d2e00a429e8116803f004405892888023004400f80330a5205b2019c0050012013c92f824a803f004415483b1074e42cc08281010296054c64384b9003e0024002824c803f00142d4837123b2007a008c0b1002205640aa90d1000a189caaf4011800a0e9c15483ad014602c40968231021a430c1b1833107620b8c11080cf0022235422e856d0c3204dc70394cb012d004600283a705520eb405180b1025a08c408690c307620d8c1718221019e07641c583450522114c22b80371c0e47ac09b802d017a047c01989610d260f1c02782c5103200440f2914508e618cc05b8276821b0d8c06781dd101a0432110c0cf0246052c119810d08860882118c2a9016208c4a4a8005231e0d1486881168463476410fc005003d084e196801283cf00140e141e58ba644041ef40db9e4210b46f9409980160264020812303cd026606d939703be0262038c07107ca0bdc7d741df83ca1b3c0ef812b03cf054c02541df83be079418581532b29077e00281e503be0c2c0a98213000a4e5c7d9839109a6559432b8fba83cb079471081e72bbd084e121862683cf38849cb8167203d07969c4800b2ae1077e0ec82a303be07945c893890cb507960ec82a302a60c2c74141df83b20a8c0058b91061604540f2933c83b307647e1821320423c8c1788fad0606077a0ecc1d91c3e053c0f3421383b2387c0f38213029e3f0a109c30b1e4501b6261806c83ef25a4a0e41e5800a07141728c01052225a40ce84b328360d6c0f241c5806201041488231038a3e3a0ecc1e703d63f8c9cb81d883d7108409b41e79da23c8c18a830f0e1e40840efc0671fa5072e0e58ed083b3059c80e41cb82ba0c5481041a98256012a07fcfb300d33834034813701fe3832057c24326f602ba07fcfbd26f610a47e04069a6fa3f140348137115603fc0a883151d7903fe9bd878080d3054475e937b007e24540a2831503523cfc26b925f005a03fc63e851500d219620cac5cb032a08920c1c26d124e060a0e4c6e9202906e62778400836f1d8c1c341af87a6077a03fc03b00fd03260ec80c881e31a44078409b828a026a0d6c6650a7504fe018813e83471c341344003805e000a076c50b01d905c6376817080ab076c0d6804f04ce01520d0c5a11f21066600e82ba82cf10b409b4121880e217207ac0f50932072a08fc213113a06dc09040e7819e25b206dc66501b50126123866501b6012448d408d9f7a06bc04640a1803a033c1ed4097812e06844b0405f915a0724206403383d6127c610401d8cca033c00e853b17f6047c0dc80492a0616f42fa81c30912079c1a08a0a803b0914857865d0cd6033c128826525ce087c33780310066028433281c3003a193409b800d105a059c067826d04a1007606782650bfe07dc02f92e70eda007412490fd05c245bc1d940a18cde199406787430332039c36181c30d1a028450081a28397126c0e542518cca189c09b800d105a02a4ab8424f8056048a126c04f0497015409b42498d1a53da123c82d048b003409b41fb83f63b3a009c2e705d2004c9ec417d82fa074a0fdc977026d06ee163827e836f07ec0dd41639d9e0a947654011819e0d8c002918d03ca1d5c0088758803f007c0b1405b803e016a04dc09b036d08ee04d863a82e3026c0b84121803e048211cc01f155d021600f808480bb007c02e4237803e1e5211ac01f130908ce04d88da8463007c2bf422b813616c2086c09b021908a600f8a0481eb007c07a4221803e1d5210fc09b1189087600f889a8437007ca004097803e025a10cc01f0edd084e00f83dc80f7026c03d4211803e4bc2104c01f154904b604d812c840f007c53e40238136008a102c01f14ad080e00f8a5a8403007c53741ff803e29ea0fbc09b0b8d07c600f8a4a83df007c53f41ed803e2a0a0f5c01f1525078e00f838483a7007c54c41cf803e29d20e6c01f150d072e00f8a528377007c52841b5803e2af20c7c01f1509061600f8a96816b007c54d407f803e01fc05a4175858605d20c1c769001d003600f800c82f7273c50a8315228505e61a98355034d00160028768801b19940064177820a06120bad2e704c905be346840280d319940344163a4be05d2050c01f014103560bc854e801b497c362845101aa00342f281ce81ab497c22885e5019e0fcc13680d5071904be173940d05d104ae0228122825317640dd41118d5e0ad414093c481ff074c4bc40db819e036a07ec03115e103ceaa1869881e31e3c0b78b9e81bb184430a81a6819b178407940c983c2157c25540c1a30e) (ReplayFast.packedGroup 6 0x66023806d052206741b9804100a2006402e89fb0bfe17f403480eb022d006601d802f00820a44136809b02ae051400c81af25b2181c226830d17210176020806d052206741b9805106f60de401d8c4901be083400e8607089a00b44ae405184ca466405f404780da0a440ce837906e600ec0178041019e05640a3815b076a0764226945300720c045c892d900d6099c053403b85220174013802f0076002caae803711f607e4148803100fd00ee013803b2aba01040ec8047006e23ec07d84eb000a013634a81368077009c07d8041004e0764023803711f600ec017830121e6209c42590db03ce14bc23784ef062a01347828f0d1e364eac54684411e2d00ee01b8291004e00bc93d852d043601fc00481a3081d00de0218687238e0152017c06d052200bc013800d0076014405b8023010222f401b937b0066557201bc291005e009c0ec800d007601b40288085016e008c04088fb0ba6010401b88bd008e13841f7882721b626fc03d83091e0a3c5c211840b27565574304846f0ff502de018821c810b00bc148800d0076050c0aa838100620b5a03ec15b001901b60138f8f05ca0a4402ec031010a0032020c0310082009c14882e5038e3e3a020c29100da04fc19d80310c26010410c821100fa0c9c29181ad09a2033402e406d804e00bc0a681410522300405b800901c601b446b40b7805e05440a9860703b24cfc0618217039501b646e806b0ae900be017806d016e036c2b18b91266e03d437b945303b24dec4c680d700720c04226810b0322352c55881e3142204da06bc0d701c903d607a80e5005e035c0b640f581ca01b405b80db0ac600bc5c8933703b200c40c880d7022a0a8c11c84c91e35039603680b701b6158c017829100d24dec2f081c5002d036e03680b703b200bc5c885d118024cdc018829109be23341f7882b1112036c36a86b500724fec06b83d881b700bc03680b717224cdc26f81d9156200c437d933d01ae0454295823481af01b405b8c0100620a444b493fb06ba12ca05bc01d0e8e58d2017c02f00db0124172402f816e0124036815d012e00ba035c2c704dd00be22681d9267e1d1403387bd007200bc2118562805f03e426e813300d600bc0c4811d0f86217c2b08589026d01ae0358e8e80db02dc024860701ae07dc01883d90e8a58d406d85e7008a042496c8347045601b206dc0491905035e024844d0c0e076414883d9033a25a41798038816f21e43a1933681331134275856280733c341518e80805b0bcc18283091e22019c7864015819e04fc600823701ca065c0a78603068a044c01680990366005411484f9174222845d24015832e0264aaa88210f9a476401c818f042a00542fd8bbd0f46159c38d844103a100560cb849f0ab64d0400a81ce8073065c2248039114202f204cc197173608045cb963b093e156c5ca93f523b20492016c14b02a612e2013d25f0039003609b80992ae2003401681d3004e070405b80db03b6077c0cb82bb01ae179c92f87450a5e05d409981bd08d2051c65a80ac81af02c46ef40b7813204dcab8800d004e07040c14027a4be04dc2168099005a55c400681d301b6077c0ed8e95004e035c0ec817508de10ec7fc844f12d600c407a402d826e026405b819f005902660ae813703d60264009810b238e244c20a93a083d704dc2e1810b0da21b7c7f541dd848600220edd453085a26320e9c68700a906a69c481a883970374007402d826e02dc8084005800a00b2007c005001d0716002880a832f00140cb417d800a05f20afc00502bd070e0028bfa814f001405341bf800a23220dac005052506860028890831f001411f40f5800a03d2062c005018905ee002950e82eb00140ed4171800a2f520a4c00503a504b60028c3482330014618410f800a2faa086c00503690416002818e81ab00145e640c9800a2f9a060c00515c5025e9c4815d012d0276067829118020b9423c80ac80d701ac9be800b1bae04dc2168e9480d7001412281d91d22132c01681370d2a057474a40259c3a015474a901f00d2033c0ec809d1e424cfc03590110b0a011418882ff03223f447d5900b02061acc26480251a72090c0278213065a0dd40648272804b354c06781d90fbe1f74444888128aa19542d186f50de218bc316842b004901ae790805500d2033c0ef858480ab0014034806b026e114c0ad925f00a901ae0028069019e114c22e813700d6071410f80d50182057a06ac59b14121662060c00500d201ac22e80cf0ea24c04b1a8011029e0cec0e18267032247644de811881630c54000406b800a11741f58137005a04142c24069800a02c406a84a1015e069c035826500d2036401f845308ba00c409b82090f82121c12080c102ea279c87e81710d9a09d408740c1800a04dcb1a80f50412462466f80c080d302c403086c900d10366058806100d21b2400280d5094202c401f8915015e069c03580d9027a052408684a718020ad40cb81a503fd043636d804a81b3035476580331d9d035606c80b080330064145828d058e0352058c0b1021a3f04185901e821b0014493826d001e04dc082c00d02031a540ec40b7885a10a470c40b1800a04dc790800d03b21a5479281830162054475595b911563c6c26b802c816323a409b405d80ba55fc21288fa8027004c03282c503d62852032c005290e)) (q (ReplayFast.packedGroup 6 0x66c00a8017005704ac0744017802a014400b806700aa00c200bc01500a200041368267065a53f402281030056005a018c01500a200041368267065a033c121800b1ba601a43ec90d700620054028800104da099c19680cf0ad204ba018c19d00620d940ec80b11d7209e4732403f865a53f4067811103620ad2018c3730965005600a803102ba03a402e800112060c440e44031800200c401dc05d2abd00c600a80011c720c3c055402b8abe09ca00ac0310092005403786c722320174000915b215a264a00bc06f0b6a53f4120805704e50056018801700920174000911f00564fec00a955e8057093c02440178056012402e8001049e005a015c03100020d7c131822d00b6002c024805d000209b41318603044e048c015911f018e065c07882370cf2017c0af869c800300fc0ae804f007e4e2401f804f012e017401d80010176152c17b8f9c807700ec027c04f26fa00fa027c04f007e05740008052809f056c02740538176014c1878ece80a7000405d830f1d82108c765404f8002064c2ac403f807e00040a7897c807f0004074402993ba407a000c029000200fc1f680612712053c06980fe807f00fc091400180524df4000403d862a0dba000c02900a20154014803d0001001648a856906be0ba42d683f280032454028800503b200042c280b112de1bdc73281fb027500f60ad803c8053013c014815b029e05b42cb815d0241013e014814f0093019c0094029807a0174014800b000a012c0bb8745030e1d6c5068390807b007c014c029007700f4091402980ce25b200fc96505e20c2475d4005848600a401d8053003e01fc002877d00ea00f41a98ebd061e3ec44b6933512c900ee121803b0152012201dc01f048601fc002800b00f20ad40ee807d06a63f02014c1dd009d007e03280790052007c12195b700a61adc0a7803b019e020a01dc0cf057602b40b6402980a6090c00f80e1029e01fc9eb8031058e1c8c3e9808900ed007e0a780cf068a090c03f8005001602bc03c8061024e065c0ec803b03664fac40e87ed00ca089c12c8603003e07a43a280670051007e0a78155003d01960a7804f02ba019203fc223048601fc040d5c1036901fe121877d0012013c0298075007a0f644f1885c80fb090c0da4079848607741dc407383aa07840f9915880bf19e44458895228a208c35c820103fe0d54aaa405ba4be01fc039805b17ae017c1c5807d07622b741d380790109017e03f805b00e607bc0b8849f0f1a02f4040809100622b742ad811b00bd020602d819900f901fe02d807317a5016e92f805b01022fa202dc03106aa0f1408f808b0f1e002c3088093073652d4410886f00fe07b44ca8991093a232c079850100b5024e0f8871115c1022e05e925f019200c4060817f021d021606a8bcf040e497c5e581fd00e62f1c1aa80ee810301cc5eb803115ca043c04080bd0ab60e6c9284079a95202f2039c79700f24804039408180f201cc040800b0ee20eb45184081839a04143c381ef06aa00c40f894b5104221bc03fc52b0a1901f60058b7280f3090c03c407b89da0174189407980f601e41d6928f00f101ee005807b0ee207f40fa83e116f101ee005807b24be2de203dc00b032e2dec3c4807280f301e403d925f03d901ee0d2807924be032203cc00500e601e4082849b1442043a03cc005017a16bc002835300e704dc102849d001d01b67de805d1d7901ae0358303060e3d4c2128e0280d7383c2128f11061641b2034c129044901760a8800c80b706dc045403b800a002c93d805b032e00bc0af892b012900be0bc8004803b0bf47174005837e002492f801d00160174017817b06ae001408c89eb13de1274031803b044e15ec3f787ed114622340348698800b017492f8005093e05f2002c02f00ba00740df81fd06ae14ac0778c6310d65394002406986ae1a743b186730cea13dc380402f801606fc02e925f186600740fe812d0f1a1294031961117ae306c34680d10062306c0178c2f025a1e3424d89f715e2288c63688b5177e2624352886b0172024c3af8673106231d429f843300f2122c25483f503ca10c202ec0b524be06140a4801d06ae00c408f80ee8077013c00ec1a70406003c00481bf093a497c00e8b490a56183c6318b1f10d6219c005889f101e2c3c02e8b4500622b140348493069a1d741a28b2b21fa0b6401d8fd102d60e9c59b403b871600ec0394069834e1b4c5a1405d801e069c0df925f169214ac101860f163e31cc0dc8b40808f0bf47154041896a062c2a24007a4be1ce494485e7026606f44fd800703ae05bcab6403b84f60aca01cc617039500be07e802f186602d4096849f0f1a00e40b48181180e309408d837c807304b40178c33016a15f490d84331836027c2ad8c24805f04b405a94311836125c09b4019801604040cb400b807600bc02080190072002c5c88099008e01469bd800c808f01f4034400b807200ec017800b28a60104226801900da1d143de84e70ac6179c92f852f0262011c0ac81bd0139011e9be85e7026a06840e5403980da1d0c0368245003201043a395a680330064050801907b20764020803b089a300400c820b005e01b4148814707a211e425384e9027200e41808b9125b24fa200cc03b005e01b40208291033a006400581ad0195006601d806d00820064600874301cd) (q (ReplayFast.packedGroup 5 0x72002c00d000a4df44ed8014800b05b407480150002004c02a80050022099c217803f002d0016009805502da001400ac01512da00b4007400180023c8200ec0011e7500660008f12802f000478e401580023aaa008c0011be5003e0008f0e800f000479640039eb20006013800f0006001c02e8011002a0004025808f1c890046000800f0076001a007c0030352001e0018015003d000e007805d0006016404b80150002083c17f847a8007003c04b805d000601440114003801e001c09f80970006069c005885700ba005400080f7142627942ae400f8016000c00381b50041001e0078003012e001c00a800101ee0954004801c801f001c018815d002a0004010820f04aa0592003c00f002a0064003400f800600440078025001e320c018400f801e025c001805103960072007c003001e0764026802080070004001826d00a2098c08380150002034c01e80ed008210940364003802e000c012c09700ba008e00a80011069000e0018021802a05b40ae885c802f000c0288017012e007600a8028802f0144001801510b9000e0018015002e006604b8070802f000c003c01500ed000e0008015000e000c00b80970032274421188fe8033025c00a8427122d005e00180070032008421180168033005421383508007000c04b8167002a000405240038006033c00c81368007001c01881330002180c13380150006010c22e8453055202cc051801d045e008c039863c803b04cc2e78603019e002c000801d05fa07ec01a8025002e00ac6ee8ded1bca4f242628851096100d609980010c06099c20d8044803b002c1218015000200dc0128de11c52007401a8194806f00540ec8f7f1f46021c09b40038062179c000860304ce033c15a8003059206ec35e80ac8007001c018800305fa000400380310266180c01b8266808b10bc4de8eec806f180c00089bd13e5000e3a2800b048600046e98d8f0fc200540058fa71d023aec7d484dd0005001e003805d000200541a88427138d001e02e8037006204cc95b925f0e721af4003836a806300540b64021802a0004010402b802a00046f482fd1c59009600a80011bb5007600a8001008e379a00bc015000200746f540078e8a033c003956d018a11a200ac0150336005c005801500a20004015824f036a0092015c017002a01440008a150b0a09540e54017802e005402880010ff1005e00b80370029005e00a8017033600ac00a401780ce005402880d9002a04ac0188017002a01440008a150b0a02c412a8163034d00c6067801700160054028800100ba0d8c6e981ab00d21f643f2831f002a01440008a150b0a1f9c0b04017802a) (ReplayFast.packedGroup 3 0x24be002c09b815f000e000c00480010396037401c810d00c600140084007801e000c017800900020a44040400582b6000c0048001002e072c21180af0031000e003815d000e0144002800300ba053c0e1945b1069000e001800700a2001402e800d0029000e002800703860e9ca0d801b00a2017404680410026000a00ac07b00d60632006c02718fe00140a78f29020608ea003c0050002017401980168007102c006800305ea001a009c00500ba098c132813d00a2070c65f806f0082023420e8172800b00140ae800500a2004a006cfbd0816)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31269 : (runProg 6 (evenMask 217) (s31269,get4 s31269 0) p31269).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3910 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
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
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6553 := (m.poolC false [33, 45] [30] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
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
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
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
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h36 h76 h82 h88 h90 h100 h102 h104 h106 h124 h126
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31269 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3563,(R (R (R Z7549 u24 24) u88 88) u104 104),(R u1 Z8 1)⟩,⟨(R u79 (R u76 Z785 76) 79),Z4628,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z1813 u100 100),Z5658,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2645,(R Z6761 u82 82),Z2645,Z2645⟩⟩,⟨⟨(R u65 Z226 65),Z3813,Z7740,(R u65 Z226 65)⟩,⟨Z1057,(R Z4806 u106 106),Z1057,Z1057⟩,⟨Z2019,Z5955,Z2019,Z2019⟩,⟨(R u127 Z2840 127),(R (R Z6946 u24 24) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4125,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 Z1298 26),(R (R Z5176 u106 106) u124 124),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2219,(R Z6199 u82 82),Z2219,Z2219⟩,⟨Z3093,(R Z7177 u82 82),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z660 79),Z4338,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1494,(R Z5345 u106 106),Z1494,Z1494⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6547,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3261 127),(R (R Z7399 u24 24) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3618,(R (R Z7566 u24 24) u88 88),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4676,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u36 Z1831 36),(R Z5734 u106 106),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R Z2695 u124 124),(R (R Z6805 u24 24) u88 88),(R Z2695 u124 124),(R Z2695 u124 124)⟩⟩,⟨⟨(R u102 Z282 102),Z3861,(R Z7799 u104 104),(R u102 Z282 102)⟩,⟨Z1094,Z4879,Z1094,Z1094⟩,⟨(R Z2054 u38 38),Z6023,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z2886,(R Z7019 u104 104),Z2886,Z2886⟩⟩,⟨⟨(R u76 Z496 76),Z4168,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1343,Z5214,Z1343,Z1343⟩,⟨Z2248,(R (R Z6296 u24 24) u88 88),Z2248,Z2248⟩,⟨(R u127 Z3163 127),(R (R (R Z7212 u24 24) u82 82) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z705,Z4422,Z705,Z705⟩,⟨Z1528,(R Z5390 u106 106),Z1528,Z1528⟩,⟨(R Z2505 u104 104),(R Z6604 u104 104),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3320,(R (R Z7491 u24 24) u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3683,(R Z7617 u104 104),(R u65 Z66 65)⟩,⟨Z969,(R Z4714 u124 124),Z969,Z969⟩,⟨(R u102 Z1899 102),Z5823,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2738 113),Z6839,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3931,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1142,Z5060,Z1142,Z1142⟩,⟨(R Z2134 u106 106),Z6096,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2946 113),(R (R Z7085 u24 24) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4226 u106 106),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1392,Z5260,Z1392,Z1392⟩,⟨Z2326,(R (R (R Z6374 u24 24) u88 88) u104 104),Z2326,Z2326⟩,⟨(R u126 Z3220 126),(R Z7233 u82 82),(R u126 Z3220 126),(R u126 Z3220 126)⟩⟩,⟨⟨(R u15 Z727 15),Z4482,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5412,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2537 113),Z6668,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3399,(R (R Z7509 u24 24) u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z141,Z3746,Z7680,Z141⟩,⟨Z1016,Z4778,Z1016,Z1016⟩,⟨(R u102 Z1970 102),(R (R Z5850 u106 106) u124 124),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u126 Z2790 126),Z6882,(R u126 Z2790 126),(R u126 Z2790 126)⟩⟩,⟨⟨(R Z378 u24 24),Z4006,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1274,Z5098,Z1274,Z1274⟩,⟨Z2151,Z6148,Z2151,Z2151⟩,⟨(R u63 Z3031 63),Z7123,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u76 Z614 76),(R Z4286 u106 106),(R u76 Z614 76),(R u76 Z614 76)⟩,⟨(R u76 Z1437 76),Z5299,(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R (R Z2374 u38 38) u62 62),(R (R Z6399 u24 24) u88 88),(R (R Z2374 u38 38) u62 62),(R (R Z2374 u38 38) u62 62)⟩,⟨(R u63 Z3239 63),(R Z7285 u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4528 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5490 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2570 113),Z6735,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3495,(R (R Z7528 u24 24) u88 88),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3575,(R (R Z7553 u24 24) u88 88),(R u65 Z20 65)⟩,⟨(R u79 (R u76 Z789 76) 79),Z4636,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u36 Z1819 36),(R Z5680 u106 106),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u36 Z2655 36),(R (R Z6779 u24 24) u88 88),(R u36 Z2655 36),(R u36 Z2655 36)⟩⟩,⟨⟨(R u65 Z237 65),Z3823,(R Z7752 u104 104),(R u65 Z237 65)⟩,⟨Z1071,Z4827,Z1071,Z1071⟩,⟨(R Z2028 u104 104),(R (R Z5974 u24 24) u88 88),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2849 127),(R (R Z6950 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4130,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u26 Z1302 26),Z5193,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2230,(R Z6211 u82 82),Z2230,Z2230⟩,⟨Z3097,(R Z7192 u82 82),Z3097,Z3097⟩⟩,⟨⟨Z689,Z4346,Z689,Z689⟩,⟨Z1499,(R Z5350 u124 124),Z1499,Z1499⟩,⟨Z2465,Z6559,Z2465,Z2465⟩,⟨(R u63 Z3270 63),(R (R (R Z7404 u24 24) u88 88) u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3635,Z7573,(R u1 Z37 1)⟩,⟨Z922,Z4684,Z922,Z922⟩,⟨(R u36 Z1835 36),Z5739,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R (R Z2699 u100 100) u124 124),Z6810,(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩⟩,⟨⟨Z287,Z3866,Z7847,Z287⟩,⟨Z1110,(R Z4884 u106 106),Z1110,Z1110⟩,⟨Z2090,Z6044,Z2090,Z2090⟩,⟨(R (R Z2908 u88 88) u104 104),Z7029,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u15 Z531 15),Z4176,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1364,Z5219,Z1364,Z1364⟩,⟨(R u36 Z2256 36),(R (R Z6350 u24 24) u88 88),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R u126 Z3208 126),(R Z7216 u82 82),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z711,Z4440,Z711,Z711⟩,⟨(R u126 Z1536 126),(R Z5395 u124 124),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u113 Z2525 113),Z6619,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3326,(R (R Z7497 u24 24) u88 88),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3692,Z7638,(R u1 Z91 1)⟩,⟨Z974,Z4752,Z974,Z974⟩,⟨(R u102 Z1906 102),Z5832,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2745 113),Z6847,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3978,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1168,Z5067,Z1168,Z1168⟩,⟨Z2139,(R (R Z6116 u24 24) u88 88),Z2139,Z2139⟩,⟨(R u113 Z2955 113),(R (R Z7089 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u76 Z602 76),Z4242,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u26 Z1396 26),Z5264,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2342,(R (R Z6382 u24 24) u88 88),Z2342,Z2342⟩,⟨(R u126 Z3224 126),(R Z7243 u82 82),(R u126 Z3224 126),(R u126 Z3224 126)⟩⟩,⟨⟨(R u15 Z732 15),Z4490,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1628 u24 24),(R Z5447 u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2541,Z6683,Z2541,Z2541⟩,⟨Z3452,(R (R Z7513 u24 24) u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z173,Z3759,(R Z7690 u104 104),Z173⟩,⟨(R Z1020 u82 82),Z4784,(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z5858 u124 124),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u102 Z2795 102),Z6896,(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4022 u106 106),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1283 u90 90),Z5135,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2155,Z6164,Z2155,Z2155⟩,⟨(R u127 Z3061 127),Z7132,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z618,Z4296,Z618,Z618⟩,⟨Z1464,Z5307,Z1464,Z1464⟩,⟨(R u102 Z2383 102),Z6439,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3248 127),(R (R Z7308 u24 24) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4536,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5504 u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2597 49),Z6742,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3501,(R (R (R Z7532 u24 24) u88 88) u104 104),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3591,(R (R Z7558 u24 24) u88 88),(R u65 Z24 65)⟩,⟨(R u79 Z793 79),(R Z4652 u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u36 Z1823 36),(R Z5689 u106 106),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u36 Z2664 36),(R (R Z6796 u24 24) u88 88),(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨Z247,Z3830,Z7762,Z247⟩,⟨Z1076,Z4845,Z1076,Z1076⟩,⟨(R u36 Z2037 36),Z5996,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z2859,(R (R Z6954 u24 24) u88 88),Z2859,Z2859⟩⟩,⟨⟨Z455,Z4144,Z455,Z455⟩,⟨(R u26 Z1306 26),Z5200,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2238,(R Z6219 u82 82),Z2238,Z2238⟩,⟨(R u63 Z3138 63),(R (R (R Z7204 u24 24) u82 82) u88 88),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z693,Z4353,Z693,Z693⟩,⟨Z1503,Z5359,Z1503,Z1503⟩,⟨Z2478,(R Z6576 u104 104),Z2478,Z2478⟩,⟨(R u63 Z3274 63),(R (R Z7410 u24 24) u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3654,Z7582,(R u1 Z41 1)⟩,⟨Z950,Z4697,Z950,Z950⟩,⟨(R u36 Z1841 36),Z5747,(R u36 Z1841 36),(R u36 Z1841 36)⟩,⟨(R u49 Z2706 49),Z6815,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u102 Z292 102),Z3881,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R (R Z1123 u82 82) u88 88),Z4889,(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2108,Z6072,Z2108,Z2108⟩,⟨Z2912,(R (R Z7046 u82 82) u104 104),Z2912,Z2912⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4190,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1371,Z5243,Z1371,Z1371⟩,⟨Z2295,(R (R Z6359 u24 24) u88 88),Z2295,Z2295⟩,⟨(R u126 Z3212 126),(R Z7222 u82 82),(R u126 Z3212 126),(R u126 Z3212 126)⟩⟩,⟨⟨Z717,Z4452,Z717,Z717⟩,⟨(R u126 Z1546 126),(R Z5400 u106 106),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u113 Z2529 113),(R Z6636 u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3372,(R (R Z7501 u24 24) u88 88),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3704,Z7649,(R u65 Z116 65)⟩,⟨Z984,Z4764,Z984,Z984⟩,⟨(R u102 Z1956 102),(R Z5839 u106 106),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R Z2776 u38 38),Z6853,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u79 Z346 79),Z3986,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1177 u88 88),Z5077,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2143,Z6131,Z2143,Z2143⟩,⟨(R u26 Z2969 26),(R (R Z7093 u24 24) u88 88),(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨(R u76 Z606 76),Z4254,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1403,Z5286,Z1403,Z1403⟩,⟨Z2347,(R (R Z6388 u24 24) u88 88),Z2347,Z2347⟩,⟨(R u126 Z3228 126),(R Z7255 u82 82),(R u126 Z3228 126),(R u126 Z3228 126)⟩⟩,⟨⟨(R u15 Z739 15),Z4500,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1645,(R Z5457 u106 106),Z1645,Z1645⟩,⟨(R u49 Z2546 49),Z6703,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3460,(R (R Z7519 u24 24) u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3763,(R Z7715 u104 104),(R u76 Z181 76)⟩,⟨Z1025,Z4791,Z1025,Z1025⟩,⟨Z1978,(R Z5869 u124 124),Z1978,Z1978⟩,⟨Z2806,(R Z6907 u82 82),Z2806,Z2806⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4032,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u26 Z1290 26),(R Z5146 u124 124),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2191,(R Z6176 u82 82),Z2191,Z2191⟩,⟨Z3074,(R Z7155 u104 104),Z3074,Z3074⟩⟩,⟨⟨(R u79 Z645 79),Z4304,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1471,Z5315,Z1471,Z1471⟩,⟨(R u126 Z2390 126),Z6472,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R u127 Z3252 127),(R (R Z7315 u24 24) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4540,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1757 102),(R Z5606 u124 124),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2622 113),Z6747,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3517,(R (R Z7537 u24 24) u88 88),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3614,(R (R Z7562 u24 24) u88 88),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4660 u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u36 Z1827 36),Z5728,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2669,(R (R Z6801 u24 24) u88 88),Z2669,Z2669⟩⟩,⟨⟨(R Z272 u38 38),Z3854,(R Z7780 u104 104),(R Z272 u38 38)⟩,⟨Z1084,Z4856,Z1084,Z1084⟩,⟨(R u36 Z2047 36),Z6007,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R Z2882 u24 24),(R (R Z6958 u24 24) u88 88),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨Z477,Z4160,Z477,Z477⟩,⟨(R u26 Z1310 26),Z5204,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2243,(R Z6228 u82 82),Z2243,Z2243⟩,⟨(R u127 (R u126 Z3152 126) 127),(R (R (R (R Z7208 u24 24) u82 82) u88 88) u104 104),(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩,⟨⟨Z697,Z4358,Z697,Z697⟩,⟨(R u26 Z1511 26),Z5368,(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R Z2501 u104 104),Z6587,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u127 Z3298 127),Z7451,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3668,Z7587,(R u1 Z45 1)⟩,⟨Z964,(R Z4702 u124 124),Z964,Z964⟩,⟨(R Z1893 u38 38),(R Z5818 u106 106),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2727 113),Z6829,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3886,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1127 u82 82),Z4898,(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨Z2125,Z6083,Z2125,Z2125⟩,⟨(R u49 Z2927 49),(R (R Z7068 u24 24) u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z556 79),Z4204,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1382,(R Z5251 u106 106),Z1382,Z1382⟩,⟨Z2304,(R (R Z6366 u24 24) u88 88),Z2304,Z2304⟩,⟨(R u126 Z3216 126),(R Z7228 u82 82),(R u126 Z3216 126),(R u126 Z3216 126)⟩⟩,⟨⟨Z721,Z4460,Z721,Z721⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5405,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2533 113),Z6655,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3392,(R (R (R Z7505 u24 24) u88 88) u104 104),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3722,(R Z7668 u104 104),(R u65 Z127 65)⟩,⟨(R Z995 u24 24),Z4772,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u102 Z1960 102),(R Z5844 u106 106),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u126 Z2781 126),(R Z6866 u104 104),(R u126 Z2781 126),(R u126 Z2781 126)⟩⟩,⟨⟨(R Z374 u24 24),Z3998,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1235,Z5085,Z1235,Z1235⟩,⟨Z2147,Z6139,Z2147,Z2147⟩,⟨Z3018,(R Z7100 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z610 76),Z4270,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1412,(R Z5294 u106 106),Z1412,Z1412⟩,⟨Z2355,(R (R Z6394 u24 24) u88 88),Z2355,Z2355⟩,⟨(R u63 Z3234 63),(R Z7264 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4508 u124 124),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1656 u88 88),(R Z5481 u106 106),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2550 49),Z6722,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3488,(R (R (R Z7524 u24 24) u88 88) u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3773,(R Z7734 u104 104),(R u1 Z201 1)⟩,⟨Z1048,Z4796,Z1048,Z1048⟩,⟨Z2002,Z5915,Z2002,Z2002⟩,⟨(R u63 Z2815 63),(R (R Z6932 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4040,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u26 Z1294 26),(R Z5172 u106 106),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2212,(R Z6188 u82 82),Z2212,Z2212⟩,⟨Z3086,Z7166,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z656 79),Z4320,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1481,Z5323,Z1481,Z1481⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6523,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3257 127),Z7331,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4546 u124 124),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u36 Z1772 36),(R Z5641 u124 124),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u113 Z2633 113),(R Z6753 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3531,(R (R Z7543 u24 24) u88 88),Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3564,(R (R (R Z7550 u24 24) u88 88) u104 104),(R u1 Z12 1)⟩,⟨(R u79 Z786 79),Z4630,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1814 u100 100),Z5659,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2647,(R Z6763 u82 82),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z227 65),Z3814,(R Z7748 u104 104),(R u65 Z227 65)⟩,⟨Z1063,Z4809,Z1063,Z1063⟩,⟨(R Z2024 u104 104),Z5959,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2841 127),(R (R Z6947 u24 24) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4126,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1299 26),Z5183,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2223,(R Z6203 u82 82),Z2223,Z2223⟩,⟨Z3094,(R Z7187 u82 82),Z3094,Z3094⟩⟩,⟨⟨Z669,Z4340,Z669,Z669⟩,⟨Z1495,Z5347,Z1495,Z1495⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6548,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3263 127),(R (R Z7400 u24 24) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3619,Z7567,(R u65 Z34 65)⟩,⟨(R u26 Z875 26),Z4678,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u36 Z1832 36),(R Z5735 u106 106),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R Z2696 u100 100),Z6806,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u102 Z283 102),Z3862,(R Z7831 u104 104),(R u102 Z283 102)⟩,⟨Z1095,Z4880,Z1095,Z1095⟩,⟨Z2083,Z6024,Z2083,Z2083⟩,⟨Z2896,(R Z7020 u104 104),Z2896,Z2896⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4170,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1355,(R Z5215 u106 106),Z1355,Z1355⟩,⟨(R u36 Z2250 36),Z6311,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u127 Z3164 127),(R (R (R Z7213 u24 24) u82 82) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z708,Z4426,Z708,Z708⟩,⟨Z1529,Z5392,Z1529,Z1529⟩,⟨(R u49 Z2510 49),Z6608,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3321,(R (R Z7493 u24 24) u88 88),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3684,Z7624,(R u65 Z68 65)⟩,⟨Z970,(R Z4716 u124 124),Z970,Z970⟩,⟨(R u102 Z1900 102),Z5824,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2739 113),(R Z6841 u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3950,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1153 u24 24),Z5061,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2135,(R Z6103 u82 82),Z2135,Z2135⟩,⟨(R u113 Z2947 113),(R (R Z7086 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u76 Z599 76),(R Z4228 u106 106),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1393,(R Z5261 u106 106),Z1393,Z1393⟩,⟨Z2328,(R (R (R Z6375 u24 24) u88 88) u104 104),Z2328,Z2328⟩,⟨(R u126 Z3221 126),(R Z7235 u82 82),(R u126 Z3221 126),(R u126 Z3221 126)⟩⟩,⟨⟨(R u15 Z728 15),Z4484,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5413 u124 124),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2538 113),Z6672,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3415,(R (R Z7510 u24 24) u88 88),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3747,Z7681,(R u36 Z160 36)⟩,⟨(R (R Z1017 u82 82) u88 88),Z4780,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R (R u102 Z1971 102) u104 104),Z5853,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u102 Z2791 102),(R Z6884 u82 82),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R Z379 u24 24),Z4008,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1277,Z5099,Z1277,Z1277⟩,⟨Z2152,Z6151,Z2152,Z2152⟩,⟨(R u63 Z3037 63),Z7128,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u76 Z615 76),(R Z4288 u106 106),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R (R Z1442 u90 90) u124 124),Z5300,(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨(R u102 Z2376 102),Z6402,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u63 Z3241 63),(R Z7286 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4530,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5491 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2572 113),Z6738,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3496,(R (R Z7529 u24 24) u88 88),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3578,(R (R Z7554 u24 24) u88 88),(R u65 Z21 65)⟩,⟨(R u79 (R u76 Z790 76) 79),Z4638,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u36 Z1820 36),Z5682,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2658,(R (R Z6793 u24 24) u88 88),Z2658,Z2658⟩⟩,⟨⟨(R u65 Z238 65),Z3826,(R Z7753 u104 104),(R u65 Z238 65)⟩,⟨Z1072,Z4834,Z1072,Z1072⟩,⟨Z2029,(R (R Z5976 u24 24) u88 88),Z2029,Z2029⟩,⟨(R u127 Z2850 127),(R (R Z6951 u24 24) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4132,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1303 26),Z5195,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2231,(R Z6212 u82 82),Z2231,Z2231⟩,⟨Z3124,(R (R Z7195 u82 82) u104 104),Z3124,Z3124⟩⟩,⟨⟨Z690,Z4348,Z690,Z690⟩,⟨Z1500,Z5352,Z1500,Z1500⟩,⟨Z2475,Z6563,Z2475,Z2475⟩,⟨(R u63 Z3271 63),(R (R Z7406 u24 24) u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3637,Z7576,(R u1 Z38 1)⟩,⟨Z941,(R Z4688 u124 124),Z941,Z941⟩,⟨(R u36 Z1836 36),(R Z5741 u124 124),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2700,(R Z6811 u104 104),Z2700,Z2700⟩⟩,⟨⟨(R u102 Z288 102),Z3868,Z7852,(R u102 Z288 102)⟩,⟨Z1111,(R Z4885 u106 106),Z1111,Z1111⟩,⟨Z2095,(R (R Z6046 u24 24) u88 88),Z2095,Z2095⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R (R Z7039 u24 24) u82 82) u88 88),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4178,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1366,Z5236,Z1366,Z1366⟩,⟨(R u36 Z2259 36),(R (R Z6354 u24 24) u88 88),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R u126 Z3209 126),(R Z7217 u82 82),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z714,(R Z4444 u106 106),Z714,Z714⟩,⟨Z1540,(R Z5397 u106 106),Z1540,Z1540⟩,⟨(R u113 Z2526 113),Z6624,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3327,(R (R Z7498 u24 24) u88 88),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3697,Z7642,(R u1 Z92 1)⟩,⟨Z978,Z4753,Z978,Z978⟩,⟨(R u102 Z1907 102),(R Z5833 u124 124),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨Z2750,(R Z6849 u104 104),Z2750,Z2750⟩⟩,⟨⟨(R u79 Z341 79),Z3980,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1171,Z5070,Z1171,Z1171⟩,⟨Z2140,Z6118,Z2140,Z2140⟩,⟨(R u113 Z2956 113),(R (R Z7090 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u76 Z603 76),Z4244,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u26 Z1398 26),Z5265,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2343,(R (R Z6383 u24 24) u88 88),Z2343,Z2343⟩,⟨(R u126 Z3225 126),(R Z7245 u82 82),(R u126 Z3225 126),(R u126 Z3225 126)⟩⟩,⟨⟨(R u15 Z734 15),Z4494,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1629,Z5450,Z1629,Z1629⟩,⟨(R u49 Z2542 49),Z6684,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3455,(R (R (R Z7515 u24 24) u88 88) u104 104),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3760,Z7694,(R u76 Z175 76)⟩,⟨(R Z1021 u88 88),Z4786,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u102 Z1975 102),Z5863,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u126 (R u102 Z2796 102) 126),Z6900,(R u126 (R u102 Z2796 102) 126),(R u126 (R u102 Z2796 102) 126)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4024 u106 106),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R Z1285 u90 90),(R Z5141 u106 106),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2156,Z6166,Z2156,Z2156⟩,⟨(R u127 Z3062 127),(R Z7138 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4298,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1465,(R Z5308 u124 124),Z1465,Z1465⟩,⟨(R u126 Z2384 126),Z6442,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u127 Z3249 127),(R (R Z7309 u24 24) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4537,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5506 u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2598 49),Z6743,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3506,(R (R Z7534 u24 24) u88 88),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3593,(R (R Z7559 u24 24) u88 88),(R u65 Z25 65)⟩,⟨(R u79 Z794 79),(R Z4654 u106 106),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u36 Z1824 36),(R Z5703 u124 124),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2665,(R (R Z6797 u24 24) u88 88),Z2665,Z2665⟩⟩,⟨⟨Z258,Z3831,Z7767,Z258⟩,⟨Z1081,(R Z4852 u106 106),Z1081,Z1081⟩,⟨Z2038,Z5999,Z2038,Z2038⟩,⟨Z2862,(R (R Z6955 u24 24) u88 88),Z2862,Z2862⟩⟩,⟨⟨Z459,Z4146,Z459,Z459⟩,⟨(R u26 Z1307 26),(R Z5201 u106 106),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2240,(R Z6220 u82 82),Z2240,Z2240⟩,⟨(R u63 Z3139 63),(R (R (R Z7205 u24 24) u82 82) u88 88),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z694,Z4354,Z694,Z694⟩,⟨(R u26 Z1505 26),Z5360,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨Z2479,Z6579,Z2479,Z2479⟩,⟨(R u127 (R u126 Z3292 126) 127),Z7411,(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3661,Z7583,(R u1 Z42 1)⟩,⟨Z951,Z4698,Z951,Z951⟩,⟨Z1871,(R Z5748 u124 124),Z1871,Z1871⟩,⟨(R u49 Z2707 49),Z6816,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u102 Z293 102),Z3883,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R (R Z1124 u82 82) u88 88),Z4890,(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2109,(R Z6076 u104 104),Z2109,Z2109⟩,⟨(R u49 Z2920 49),(R Z7048 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z550 79),Z4192,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1375,Z5244,Z1375,Z1375⟩,⟨Z2300,(R (R Z6362 u24 24) u88 88),Z2300,Z2300⟩,⟨(R u126 Z3213 126),(R Z7224 u82 82),(R u126 Z3213 126),(R u126 Z3213 126)⟩⟩,⟨⟨Z718,Z4454,Z718,Z718⟩,⟨(R Z1547 u90 90),(R (R Z5401 u106 106) u124 124),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u113 Z2530 113),(R Z6642 u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3375,(R (R Z7502 u24 24) u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3708,Z7651,(R u65 Z117 65)⟩,⟨Z985,Z4765,Z985,Z985⟩,⟨(R u102 Z1957 102),(R Z5840 u106 106),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R Z2777 u38 38) u62 62),Z6855,(R (R Z2777 u38 38) u62 62),(R (R Z2777 u38 38) u62 62)⟩⟩,⟨⟨Z349,Z3988,Z349,Z349⟩,⟨(R Z1179 u88 88),Z5080,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2144,Z6132,Z2144,Z2144⟩,⟨(R u26 Z2981 26),(R (R Z7094 u24 24) u88 88),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u76 Z607 76),Z4262,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u26 Z1405 26),Z5288,(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨Z2348,(R (R Z6389 u24 24) u88 88),Z2348,Z2348⟩,⟨(R u126 Z3229 126),(R Z7256 u82 82),(R u126 Z3229 126),(R u126 Z3229 126)⟩⟩,⟨⟨(R u15 Z741 15),Z4502,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1653 u88 88),Z5460,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2547 49),Z6713,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3464,(R (R Z7520 u24 24) u88 88),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3764,Z7723,(R u76 Z184 76)⟩,⟨Z1037,(R Z4792 u106 106),Z1037,Z1037⟩,⟨Z1980,Z5883,Z1980,Z1980⟩,⟨(R u63 Z2808 63),(R (R Z6910 u82 82) u104 104),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4034,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u26 Z1291 26),(R Z5165 u106 106),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2192,(R (R (R Z6178 u24 24) u82 82) u88 88),Z2192,Z2192⟩,⟨Z3080,(R Z7157 u104 104),Z3080,Z3080⟩⟩,⟨⟨(R u79 Z646 79),(R Z4306 u124 124),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1478,Z5316,Z1478,Z1478⟩,⟨(R u126 (R u102 Z2394 102) 126),Z6483,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨(R u127 Z3253 127),(R (R Z7316 u24 24) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z758,Z4542,Z758,Z758⟩,⟨(R (R Z1762 u100 100) u106 106),Z5628,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u113 Z2623 113),(R (R (R Z6750 u24 24) u82 82) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3521,(R (R Z7538 u24 24) u88 88),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3615,(R (R Z7563 u24 24) u88 88),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4662 u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u36 Z1828 36),(R Z5730 u124 124),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2680,(R (R Z6802 u24 24) u88 88),Z2680,Z2680⟩⟩,⟨⟨Z275,Z3858,(R Z7781 u104 104),Z275⟩,⟨Z1085,(R Z4857 u124 124),Z1085,Z1085⟩,⟨(R u36 Z2048 36),Z6011,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R Z2883 u24 24),Z6987,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u26 Z478 26),(R Z4162 u106 106),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u26 Z1311 26),Z5205,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u36 Z2244 36),(R Z6232 u82 82),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u127 (R u126 Z3153 126) 127),(R (R (R Z7209 u24 24) u82 82) u88 88),(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨Z702,Z4360,Z702,Z702⟩,⟨(R u26 Z1512 26),Z5369,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R Z2502 u104 104),Z6591,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u127 Z3299 127),(R Z7472 u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3670,Z7600,(R u65 Z62 65)⟩,⟨Z965,(R Z4704 u124 124),Z965,Z965⟩,⟨(R Z1894 u38 38),(R Z5819 u106 106),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2731 113),(R Z6832 u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3895,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1128 u82 82) u88 88),(R Z4899 u124 124),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨(R Z2130 u106 106),Z6084,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u49 Z2932 49),(R (R Z7082 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z557 79),Z4206,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1388,Z5252,Z1388,Z1388⟩,⟨Z2312,(R (R Z6368 u24 24) u88 88),Z2312,Z2312⟩,⟨(R u126 Z3217 126),(R Z7229 u82 82),(R u126 Z3217 126),(R u126 Z3217 126)⟩⟩,⟨⟨Z722,(R Z4462 u124 124),Z722,Z722⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5406 u124 124),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2534 113),Z6656,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3393,(R (R Z7506 u24 24) u88 88),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3733,(R Z7670 u104 104),(R u65 Z128 65)⟩,⟨Z1004,Z4773,Z1004,Z1004⟩,⟨(R u102 Z1967 102),(R (R Z5845 u106 106) u124 124),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u102 Z2782 102),(R Z6867 u104 104),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨Z375,Z4000,Z375,Z375⟩,⟨(R u26 Z1236 26),(R Z5086 u124 124),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2148,Z6140,Z2148,Z2148⟩,⟨(R u63 Z3023 63),Z7102,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u76 Z611 76),Z4272,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1425,(R Z5295 u106 106),Z1425,Z1425⟩,⟨Z2361,(R (R Z6395 u24 24) u88 88),Z2361,Z2361⟩,⟨(R u63 Z3235 63),(R (R Z7276 u82 82) u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4522,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1657 u88 88),Z5484,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2551 49),(R Z6731 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3489,(R (R Z7525 u24 24) u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3774,Z7736,(R u1 Z213 1)⟩,⟨Z1051,(R Z4797 u124 124),Z1051,Z1051⟩,⟨Z2003,Z5931,Z2003,Z2003⟩,⟨(R u63 Z2826 63),Z6935,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4042 u124 124),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u26 Z1295 26),(R Z5173 u106 106),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2214,(R Z6191 u82 82),Z2214,Z2214⟩,⟨Z3087,Z7171,Z3087,Z3087⟩⟩,⟨⟨(R u79 Z657 79),Z4322,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1482,(R Z5325 u124 124),Z1482,Z1482⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6535,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3258 127),(R Z7346 u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4548 u124 124),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1808,Z5643,Z1808,Z1808⟩,⟨(R u113 Z2634 113),(R Z6755 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3536,(R (R (R Z7546 u24 24) u88 88) u104 104),Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3566,(R (R (R Z7551 u24 24) u88 88) u104 104),(R u1 Z18 1)⟩,⟨(R u79 Z787 79),Z4632,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1815 u100 100),Z5660,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2652,(R (R Z6765 u24 24) u88 88),Z2652,Z2652⟩⟩,⟨⟨(R u65 Z232 65),Z3816,(R Z7749 u104 104),(R u65 Z232 65)⟩,⟨Z1065,Z4810,Z1065,Z1065⟩,⟨(R Z2025 u104 104),Z5960,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2846 127),(R (R Z6948 u24 24) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4127,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u26 Z1300 26),Z5187,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2224,(R Z6204 u82 82),Z2224,Z2224⟩,⟨Z3095,(R (R (R Z7188 u24 24) u82 82) u88 88),Z3095,Z3095⟩⟩,⟨⟨Z671,(R Z4342 u106 106),Z671,Z671⟩,⟨Z1496,Z5348,Z1496,Z1496⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6551,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3264,(R (R Z7401 u24 24) u88 88),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z35,Z3620,Z7568,Z35⟩,⟨Z887,Z4680,Z887,Z887⟩,⟨(R u36 Z1833 36),(R (R Z5736 u106 106) u124 124),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R (R Z2697 u100 100) u124 124),Z6808,(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩⟩,⟨⟨Z285,Z3863,Z7836,Z285⟩,⟨Z1096,(R Z4881 u124 124),Z1096,Z1096⟩,⟨Z2084,Z6031,Z2084,Z2084⟩,⟨(R Z2906 u104 104),(R Z7021 u104 104),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z512,Z4172,Z512,Z512⟩,⟨Z1356,Z5216,Z1356,Z1356⟩,⟨(R u36 Z2253 36),Z6339,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R u127 Z3165 127),(R (R (R Z7214 u24 24) u82 82) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z709,Z4428,Z709,Z709⟩,⟨(R u126 Z1530 126),Z5393,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u49 Z2514 49),Z6611,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3324,(R (R (R Z7494 u24 24) u88 88) u104 104),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3686,Z7626,(R u65 Z70 65)⟩,⟨Z972,(R Z4722 u124 124),Z972,Z972⟩,⟨(R u102 Z1901 102),Z5828,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2743 113),Z6843,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3954,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1154 u24 24),Z5062,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2137,(R Z6104 u82 82),Z2137,Z2137⟩,⟨(R u113 Z2952 113),(R (R Z7087 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u76 Z600 76),Z4230,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1394,Z5262,Z1394,Z1394⟩,⟨Z2330,(R (R (R Z6376 u24 24) u88 88) u104 104),Z2330,Z2330⟩,⟨(R u126 Z3222 126),(R Z7236 u82 82),(R u126 Z3222 126),(R u126 Z3222 126)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4486 u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1606,(R Z5415 u124 124),Z1606,Z1606⟩,⟨(R u113 Z2539 113),Z6675,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3418,(R (R Z7511 u24 24) u88 88),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3756,Z7684,(R Z162 u12 12)⟩,⟨(R (R Z1018 u82 82) u88 88),Z4781,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R (R u102 Z1972 102) u104 104),Z5854,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u126 (R u102 Z2793 102) 126),(R (R Z6887 u24 24) u88 88),(R u126 (R u102 Z2793 102) 126),(R u126 (R u102 Z2793 102) 126)⟩⟩,⟨⟨Z380,Z4018,Z380,Z380⟩,⟨Z1280,(R Z5100 u124 124),Z1280,Z1280⟩,⟨Z2153,Z6159,Z2153,Z2153⟩,⟨(R u127 Z3056 127),(R Z7130 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u76 Z616 76),Z4290,(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1447,(R Z5301 u124 124),Z1447,Z1447⟩,⟨(R u126 Z2377 126),Z6411,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u63 Z3242 63),(R Z7291 u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4532,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5492 u106 106) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2573 113),Z6740,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3498,(R (R Z7530 u24 24) u88 88),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3579,(R (R Z7556 u24 24) u88 88),(R u65 Z22 65)⟩,⟨(R u79 (R u76 Z791 76) 79),Z4640,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u36 Z1821 36),Z5683,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2660,(R (R Z6794 u24 24) u88 88),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z239 65),Z3828,Z7754,(R u65 Z239 65)⟩,⟨Z1074,(R Z4836 u124 124),Z1074,Z1074⟩,⟨(R u36 Z2035 36),Z5991,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u127 Z2852 127),(R (R (R Z6952 u24 24) u88 88) u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4140,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u26 Z1304 26),Z5196,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2236,(R Z6215 u82 82),Z2236,Z2236⟩,⟨(R u63 Z3136 63),(R (R (R Z7202 u24 24) u82 82) u88 88),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z691,Z4350,Z691,Z691⟩,⟨(R u26 Z1501 26),(R Z5356 u106 106),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨Z2476,Z6568,Z2476,Z2476⟩,⟨(R u63 Z3272 63),(R (R Z7408 u24 24) u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3639,Z7577,(R u1 Z39 1)⟩,⟨Z948,Z4694,Z948,Z948⟩,⟨(R u36 Z1837 36),Z5743,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u49 Z2701 49),Z6812,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u102 Z289 102),Z3875,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1112,(R Z4886 u106 106),Z1112,Z1112⟩,⟨Z2104,(R (R Z6048 u24 24) u88 88),Z2104,Z2104⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z7040 u82 82),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4180,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1369,(R Z5240 u106 106),Z1369,Z1369⟩,⟨(R u76 Z2275 76),(R (R Z6356 u24 24) u88 88),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u126 Z3210 126),(R Z7218 u82 82),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨Z715,Z4446,Z715,Z715⟩,⟨(R u126 Z1541 126),(R Z5398 u106 106),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u113 Z2527 113),Z6628,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3328,(R (R Z7499 u24 24) u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3701,(R Z7645 u104 104),(R u1 Z102 1)⟩,⟨Z979,Z4757,Z979,Z979⟩,⟨Z1923,(R Z5835 u124 124),Z1923,Z1923⟩,⟨Z2753,Z6851,Z2753,Z2753⟩⟩,⟨⟨(R u79 Z343 79),Z3982,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1174,(R Z5071 u124 124),Z1174,Z1174⟩,⟨Z2141,Z6122,Z2141,Z2141⟩,⟨(R u113 Z2958 113),(R (R Z7091 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u76 Z604 76),(R Z4246 u124 124),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1399,(R Z5266 u124 124),Z1399,Z1399⟩,⟨Z2344,(R (R Z6384 u24 24) u88 88),Z2344,Z2344⟩,⟨(R u126 Z3226 126),(R Z7246 u82 82),(R u126 Z3226 126),(R u126 Z3226 126)⟩⟩,⟨⟨(R u15 Z735 15),Z4496,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1630 u24 24),Z5451,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2544 49),Z6688,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3456,(R (R Z7517 u24 24) u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3761,Z7696,(R u76 Z178 76)⟩,⟨(R (R Z1022 u82 82) u88 88),Z4787,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R (R u102 Z1976 102) u104 104),(R Z5864 u124 124),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u126 Z2797 126),(R (R (R Z6903 u24 24) u82 82) u88 88),(R u126 Z2797 126),(R u126 Z2797 126)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4028,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R Z1286 u90 90),Z5144,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2162,Z6168,Z2162,Z2162⟩,⟨(R u127 Z3063 127),Z7140,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4300,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1468,(R Z5310 u124 124),Z1468,Z1468⟩,⟨(R u126 (R u102 Z2388 102) 126),Z6455,(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨(R u127 Z3250 127),(R (R Z7310 u24 24) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4538,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1712,(R Z5601 u106 106),Z1712,Z1712⟩,⟨(R u49 Z2609 49),Z6744,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3510,(R (R Z7535 u24 24) u88 88),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3595,(R (R Z7560 u24 24) u88 88),(R u65 Z26 65)⟩,⟨Z811,(R Z4656 u106 106),Z811,Z811⟩,⟨(R u36 Z1825 36),(R Z5725 u106 106),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u36 Z2666 36),(R (R Z6798 u24 24) u88 88),(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨Z261,Z3832,(R Z7777 u104 104),Z261⟩,⟨Z1082,Z4854,Z1082,Z1082⟩,⟨Z2039,Z6000,Z2039,Z2039⟩,⟨Z2871,(R (R Z6956 u24 24) u88 88),Z2871,Z2871⟩⟩,⟨⟨(R u26 Z465 26),Z4148,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R u26 Z1308 26),Z5202,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2241,(R Z6223 u82 82),Z2241,Z2241⟩,⟨(R u63 Z3140 63),(R (R (R Z7206 u24 24) u82 82) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z695,Z4355,Z695,Z695⟩,⟨(R u26 Z1506 26),Z5365,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2492,Z6583,Z2492,Z2492⟩,⟨(R u127 (R u126 Z3293 126) 127),(R Z7437 u104 104),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3665,Z7584,(R u1 Z43 1)⟩,⟨Z961,Z4699,Z961,Z961⟩,⟨Z1886,(R Z5750 u124 124),Z1886,Z1886⟩,⟨(R u49 Z2718 49),Z6817,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨Z294,Z3884,Z294,Z294⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z4892 u124 124),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2121,Z6079,Z2121,Z2121⟩,⟨(R u49 Z2921 49),(R Z7050 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z551 79),Z4194,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1376,(R Z5245 u124 124),Z1376,Z1376⟩,⟨Z2301,(R (R Z6363 u24 24) u88 88),Z2301,Z2301⟩,⟨(R u126 Z3214 126),(R Z7226 u82 82),(R u126 Z3214 126),(R u126 Z3214 126)⟩⟩,⟨⟨Z719,Z4456,Z719,Z719⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5403,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2531 113),(R Z6648 u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3378,(R (R Z7503 u24 24) u88 88),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3718,Z7655,(R u65 Z118 65)⟩,⟨Z986,Z4768,Z986,Z986⟩,⟨(R u102 Z1958 102),(R (R Z5841 u106 106) u124 124),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R (R Z2778 u38 38) u62 62),(R Z6863 u104 104),(R (R Z2778 u38 38) u62 62),(R (R Z2778 u38 38) u62 62)⟩⟩,⟨⟨Z353,Z3990,Z353,Z353⟩,⟨(R Z1180 u88 88),(R Z5081 u106 106),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2145,Z6135,Z2145,Z2145⟩,⟨(R Z2986 u62 62),Z7096,(R Z2986 u62 62),(R Z2986 u62 62)⟩⟩,⟨⟨(R u76 Z608 76),Z4266,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u26 Z1407 26),Z5289,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2349,(R (R Z6390 u24 24) u88 88),Z2349,Z2349⟩,⟨(R u63 Z3232 63),(R Z7260 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4504,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1654 u88 88),Z5461,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2548 49),(R Z6714 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3465,(R (R Z7521 u24 24) u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3765,Z7725,(R Z190 u100 100)⟩,⟨Z1038,Z4794,Z1038,Z1038⟩,⟨Z1990,Z5903,Z1990,Z1990⟩,⟨(R u63 Z2811 63),(R Z6912 u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z406,Z4036,Z406,Z406⟩,⟨(R u26 Z1292 26),Z5167,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2197,(R (R (R Z6180 u24 24) u82 82) u88 88),Z2197,Z2197⟩,⟨Z3083,Z7158,Z3083,Z3083⟩⟩,⟨⟨(R u79 Z647 79),(R Z4308 u124 124),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1479,(R Z5320 u106 106),Z1479,Z1479⟩,⟨Z2401,Z6495,Z2401,Z2401⟩,⟨(R u127 Z3254 127),(R (R Z7317 u24 24) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4544,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1765,(R Z5634 u106 106),Z1765,Z1765⟩,⟨(R u113 Z2624 113),(R Z6751 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3524,(R (R (R Z7539 u24 24) u88 88) u104 104),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3616,(R (R Z7564 u24 24) u88 88),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4664 u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u36 Z1829 36),(R Z5732 u106 106),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2686,(R (R Z6803 u24 24) u88 88),Z2686,Z2686⟩⟩,⟨⟨Z276,Z3859,Z7790,Z276⟩,⟨Z1086,(R Z4876 u106 106),Z1086,Z1086⟩,⟨(R u36 Z2049 36),Z6015,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R Z2884 u24 24),Z6990,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R Z481 u12 12),(R Z4164 u106 106),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u26 Z1314 26),(R Z5206 u124 124),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2245,(R (R Z6238 u24 24) u88 88),Z2245,Z2245⟩,⟨(R u127 (R u126 Z3154 126) 127),(R (R (R Z7210 u24 24) u82 82) u88 88),(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨Z703,(R Z4362 u124 124),Z703,Z703⟩,⟨Z1514,Z5370,Z1514,Z1514⟩,⟨Z2503,Z6595,Z2503,Z2503⟩,⟨(R u127 Z3300 127),(R (R Z7489 u24 24) u88 88),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3680,Z7602,(R u65 Z63 65)⟩,⟨Z966,Z4710,Z966,Z966⟩,⟨(R Z1896 u38 38),(R Z5820 u106 106),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2732 113),Z6834,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3910,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1129,(R Z4901 u124 124),Z1129,Z1129⟩,⟨(R Z2131 u106 106),Z6087,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2940 113),(R (R Z7083 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u76 Z593 76),Z4210,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1389,Z5254,Z1389,Z1389⟩,⟨Z2318,(R (R Z6370 u24 24) u88 88),Z2318,Z2318⟩,⟨(R u126 Z3218 126),(R (R Z7231 u82 82) u104 104),(R u126 Z3218 126),(R u126 Z3218 126)⟩⟩,⟨⟨Z723,Z4470,Z723,Z723⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5408,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2535 113),Z6663,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3395,(R (R Z7507 u24 24) u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3735,(R Z7672 u104 104),(R u65 Z129 65)⟩,⟨Z1005,Z4776,Z1005,Z1005⟩,⟨(R u102 Z1968 102),(R Z5847 u106 106),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u126 (R u102 Z2787 102) 126),(R Z6868 u104 104),(R u126 (R u102 Z2787 102) 126),(R u126 (R u102 Z2787 102) 126)⟩⟩,⟨⟨(R Z376 u24 24),Z4002,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R u26 Z1242 26),Z5091,(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2149,(R Z6144 u104 104),Z2149,Z2149⟩,⟨(R u63 Z3024 63),Z7104,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u76 Z612 76),Z4282,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R u76 Z1426 76),(R (R Z5296 u106 106) u124 124),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R Z2369 u38 38) u62 62),(R (R Z6396 u24 24) u88 88),(R (R Z2369 u38 38) u62 62),(R (R Z2369 u38 38) u62 62)⟩,⟨(R u63 Z3237 63),(R (R Z7277 u82 82) u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4524,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1659,(R Z5486 u124 124),Z1659,Z1659⟩,⟨(R u113 Z2568 113),Z6733,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3491,(R (R Z7526 u24 24) u88 88),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3794,Z7737,(R u65 Z221 65)⟩,⟨Z1052,Z4801,Z1052,Z1052⟩,⟨Z2015,Z5935,Z2015,Z2015⟩,⟨(R u127 Z2834 127),Z6936,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4044 u124 124),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u26 Z1296 26),(R Z5174 u106 106),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2217,(R Z6195 u82 82),Z2217,Z2217⟩,⟨Z3091,(R (R (R Z7174 u24 24) u82 82) u88 88),Z3091,Z3091⟩⟩,⟨⟨(R u79 Z658 79),Z4326,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1490,Z5341,Z1490,Z1490⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6539,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3259 127),Z7350,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4622 u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1809,(R Z5648 u124 124),Z1809,Z1809⟩,⟨(R u113 Z2635 113),(R (R Z6757 u82 82) u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3538,(R (R (R Z7547 u24 24) u88 88) u104 104),Z3538,Z3538⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3572,(R (R Z7552 u24 24) u88 88),(R u65 Z19 65)⟩,⟨(R u79 Z788 79),Z4634,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1817,(R Z5661 u124 124),Z1817,Z1817⟩,⟨Z2654,Z6768,Z2654,Z2654⟩⟩,⟨⟨(R u65 Z233 65),Z3817,(R Z7751 u104 104),(R u65 Z233 65)⟩,⟨Z1070,(R Z4811 u124 124),Z1070,Z1070⟩,⟨(R Z2027 u104 104),(R Z5963 u82 82),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2847 127),(R (R Z6949 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4128,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1301 26),(R Z5190 u124 124),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2229,(R (R Z6208 u82 82) u104 104),Z2229,Z2229⟩,⟨Z3096,(R Z7191 u82 82),Z3096,Z3096⟩⟩,⟨⟨Z688,(R Z4344 u106 106),Z688,Z688⟩,⟨Z1497,Z5349,Z1497,Z1497⟩,⟨Z2454,Z6553,Z2454,Z2454⟩,⟨(R u63 Z3269 63),(R (R Z7402 u24 24) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3632,(R Z7571 u104 104),(R u1 Z36 1)⟩,⟨Z917,Z4682,Z917,Z917⟩,⟨(R u36 Z1834 36),Z5738,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R (R Z2698 u100 100) u124 124),Z6809,(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩⟩,⟨⟨(R u102 Z286 102),Z3864,Z7845,(R u102 Z286 102)⟩,⟨(R Z1100 u24 24),(R Z4883 u106 106),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2089,(R Z6036 u82 82),Z2089,Z2089⟩,⟨(R Z2907 u88 88),Z7027,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u15 Z524 15),Z4174,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1361,Z5217,Z1361,Z1361⟩,⟨Z2254,Z6344,Z2254,Z2254⟩,⟨(R u127 Z3166 127),(R Z7215 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z710,Z4438,Z710,Z710⟩,⟨(R u126 Z1535 126),Z5394,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u49 Z2524 49),Z6612,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3325,(R (R Z7496 u24 24) u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3688,Z7631,(R Z87 u82 82)⟩,⟨Z973,(R Z4724 u124 124),Z973,Z973⟩,⟨(R u102 Z1905 102),(R Z5830 u124 124),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2744 113),Z6845,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z335 79),(R Z3966 u124 124),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1167,(R Z5066 u106 106),Z1167,Z1167⟩,⟨Z2138,(R (R Z6114 u24 24) u88 88),Z2138,Z2138⟩,⟨(R u113 Z2953 113),(R (R (R Z7088 u24 24) u88 88) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u76 Z601 76),Z4238,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u26 Z1395 26),Z5263,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2339,(R (R Z6380 u24 24) u88 88),Z2339,Z2339⟩,⟨(R u126 Z3223 126),(R Z7237 u82 82),(R u126 Z3223 126),(R u126 Z3223 126)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4488 u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1627 u24 24),Z5443,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2540 113),Z6679,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3451,(R (R Z7512 u24 24) u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3758,Z7688,(R u76 Z172 76)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z4782 u124 124),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R (R u102 Z1973 102) u104 104),Z5857,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u126 Z2794 126),Z6888,(R u126 Z2794 126),(R u126 Z2794 126)⟩⟩,⟨⟨Z390,Z4020,Z390,Z390⟩,⟨(R Z1282 u90 90),(R Z5131 u106 106),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2154,Z6162,Z2154,Z2154⟩,⟨(R u127 Z3057 127),Z7131,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u76 Z617 76),Z4294,(R u76 Z617 76),(R u76 Z617 76)⟩,⟨Z1452,Z5304,Z1452,Z1452⟩,⟨(R u126 (R u102 Z2382 102) 126),Z6420,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨(R u63 Z3247 63),(R (R Z7307 u24 24) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4534,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5503,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2575 113),(R Z6741 u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3500,(R (R Z7531 u24 24) u88 88),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3589,(R (R Z7557 u24 24) u88 88),(R u65 Z23 65)⟩,⟨(R u79 Z792 79),(R Z4644 u124 124),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u36 Z1822 36),(R Z5685 u124 124),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u36 Z2661 36),(R (R Z6795 u24 24) u88 88),(R u36 Z2661 36),(R u36 Z2661 36)⟩⟩,⟨⟨Z244,Z3829,Z7755,Z244⟩,⟨Z1075,(R Z4842 u106 106),Z1075,Z1075⟩,⟨(R u36 Z2036 36),Z5995,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2855,(R (R Z6953 u24 24) u88 88),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z452 65),Z4142,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u26 Z1305 26),Z5197,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2237,(R Z6216 u82 82),Z2237,Z2237⟩,⟨(R u63 Z3137 63),(R (R (R Z7203 u24 24) u82 82) u88 88),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z692,Z4352,Z692,Z692⟩,⟨Z1502,Z5358,Z1502,Z1502⟩,⟨Z2477,Z6572,Z2477,Z2477⟩,⟨(R u63 Z3273 63),(R (R Z7409 u24 24) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3641,(R Z7581 u104 104),(R u1 Z40 1)⟩,⟨Z949,Z4696,Z949,Z949⟩,⟨(R u36 Z1838 36),(R Z5745 u124 124),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u49 Z2705 49),Z6813,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u102 Z291 102),Z3880,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1122,(R (R Z4887 u106 106) u124 124),Z1122,Z1122⟩,⟨Z2107,Z6063,Z2107,Z2107⟩,⟨(R (R Z2911 u88 88) u104 104),(R Z7044 u82 82),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4184 u124 124),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1370,Z5241,Z1370,Z1370⟩,⟨(R (R (R Z2289 u100 100) u106 106) u124 124),(R (R Z6358 u24 24) u88 88),(R (R (R Z2289 u100 100) u106 106) u124 124),(R (R (R Z2289 u100 100) u106 106) u124 124)⟩,⟨(R u126 Z3211 126),(R (R Z7220 u82 82) u104 104),(R u126 Z3211 126),(R u126 Z3211 126)⟩⟩,⟨⟨Z716,Z4450,Z716,Z716⟩,⟨(R u126 Z1542 126),(R Z5399 u106 106),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u113 Z2528 113),(R Z6632 u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3357,(R (R Z7500 u24 24) u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3703,Z7647,(R u65 Z115 65)⟩,⟨Z980,(R Z4761 u106 106),Z980,Z980⟩,⟨(R u102 Z1955 102),(R Z5838 u106 106),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R (R Z2774 u38 38) u62 62),Z6852,(R (R Z2774 u38 38) u62 62),(R (R Z2774 u38 38) u62 62)⟩⟩,⟨⟨(R u79 Z344 79),Z3984,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1176 u88 88),Z5075,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2142,Z6127,Z2142,Z2142⟩,⟨Z2965,(R (R Z7092 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u76 Z605 76),(R Z4248 u124 124),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1401,(R Z5285 u106 106),Z1401,Z1401⟩,⟨Z2345,(R (R Z6386 u24 24) u88 88),Z2345,Z2345⟩,⟨(R u126 Z3227 126),(R Z7247 u82 82),(R u126 Z3227 126),(R u126 Z3227 126)⟩⟩,⟨⟨(R u15 Z737 15),Z4498,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1631 u24 24),(R Z5452 u124 124),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2545 49),Z6691,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3458,(R (R Z7518 u24 24) u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z179,Z3762,Z7702,Z179⟩,⟨Z1023,Z4788,Z1023,Z1023⟩,⟨Z1977,(R Z5866 u124 124),Z1977,Z1977⟩,⟨(R u126 (R u102 Z2799 102) 126),(R Z6906 u82 82),(R u126 (R u102 Z2799 102) 126),(R u126 (R u102 Z2799 102) 126)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4030,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u26 Z1289 26),Z5145,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2189,(R Z6175 u82 82),Z2189,Z2189⟩,⟨(R Z3068 u124 124),Z7144,(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u15 Z634 15),Z4302,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1470,Z5314,Z1470,Z1470⟩,⟨(R u102 Z2389 102),Z6471,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3251 127),(R (R (R Z7313 u24 24) u88 88) u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4539,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1737 u38 38),Z5604,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2621 113),Z6746,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3512,(R (R Z7536 u24 24) u88 88),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3613,(R (R Z7561 u24 24) u88 88),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4658 u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u36 Z1826 36),Z5727,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u36 Z2667 36),(R (R (R Z6799 u24 24) u88 88) u104 104),(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R Z270 u38 38),Z3847,(R Z7779 u104 104),(R Z270 u38 38)⟩,⟨Z1083,Z4855,Z1083,Z1083⟩,⟨Z2040,(R Z6004 u104 104),Z2040,Z2040⟩,⟨Z2880,(R (R Z6957 u24 24) u88 88),Z2880,Z2880⟩⟩,⟨⟨(R u26 Z476 26),Z4158,(R u26 Z476 26),(R u26 Z476 26)⟩,⟨(R u26 Z1309 26),Z5203,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2242,(R Z6227 u82 82),Z2242,Z2242⟩,⟨(R u127 (R u126 Z3151 126) 127),(R (R (R Z7207 u24 24) u82 82) u88 88),(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨Z696,Z4356,Z696,Z696⟩,⟨Z1508,(R Z5366 u106 106),Z1508,Z1508⟩,⟨Z2493,Z6584,Z2493,Z2493⟩,⟨(R u127 (R u126 Z3294 126) 127),Z7442,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3666,Z7585,(R u1 Z44 1)⟩,⟨Z963,Z4700,Z963,Z963⟩,⟨(R Z1892 u38 38),(R Z5817 u106 106),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2719 49),Z6828,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z300,Z3885,Z300,Z300⟩,⟨(R Z1126 u88 88),Z4894,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2122,Z6080,Z2122,Z2122⟩,⟨(R u49 Z2926 49),(R (R Z7054 u24 24) u88 88),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z555 79),Z4202,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1381,Z5247,Z1381,Z1381⟩,⟨Z2303,(R (R Z6364 u24 24) u88 88),Z2303,Z2303⟩,⟨(R u126 Z3215 126),(R Z7227 u82 82),(R u126 Z3215 126),(R u126 Z3215 126)⟩⟩,⟨⟨Z720,Z4458,Z720,Z720⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5404,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2532 113),(R Z6652 u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3380,(R (R Z7504 u24 24) u88 88),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3719,(R Z7667 u104 104),(R u65 Z126 65)⟩,⟨Z990,Z4769,Z990,Z990⟩,⟨(R u102 Z1959 102),(R Z5843 u106 106),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R (R Z2779 u38 38) u62 62),(R Z6864 u104 104),(R (R Z2779 u38 38) u62 62),(R (R Z2779 u38 38) u62 62)⟩⟩,⟨⟨Z366,Z3992,Z366,Z366⟩,⟨Z1181,Z5084,Z1181,Z1181⟩,⟨Z2146,Z6136,Z2146,Z2146⟩,⟨(R (R (R Z3015 u90 90) u106 106) u124 124),Z7098,(R (R (R Z3015 u90 90) u106 106) u124 124),(R (R (R Z3015 u90 90) u106 106) u124 124)⟩⟩,⟨⟨(R u76 Z609 76),Z4268,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R u26 Z1409 26),(R Z5292 u106 106),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2352,(R (R Z6392 u24 24) u88 88),Z2352,Z2352⟩,⟨(R u63 Z3233 63),(R Z7262 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4506 u124 124),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1655,(R Z5462 u124 124),Z1655,Z1655⟩,⟨(R u49 Z2549 49),(R (R Z6717 u24 24) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3467,(R (R Z7522 u24 24) u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3769,Z7726,(R u1 Z200 1)⟩,⟨Z1046,Z4795,Z1046,Z1046⟩,⟨Z2001,Z5907,Z2001,Z2001⟩,⟨(R u63 Z2814 63),(R (R Z6918 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z408 1),Z4038,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u26 Z1293 26),Z5168,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2210,(R Z6184 u82 82),Z2210,Z2210⟩,⟨Z3085,Z7163,Z3085,Z3085⟩⟩,⟨⟨(R u79 Z648 79),Z4318,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1480,Z5322,Z1480,Z1480⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6519,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3255 127),(R (R Z7319 u24 24) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4545 u124 124),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u36 Z1770 36),(R (R Z5636 u106 106) u124 124),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2632 113),(R Z6752 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3527,(R (R Z7541 u24 24) u88 88),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3617,(R (R Z7565 u24 24) u88 88),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4668 u106 106) u124 124),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u36 Z1830 36),(R Z5733 u106 106),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R (R Z2694 u100 100) u124 124),(R (R Z6804 u24 24) u88 88),(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩⟩,⟨⟨(R u102 Z277 102),Z3860,Z7795,(R u102 Z277 102)⟩,⟨Z1093,Z4878,Z1093,Z1093⟩,⟨Z2050,Z6019,Z2050,Z2050⟩,⟨(R Z2885 u24 24),Z6999,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u76 Z486 76),Z4166,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1341,Z5211,Z1341,Z1341⟩,⟨(R u36 Z2247 36),(R (R Z6294 u24 24) u88 88),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R u127 Z3162 127),(R (R (R Z7211 u24 24) u82 82) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z704,(R Z4364 u124 124),Z704,Z704⟩,⟨(R u26 Z1517 26),(R Z5371 u124 124),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R Z2504 u104 104),Z6596,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3319,(R (R Z7490 u24 24) u88 88),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3682,Z7604,(R u65 Z65 65)⟩,⟨Z967,Z4712,Z967,Z967⟩,⟨Z1897,(R (R Z5821 u106 106) u124 124),Z1897,Z1897⟩,⟨(R u113 Z2733 113),Z6836,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3930,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1141,Z5057,Z1141,Z1141⟩,⟨(R Z2133 u106 106),Z6091,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2943 113),(R (R Z7084 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u76 Z594 76),Z4212,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1390,Z5255,Z1390,Z1390⟩,⟨Z2319,(R (R Z6372 u24 24) u88 88),Z2319,Z2319⟩,⟨(R u126 Z3219 126),(R Z7232 u82 82),(R u126 Z3219 126),(R u126 Z3219 126)⟩⟩,⟨⟨(R u15 Z726 15),Z4472,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5409,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2536 113),Z6667,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3397,(R (R Z7508 u24 24) u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3745,Z7679,(R u65 Z130 65)⟩,⟨Z1006,(R Z4777 u106 106),Z1006,Z1006⟩,⟨(R u102 Z1969 102),(R (R Z5848 u106 106) u124 124),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u126 Z2788 126),Z6877,(R u126 Z2788 126),(R u126 Z2788 126)⟩⟩,⟨⟨(R Z377 u24 24),Z4004,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1273,(R Z5095 u106 106),Z1273,Z1273⟩,⟨Z2150,Z6147,Z2150,Z2150⟩,⟨(R u63 Z3025 63),(R Z7111 u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u76 Z613 76),Z4284,(R u76 Z613 76),(R u76 Z613 76)⟩,⟨(R u76 Z1428 76),Z5298,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R Z2370 u38 38),(R (R Z6398 u24 24) u88 88),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 Z3238 63),(R Z7284 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4526 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5488 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2569 113),(R (R Z6734 u24 24) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3493,(R (R Z7527 u24 24) u88 88),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3810,Z7738,(R u65 Z225 65)⟩,⟨Z1053,Z4802,Z1053,Z1053⟩,⟨Z2016,Z5939,Z2016,Z2016⟩,⟨(R u127 Z2837 127),(R Z6939 u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4124,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1297 26),(R Z5175 u106 106),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2218,(R Z6196 u82 82),Z2218,Z2218⟩,⟨Z3092,(R Z7175 u82 82),Z3092,Z3092⟩⟩,⟨⟨(R u79 Z659 79),Z4328,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1492,Z5344,Z1492,Z1492⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6544 u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3260 127),(R (R Z7398 u24 24) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z768 15),(R Z4624 u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1812 u100 100),(R Z5656 u106 106),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2636 113),(R Z6759 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3542,(R (R (R Z7548 u24 24) u88 88) u104 104),Z3542,Z3542⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31269 ok31269)
