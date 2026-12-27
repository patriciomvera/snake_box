import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s29611 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506535) (lf 57349) (lf 57349)) (node (lf 12953329821) (lf 981863889644453904) (lf 12953329821) (lf 12953329821)) (node (lf 14564253833) (lf 1008926169741606996) (lf 14564253833) (lf 14564253833)) (node (lf 7584211023) (lf 7305739392490930634764) (lf 7584211023) (lf 7584211023))) (node (node (lf 9731907717) (lf 117660831105048) (lf 9731907717) (lf 9731907717)) (node (lf 91277957943850287122137102) (lf 131948912214040) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 133605361344659) (lf 1004421474092253204) (lf 133605361344659) (lf 133605361344659)) (node (lf 16846315739) (lf 891794095449096212) (lf 16846315739) (lf 16846315739))) (node (node (lf 87970662154376) (lf 927848737836482614) (lf 87970662154376) (lf 87970662154376)) (node (lf 135801968320663) (lf 8855446054063609479208) (lf 135801968320663) (lf 135801968320663)) (node (lf 9224371956382669815962) (lf 882808887433527356) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17248952545) (lf 801731996492890150) (lf 17248952545) (lf 17248952545))) (node (node (lf 51131384569869) (lf 123156242038880) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723839311901) (lf 7896071250339426730030) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990819) (lf 828737101985251336) (lf 1990819) (lf 1990819)) (node (lf 3506487) (lf 111056043720752) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1204363) (lf 3424633) (lf 1204363) (lf 1204363)) (node (lf 30239724199943) (lf 1134986279257047056) (lf 30239724199943) (lf 30239724199943)) (node (lf 15772377291) (lf 1080987063925211232) (lf 15772377291) (lf 15772377291)) (node (lf 70926083956785) (lf 1062930883167944724) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 13624369291) (lf 89620667334684) (lf 13624369291) (lf 13624369291)) (node (lf 35737416572945) (lf 10469670940) (lf 35737416572945) (lf 35737416572945)) (node (lf 5973385285) (lf 107758515421220) (lf 5973385285) (lf 5973385285)) (node (lf 141304224653533) (lf 801734195516096548) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 46731190542357) (lf 1008908582051905594) (lf 46731190542357) (lf 46731190542357)) (node (lf 66524279136281) (lf 117659958689846) (lf 66524279136281) (lf 66524279136281)) (node (lf 139103322218715) (lf 945864779774967878) (lf 139103322218715) (lf 139103322218715)) (node (lf 3440907) (lf 990883183661285414) (lf 3440907) (lf 3440907))) (node (node (lf 121506840682637) (lf 963849490866044944) (lf 121506840682637) (lf 121506840682637)) (node (lf 1564855) (lf 100063611879478) (lf 1564855) (lf 1564855)) (node (lf 2023655) (lf 891787497708060680) (lf 2023655) (lf 2023655)) (node (lf 3260741) (lf 7969840214434912895026) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4630814725) (lf 756694357259911184) (lf 4630814725) (lf 4630814725)) (node (lf 31338833174565) (lf 688152) (lf 31338833174565) (lf 31338833174565)) (node (lf 129755929673868) (lf 76972189581324) (lf 129755929673868) (lf 129755929673868)) (node (lf 16846315699) (lf 882786895388868628) (lf 16846315699) (lf 16846315699))) (node (node (lf 1171471) (lf 1134999476013858856) (lf 1171471) (lf 1171471)) (node (lf 4094107699) (lf 8043744272225569259548) (lf 4094107699) (lf 4094107699)) (node (lf 8191327264458147414166) (lf 122610311200804) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 909407) (lf 97861903990820) (lf 909407) (lf 909407))) (node (node (lf 12282159239) (lf 963883583041880142) (lf 12282159239) (lf 12282159239)) (node (lf 105565532897448) (lf 123158187999296) (lf 105565532897448) (lf 105565532897448)) (node (lf 1827023) (lf 118753631862864) (lf 1827023) (lf 1827023)) (node (lf 3375389) (lf 882798990822244394) (lf 3375389) (lf 3375389))) (node (node (lf 778267) (lf 100065222246416) (lf 778267) (lf 778267)) (node (lf 565315) (lf 8043744292016778559552) (lf 565315) (lf 565315)) (node (lf 7449976939) (lf 7231970428395444469768) (lf 7449976939) (lf 7449976939)) (node (lf 3490127) (lf 8707755016679445807160) (lf 3490127) (lf 3490127)))) (node (node (node (lf 11208351879) (lf 89619862323216) (lf 11208351879) (lf 11208351879)) (node (lf 10994736881380318601250) (lf 100063611633688) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 53331750412305) (lf 81370236190740) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577880247) (lf 828743700665794580) (lf 16577880247) (lf 16577880247))) (node (node (lf 1187857) (lf 16107462768) (lf 1187857) (lf 1187857)) (node (lf 499733) (lf 783718699776720936) (lf 499733) (lf 499733)) (node (lf 15101272279) (lf 120952655151152) (lf 15101272279) (lf 15101272279)) (node (lf 1958079) (lf 945863679390810148) (lf 1958079) (lf 1958079))) (node (node (lf 3959660571) (lf 10939727956) (lf 3959660571) (lf 3959660571)) (node (lf 138001260109995) (lf 16912449620) (lf 138001260109995) (lf 138001260109995)) (node (lf 876647) (lf 7231754255613330292744) (lf 876647) (lf 876647)) (node (lf 3162407) (lf 945857082320945200) (lf 3162407) (lf 3162407))) (node (node (lf 1826967) (lf 783705508053106704) (lf 1826967) (lf 1826967)) (node (lf 1630279) (lf 1135020364117213262) (lf 1630279) (lf 1630279)) (node (lf 68727060930667) (lf 76969035464716) (lf 68727060930667) (lf 68727060930667)) (node (lf 3490139) (lf 7969885260326791331908) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 90119) (lf 3260781) (lf 90119) (lf 90119)) (node (lf 15101075617) (lf 1134986279256752144) (lf 15101075617) (lf 15101075617)) (node (lf 1613961) (lf 1135030259721961556) (lf 1613961) (lf 1613961)) (node (lf 16175194343) (lf 882782498147827724) (lf 16175194343) (lf 16175194343))) (node (node (lf 1138699) (lf 131954482479128) (lf 1138699) (lf 1138699)) (node (lf 131403384938639) (lf 1008923970718318616) (lf 131403384938639) (lf 131403384938639)) (node (lf 1089990970752647314) (lf 1062972117538930708) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16846119099) (lf 1062930883168305172) (lf 16846119099) (lf 16846119099))) (node (node (lf 10403094675) (lf 1008913531129298998) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651826838) (lf 100067235512366) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332555816989) (lf 909834883244310596) (lf 53332555816989) (lf 53332555816989)) (node (lf 3162371) (lf 972868784883105830) (lf 3162371) (lf 3162371))) (node (node (lf 85837127663780156267462668) (lf 131952335061104) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 139100906021021) (lf 8855401021365870575662) (lf 139100906021021) (lf 139100906021021)) (node (lf 893029) (lf 972852292208590856) (lf 893029) (lf 893029)) (node (lf 3440955) (lf 120952453726256) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1597587) (lf 3187075) (lf 1597587) (lf 1597587)) (node (lf 96218610196615) (lf 1080949679992307736) (lf 96218610196615) (lf 96218610196615)) (node (lf 14832722117) (lf 74773166325768) (lf 14832722117) (lf 14832722117)) (node (lf 111225898279995991998988336) (lf 6936723450620822208532) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1206973497100812292) (lf 981891931620196380) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 11215908654132681310224) (lf 131951865233436) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 6241820693) (lf 111063492804644) (lf 6241820693) (lf 6241820693)) (node (lf 1153060609606910172) (lf 1062942977795899428) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 85771907383428) (lf 1135009371618508858) (lf 85771907383428) (lf 85771907383428)) (node (lf 3825541145) (lf 12214796342) (lf 3825541145) (lf 3825541145)) (node (lf 16980386013) (lf 1004423676470984774) (lf 16980386013) (lf 16980386013)) (node (lf 3293453) (lf 801734195516145706) (lf 3293453) (lf 3293453))) (node (node (lf 121508719730829) (lf 85771570872336) (lf 121508719730829) (lf 121508719730829)) (node (lf 96716463925156082222497824) (lf 1080966172667183162) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16577781959) (lf 6789203534629336137736) (lf 16577781959) (lf 16577781959)) (node (lf 3211591) (lf 7231970454783723536440) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221601413) (lf 819744752043212816) (lf 13221601413) (lf 13221601413)) (node (lf 31338833174537) (lf 16107044888) (lf 31338833174537) (lf 31338833174537)) (node (lf 1695823) (lf 891789698409218060) (lf 1695823) (lf 1695823)) (node (lf 1024115) (lf 972858889278455828) (lf 1024115) (lf 1024115))) (node (node (lf 5301723143) (lf 12483584058) (lf 5301723143) (lf 5301723143)) (node (lf 4094058533) (lf 95668786282536) (lf 4094058533) (lf 4094058533)) (node (lf 1777753) (lf 1004421475300212774) (lf 1777753) (lf 1777753)) (node (lf 2105591) (lf 882806686598234148) (lf 2105591) (lf 2105591))) (node (node (lf 48929945346069) (lf 1080977171206242382) (lf 48929945346069) (lf 48929945346069)) (node (lf 32439015923739) (lf 13825114190) (lf 32439015923739) (lf 32439015923739)) (node (lf 106389051217826615441096736) (lf 972892974609006674) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3522845) (lf 8707836073776157229098) (lf 3522845) (lf 3522845))) (node (node (lf 86441664369572614215221262) (lf 9664364560) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1614019) (lf 9298122889031309770816) (lf 1614019) (lf 1614019)) (node (lf 7181262891) (lf 8117414143935113560072) (lf 7181262891) (lf 7181262891)) (node (lf 3244369) (lf 1062950674377605176) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13356032135) (lf 1335320) (lf 13356032135) (lf 13356032135)) (node (lf 129205167055019) (lf 1008911876090232856) (lf 129205167055019) (lf 129205167055019)) (node (lf 1513262256791076880) (lf 1004403881905946644) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 1112522164304265398) (lf 8707691946493453205524) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 44531361882121) (lf 16912769148) (lf 44531361882121) (lf 44531361882121)) (node (lf 65424633258023) (lf 864783493069537320) (lf 65424633258023) (lf 65424633258023)) (node (lf 67626206978131) (lf 1004403883919212594) (lf 67626206978131) (lf 67626206978131)) (node (lf 8658067569) (lf 108857020432420) (lf 8658067569) (lf 8658067569))) (node (node (lf 10537361547) (lf 1080981569252753494) (lf 10537361547) (lf 10537361547)) (node (lf 9224227824150620029082) (lf 123159932829786) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1925349) (lf 6124985639985762959368) (lf 1925349) (lf 1925349)) (node (lf 3424553) (lf 882808885621522480) (lf 3424553) (lf 3424553))) (node (node (lf 1318945) (lf 7600923328666862616592) (lf 1318945) (lf 1318945)) (node (lf 12027736546106338197510) (lf 8265123242996786741326) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1639378441600868452) (lf 765688905688498188) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3293533) (lf 7969939303522319876164) (lf 3293533) (lf 3293533))))) (node (node (node (node (lf 1138821) (lf 3375473) (lf 1138821) (lf 1138821)) (node (lf 352291) (lf 9298122862643030704144) (lf 352291) (lf 352291)) (node (lf 12175328519692063694914) (lf 981902374564741206) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040943791) (lf 765693303332306964) (lf 16040943791) (lf 16040943791))) (node (node (lf 80396297311661228071944203) (lf 878297595318222876) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 1071961176664227982) (lf 123153356161048) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5973385299) (lf 6375735332) (lf 5973385299) (lf 5973385299)) (node (lf 8658067517) (lf 8707836061681529323540) (lf 8658067517) (lf 8658067517))) (node (node (lf 14161207443) (lf 864793393975787578) (lf 14161207443) (lf 14161207443)) (node (lf 3825655849) (lf 123156980039726) (lf 3825655849) (lf 3825655849)) (node (lf 68725987057749) (lf 1004418178778546244) (lf 68725987057749) (lf 68725987057749)) (node (lf 3285391) (lf 6936804525309719674918) (lf 3285391) (lf 3285391))) (node (node (lf 121506572230805) (lf 702640708586242064) (lf 121506572230805) (lf 121506572230805)) (node (lf 138551150198940) (lf 1008901982096457774) (lf 138551150198940) (lf 138551150198940)) (node (lf 827429) (lf 6789149491433807593480) (lf 827429) (lf 827429)) (node (lf 3440961) (lf 990910671452045360) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1409359877) (lf 3359103) (lf 1409359877) (lf 1409359877)) (node (lf 127005875364007) (lf 92364614205464) (lf 127005875364007) (lf 127005875364007)) (node (lf 14832722061) (lf 74773166686216) (lf 14832722061) (lf 14832722061)) (node (lf 17248952557) (lf 7969741118750436147220) (lf 17248952557) (lf 17248952557))) (node (node (lf 86321394720907) (lf 1134996726765027356) (lf 86321394720907) (lf 86321394720907)) (node (lf 133603213631667) (lf 864776895999770652) (lf 133603213631667) (lf 133603213631667)) (node (lf 103367511432038939215151126) (lf 115461539381284) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1139548160517701820) (lf 107756703318052) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 85771907383428) (lf 981890282822516800) (lf 85771907383428) (lf 85771907383428)) (node (lf 66524816023593) (lf 123157785346106) (lf 66524816023593) (lf 66524816023593)) (node (lf 1135030266232520860) (lf 1004418179181199434) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3490065) (lf 93463857463338) (lf 3490065) (lf 3490065))) (node (node (lf 8117414157133615939724) (lf 6715371526736136437776) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 96718788228421268019740704) (lf 8855365002464456196160) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16175128745) (lf 7231952413996934955016) (lf 16175128745) (lf 16175128745)) (node (lf 3195211) (lf 8707709980683172020280) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1006706695) (lf 927831143100301328) (lf 1006706695) (lf 1006706695)) (node (lf 31339370061833) (lf 864786790262095896) (lf 31339370061833) (lf 31339370061833)) (node (lf 131405532717255) (lf 1004423672578670604) (lf 131405532717255) (lf 131405532717255)) (node (lf 991317) (lf 6936777493816350752788) (lf 991317) (lf 991317))) (node (node (lf 11745239183) (lf 13826023502) (lf 11745239183) (lf 11745239183)) (node (lf 417829) (lf 113260972589096) (lf 417829) (lf 417829)) (node (lf 66526963769431) (lf 93464864358442) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056439) (lf 945857082320945188) (lf 2056439) (lf 2056439))) (node (node (lf 48932092846089) (lf 1135020366734786638) (lf 48932092846089) (lf 48932092846089)) (node (lf 94905178124558541550665770) (lf 131955220676686) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 141302345474265) (lf 1062964968028889170) (lf 141302345474265) (lf 141302345474265)) (node (lf 3473695) (lf 891810587452260400) (lf 3473695) (lf 3473695))) (node (node (lf 1564833) (lf 131951059927056) (lf 1564833) (lf 1564833)) (node (lf 1613893) (lf 1080969471739166784) (lf 1613893) (lf 1613893)) (node (lf 15906726059) (lf 990866690986868744) (lf 15906726059) (lf 15906726059)) (node (lf 3277139) (lf 882808886426894396) (lf 3277139) (lf 3277139)))) (node (node (node (lf 13745036271621) (lf 102265520603160) (lf 13745036271621) (lf 13745036271621)) (node (lf 1053944578863022218) (lf 113255335444504) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 50033618231379) (lf 891794096455729172) (lf 50033618231379) (lf 50033618231379)) (node (lf 13872528070710259286072) (lf 846758099175309332) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 82209907429036952849072136) (lf 107214061338670) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 93696104730989123407757334) (lf 8265069178910537269288) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510733439179) (lf 972882534818578482) (lf 121510733439179) (lf 121510733439179)) (node (lf 8658034785) (lf 115454224498724) (lf 8658034785) (lf 8658034785))) (node (node (lf 12550627467) (lf 1135024766928781398) (lf 12550627467) (lf 12550627467)) (node (lf 4362575931) (lf 15033368672) (lf 4362575931) (lf 4362575931)) (node (lf 1925351) (lf 6936642379230459625480) (lf 1925351) (lf 1925351)) (node (lf 3359023) (lf 990895278289027120) (lf 3359023) (lf 3359023))) (node (node (lf 6509830173) (lf 8855301925681393827856) (lf 6509830173) (lf 6509830173)) (node (lf 15503909063) (lf 1008919574282502222) (lf 15503909063) (lf 15503909063)) (node (lf 139104396091621) (lf 882782497342357516) (lf 139104396091621) (lf 139104396091621)) (node (lf 3440993) (lf 972886377069412422) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1138823) (lf 3539313) (lf 1138823) (lf 1138823)) (node (lf 1466531) (lf 1008885489422041104) (lf 1466531) (lf 1466531)) (node (lf 99740291233317385788735498) (lf 9298167937122211463254) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8855513644349823500462) (lf 846758097832935444) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13624254603) (lf 878304192388087836) (lf 13624254603) (lf 13624254603)) (node (lf 62125695688745) (lf 100066027552796) (lf 62125695688745) (lf 62125695688745)) (node (lf 46734814781461) (lf 122607894986788) (lf 46734814781461) (lf 46734814781461)) (node (lf 114852675792889672121417788) (lf 91264834125860) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 7748434236364146507923) (lf 963872585778118714) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953558553) (lf 102266795671606) (lf 35737953558553) (lf 35737953558553)) (node (lf 12839492374438441861204) (lf 1004423676336767044) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 3211529) (lf 7969840207837843128358) (lf 3211529) (lf 3211529))) (node (node (lf 88521223348365) (lf 819734300642705424) (lf 88521223348365) (lf 88521223348365)) (node (lf 516151) (lf 8265006136212335362102) (lf 516151) (lf 516151)) (node (lf 15906676933) (lf 6789167505832317108232) (lf 15906676933) (lf 15906676933)) (node (lf 3547567) (lf 7969822200036403380274) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483134469) (lf 3506559) (lf 2483134469) (lf 2483134469)) (node (lf 8486322021408760414342) (lf 12214255640) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15906414733) (lf 990866691188293640) (lf 15906414733) (lf 15906414733)) (node (lf 7718199347) (lf 6936741465019331723284) (lf 7718199347) (lf 7718199347))) (node (node (lf 9731940485) (lf 13087604776) (lf 9731940485) (lf 9731940485)) (node (lf 1089973376620322978) (lf 981870486714220572) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 119311441748119) (lf 118753631862820) (lf 119311441748119) (lf 119311441748119)) (node (lf 1056863) (lf 129749620228132) (lf 1056863) (lf 1056863))) (node (node (lf 5838675991) (lf 1135012670153392192) (lf 5838675991) (lf 5838675991)) (node (lf 105565532897448) (lf 113262583201856) (lf 105565532897448) (lf 105565532897448)) (node (lf 778319) (lf 1004423676739420234) (lf 778319) (lf 778319)) (node (lf 3375385) (lf 6936804527508742930474) (lf 3375385) (lf 3375385))) (node (node (lf 270359) (lf 8264898028930557345808) (lf 270359) (lf 270359)) (node (lf 1153027620231151800) (lf 1008911876090396736) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1876137) (lf 7748461248061741924360) (lf 1876137) (lf 1876137)) (node (lf 3342667) (lf 7969876246530466807864) (lf 3342667) (lf 3342667)))) (node (node (node (lf 9597689991) (lf 963859940119330832) (lf 9597689991) (lf 9597689991)) (node (lf 11342766217) (lf 95665565057048) (lf 11342766217) (lf 11342766217)) (node (lf 1071978770998050958) (lf 122605478903828) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8121147479) (lf 6936804515414115024916) (lf 8121147479) (lf 8121147479))) (node (node (lf 11745222791) (lf 14631067738) (lf 11745222791) (lf 11745222791)) (node (lf 466981) (lf 123156577386536) (lf 466981) (lf 466981)) (node (lf 53332287332377) (lf 105015708942384) (lf 53332287332377) (lf 53332287332377)) (node (lf 2023663) (lf 103359462211620) (lf 2023663) (lf 2023663))) (node (node (lf 84628054252196339615170568) (lf 119859854393428) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 138001394393267) (lf 14630469716) (lf 138001394393267) (lf 138001394393267)) (node (lf 1153045214564941984) (lf 630578717038575624) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3195173) (lf 882806686598234160) (lf 3195173) (lf 3195173))) (node (node (lf 1564827) (lf 7600842263873569800208) (lf 1564827) (lf 1564827)) (node (lf 11953940565910645915652) (lf 981897974504915022) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16846250155) (lf 6789068428839538032652) (lf 16846250155) (lf 16846250155)) (node (lf 3424599) (lf 990895278289190972) (lf 3424599) (lf 3424599)))) (node (node (node (lf 9740061028098951421958) (lf 113260637044760) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 26941189349391) (lf 1080977167783411736) (lf 26941189349391) (lf 26941189349391)) (node (lf 102158438020455122562727954) (lf 122605479264276) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16980599027) (lf 882786896194338836) (lf 16980599027) (lf 16980599027))) (node (node (lf 720655664502898824) (lf 837769597188259894) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 101717107859607) (lf 1080956277062533160) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956933029675210) (lf 1004410481391730744) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8657838145) (lf 990907372917112868) (lf 8657838145) (lf 8657838145))) (node (node (lf 1286173) (lf 119859854639194) (lf 1286173) (lf 1286173)) (node (lf 8389107771) (lf 16912449656) (lf 8389107771) (lf 8389107771)) (node (lf 1990891) (lf 7969660047360073564168) (lf 1990891) (lf 1990891)) (node (lf 3309873) (lf 972885277557686320) (lf 3309873) (lf 3309873))) (node (node (lf 4362346513) (lf 8265069165716397735952) (lf 4362346513) (lf 4362346513)) (node (lf 14564253893) (lf 1135020364117508174) (lf 14564253893) (lf 14564253893)) (node (lf 1135039063399416036) (lf 6789203536828359393292) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3539297) (lf 990907372917112912) (lf 3539297) (lf 3539297)))))) (node (node (node (node (node (lf 90117) (lf 3178861) (lf 90117) (lf 90117)) (node (lf 15100813469) (lf 1008885487811330064) (lf 15100813469) (lf 15100813469)) (node (lf 1630345) (lf 1080983764853276756) (lf 1630345) (lf 1630345)) (node (lf 7584210991) (lf 828739302619283468) (lf 7584210991) (lf 7584210991))) (node (node (lf 11342520453) (lf 123156241842200) (lf 11342520453) (lf 11342520453)) (node (lf 96218744414351) (lf 8053751832) (lf 96218744414351) (lf 96218744414351)) (node (lf 1089990970954113218) (lf 990873288258060308) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16846315707) (lf 945837291111841812) (lf 16846315707) (lf 16846315707))) (node (node (lf 5570453523) (lf 107214598209590) (lf 5570453523) (lf 5570453523)) (node (lf 7010591510958326464662) (lf 1008898683561574440) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810525) (lf 103360469008444) (lf 1810525) (lf 1810525)) (node (lf 17248952513) (lf 828753594659766310) (lf 17248952513) (lf 17248952513))) (node (node (lf 85835946946058649289785356) (lf 123158389522528) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 8389107741) (lf 864786794020339758) (lf 8389107741) (lf 8389107741)) (node (lf 1597603) (lf 846751500763168776) (lf 1597603) (lf 1597603)) (node (lf 3522871) (lf 972888576092618800) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1335435) (lf 3449251) (lf 1335435) (lf 1335435)) (node (lf 88859811084653856798556166) (lf 10469212184) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14698504331) (lf 9298240000213807661152) (lf 14698504331) (lf 14698504331)) (node (lf 13577380161132323242064) (lf 6272640663966070390804) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 13624500363) (lf 107212853379100) (lf 13624500363) (lf 13624500363)) (node (lf 62126769446953) (lf 117658213859356) (lf 62126769446953) (lf 62126769446953)) (node (lf 48933972254741) (lf 122608700391460) (lf 48933972254741) (lf 48933972254741)) (node (lf 141304224653501) (lf 828755793682972708) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 5704458261) (lf 1008913531397734458) (lf 5704458261) (lf 5704458261)) (node (lf 4362543145) (lf 119858981978166) (lf 4362543145) (lf 4362543145)) (node (lf 16980353243) (lf 1004418178912763974) (lf 16980353243) (lf 16980353243)) (node (lf 3178765) (lf 8117540261217354580006) (lf 3178765) (lf 3178765))) (node (node (lf 103914386137229) (lf 1008885487810838544) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564847) (lf 8265123229802647207990) (lf 1564847) (lf 1564847)) (node (lf 1892551) (lf 74772159791112) (lf 1892551) (lf 1892551)) (node (lf 3293509) (lf 8117414167024857743410) (lf 3293509) (lf 3293509)))) (node (node (node (lf 9463472261) (lf 10939924496) (lf 9463472261) (lf 9463472261)) (node (lf 22542605918217) (lf 14362001432) (lf 22542605918217) (lf 22542605918217)) (node (lf 129757137682572) (lf 122604942032908) (lf 129757137682572) (lf 129757137682572)) (node (lf 16309182643) (lf 891794094777827348) (lf 16309182643) (lf 16309182643))) (node (node (lf 3154255887) (lf 11678277678) (lf 3154255887) (lf 3154255887)) (node (lf 3825623077) (lf 8265123215508996046876) (lf 3825623077) (lf 3825623077)) (node (lf 9076798002144061571222) (lf 129749620613156) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 909375) (lf 972875381952888868) (lf 909375) (lf 909375))) (node (node (lf 14429642887) (lf 981897979403911246) (lf 14429642887) (lf 14429642887)) (node (lf 12886417576) (lf 131954281152576) (lf 12886417576) (lf 12886417576)) (node (lf 1843297) (lf 120952655151184) (lf 1843297) (lf 1843297)) (node (lf 3391773) (lf 7969876238833885413418) (lf 3391773) (lf 3391773))) (node (node (lf 188431) (lf 102264245534736) (lf 188431) (lf 188431)) (node (lf 581699) (lf 8265105220901695832128) (lf 581699) (lf 581699)) (node (lf 8255283307) (lf 7453331357280361742344) (lf 8255283307) (lf 8255283307)) (node (lf 3539279) (lf 7969903268128231079992) (lf 3539279) (lf 3539279)))) (node (node (node (lf 13355835527) (lf 1134996725959720976) (lf 13355835527) (lf 13355835527)) (node (lf 10994736874783047434250) (lf 927847081589604376) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 62127843434513) (lf 860285395295158292) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577781975) (lf 7748461254658811691028) (lf 16577781975) (lf 16577781975))) (node (node (lf 26939175854093) (lf 16107724912) (lf 26939175854093) (lf 26939175854093)) (node (lf 303125) (lf 7084369471799921393704) (lf 303125) (lf 303125)) (node (lf 15034163414) (lf 122610311200816) (lf 15034163414) (lf 15034163414)) (node (lf 1827007) (lf 972885277557686308) (lf 1827007) (lf 1827007))) (node (node (lf 6107144219) (lf 13087211604) (lf 6107144219) (lf 6107144219)) (node (lf 138001260109979) (lf 123159664394326) (lf 138001260109979) (lf 138001260109979)) (node (lf 942187) (lf 7969624018563054534664) (lf 942187) (lf 942187)) (node (lf 3211559) (lf 972878680487821360) (lf 3211559) (lf 3211559))) (node (node (lf 1564815) (lf 7084369458605781860368) (lf 1564815) (lf 1564815)) (node (lf 56630687948871) (lf 8265105228598277226574) (lf 56630687948871) (lf 56630687948871)) (node (lf 1639371844329750628) (lf 828739301008506892) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3178845) (lf 7969903274725300846660) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 155659) (lf 3309933) (lf 155659) (lf 155659)) (node (lf 1008911880453062800) (lf 8265105194513416765456) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1777801) (lf 131949449314388) (lf 1777801) (lf 1777801)) (node (lf 16175194319) (lf 972854491232206860) (lf 16175194319) (lf 16175194319))) (node (node (lf 2885787659) (lf 10939727896) (lf 2885787659) (lf 2885787659)) (node (lf 855780147877691534) (lf 1080981565829988376) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8929206034056095482002) (lf 105014500835364) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9298289549712696230074) (lf 7969939277134040809492) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12013707411) (lf 1080963977066709046) (lf 12013707411) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 105564793733166) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725718605909) (lf 107758515519556) (lf 68725718605909) (lf 68725718605909)) (node (lf 3187075) (lf 6936777503711955402790) (lf 3187075) (lf 3187075))) (node (node (lf 85837127663781805736230924) (lf 131954482544752) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 139101174472861) (lf 963865985822670894) (lf 139101174472861) (lf 139101174472861)) (node (lf 7315693637) (lf 1062924286098178056) (lf 7315693637) (lf 7315693637)) (node (lf 3522875) (lf 129749620490288) (lf 3522875) (lf 3522875)))) (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127005338443943) (lf 11274616856) (lf 127005338443943) (lf 127005338443943)) (node (lf 15906463941) (lf 122604673597448) (lf 15906463941) (lf 15906463941)) (node (lf 13577380161132323012656) (lf 7231871355800711905300) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 1206980094371930122) (lf 1008895937198424092) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 1466419) (lf 10469965852) (lf 1466419) (lf 1466419)) (node (lf 5704818709) (lf 111057050353700) (lf 5704818709) (lf 5704818709)) (node (lf 1153060609606910140) (lf 97859890708516) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 85771907383428) (lf 927847087293972544) (lf 85771907383428) (lf 85771907383428)) (node (lf 8120639529) (lf 138550679928886) (lf 8120639529) (lf 8120639529)) (node (lf 15101304989) (lf 1062958370959122502) (lf 15101304989) (lf 15101304989)) (node (lf 3326221) (lf 828755793683021866) (lf 3326221) (lf 3326221))) (node (node (lf 6936696433977169445004) (lf 7084252365015470014480) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 96718788228421268288241712) (lf 7896134310629814681664) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16577781927) (lf 6936777487219280986120) (lf 16577781927) (lf 16577781927)) (node (lf 3227975) (lf 7453331383668640809016) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221666949) (lf 878301992559493136) (lf 13221666949) (lf 13221666949)) (node (lf 31339370061861) (lf 983064) (lf 31339370061861) (lf 31339370061861)) (node (lf 44535523139655) (lf 76972189941772) (lf 44535523139655) (lf 44535523139655)) (node (lf 8389599317) (lf 990873288056373268) (lf 8389599317) (lf 8389599317))) (node (node (lf 5301985295) (lf 12886237248) (lf 5301985295) (lf 5301985295)) (node (lf 4094058517) (lf 100066832859176) (lf 4094058517) (lf 4094058517)) (node (lf 53332287348821) (lf 1004423674323501094) (lf 53332287348821) (lf 53332287348821)) (node (lf 2105583) (lf 891813885987192868) (lf 2105583) (lf 2105583))) (node (node (lf 31337759285257) (lf 1080977173353726030) (lf 31337759285257) (lf 31337759285257)) (node (lf 67623924949035) (lf 117661569302606) (lf 67623924949035) (lf 67623924949035)) (node (lf 106390194929471084095537184) (lf 1004421478253002834) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3359007) (lf 828760191729549360) (lf 3359007) (lf 3359007))) (node (node (lf 1319067) (lf 117657408552976) (lf 1319067) (lf 1319067)) (node (lf 1630403) (lf 8855446067257749012544) (lf 1630403) (lf 1630403)) (node (lf 16040960235) (lf 8707709954294892953608) (lf 16040960235) (lf 16040960235)) (node (lf 3342673) (lf 7969939296925250109496) (lf 3342673) (lf 3342673)))) (node (node (node (lf 7305658333200028598407) (lf 1597464) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 837765199679471754) (lf 1080969471201902616) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1513271052884099088) (lf 882810540257738772) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 8121147481) (lf 7231970434992514236436) (lf 8121147481) (lf 8121147481))) (node (node (lf 44533509398541) (lf 16913031292) (lf 44533509398541) (lf 44533509398541)) (node (lf 65424633159703) (lf 8265006128515753967656) (lf 65424633159703) (lf 65424633159703)) (node (lf 50033349713947) (lf 882810542271004722) (lf 50033349713947) (lf 50033349713947)) (node (lf 8658067553) (lf 972886377069330468) (lf 8658067553) (lf 8658067553))) (node (node (lf 12550643867) (lf 117658683899990) (lf 12550643867) (lf 12550643867)) (node (lf 9224227824150619963546) (lf 14630715482) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990885) (lf 666607514862911496) (lf 1990885) (lf 1990885)) (node (lf 3162411) (lf 103359462211632) (lf 3162411) (lf 3162411))) (node (node (lf 2214830105) (lf 864770298930003984) (lf 2214830105) (lf 2214830105)) (node (lf 12027736550504384708614) (lf 981897976518230094) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 139104396091627) (lf 801717702841729036) (lf 139104396091627) (lf 139104396091627)) (node (lf 3318163) (lf 8117513256112264724548) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204357) (lf 3457393) (lf 1204357) (lf 1204357)) (node (lf 417827) (lf 8265123208911926280208) (lf 417827) (lf 417827)) (node (lf 12175256455500754599946) (lf 9298140915524447191126) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040911055) (lf 81367081975828) (lf 16040911055) (lf 16040911055))) (node (node (lf 9597722763) (lf 819744752848519196) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959233624260750) (lf 131949449314328) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51132995625029) (lf 105015306240036) (lf 51132995625029) (lf 51132995625029)) (node (lf 8389501021) (lf 91262686642212) (lf 8389501021) (lf 8389501021))) (node (node (lf 12013756563) (lf 927843788759089210) (lf 12013756563) (lf 12013756563)) (node (lf 3825655833) (lf 131953073193006) (lf 3825655833) (lf 3825655833)) (node (lf 53332555767837) (lf 972885278027612228) (lf 53332555767837) (lf 53332555767837)) (node (lf 3318163) (lf 828753596270444582) (lf 3318163) (lf 3318163))) (node (node (lf 103914386186381) (lf 756683904919994384) (lf 103914386186381) (lf 103914386186381)) (node (lf 138551351550108) (lf 1080959576134516782) (lf 138551351550108) (lf 138551351550108)) (node (lf 6778560549) (lf 6936723444023752441864) (lf 6778560549) (lf 6778560549)) (node (lf 3473729) (lf 1062968266563715120) (lf 3473729) (lf 3473729)))) (node (node (node (lf 2483101701) (lf 3383707) (lf 2483101701) (lf 2483101701)) (node (lf 6715398561535624495238) (lf 1008898681950502936) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15906463885) (lf 945830694914506760) (lf 15906463885) (lf 15906463885)) (node (lf 140753663541484) (lf 8117315071340380995604) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 9731940491) (lf 1135014318951071772) (lf 9731940491) (lf 9731940491)) (node (lf 133602945163411) (lf 8265006121918684200988) (lf 133602945163411) (lf 133602945163411)) (node (lf 103367511432038939215052822) (lf 115455096930340) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1153060608667254972) (lf 108856349163556) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 10470203524) (lf 1008911880586788928) (lf 10470203524) (lf 10470203524)) (node (lf 66524816023577) (lf 131953878499386) (lf 66524816023577) (lf 66524816023577)) (node (lf 794719) (lf 972888576562495562) (lf 794719) (lf 794719)) (node (lf 3522833) (lf 972870983906361386) (lf 3522833) (lf 3522833))) (node (node (lf 8117414155484147122316) (lf 7084306408210998558736) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115557171361) (lf 927847084408291392) (lf 106115557171361) (lf 106115557171361)) (node (lf 1892521) (lf 7305739390291907379208) (lf 1892521) (lf 1892521)) (node (lf 3244363) (lf 7305793459875714990136) (lf 3244363) (lf 3244363)))) (node (node (node (lf 2617319431) (lf 927848735286345744) (lf 2617319431) (lf 2617319431)) (node (lf 10920724719606218145800) (lf 963865983540641816) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 131405532717199) (lf 1062926485121916940) (lf 131405532717199) (lf 131405532717199)) (node (lf 1024085) (lf 7231925398996240449556) (lf 1024085) (lf 1024085))) (node (node (lf 13892722831) (lf 1335380) (lf 13892722831) (lf 13892722831)) (node (lf 417813) (lf 11274977320) (lf 417813) (lf 417813)) (node (lf 53332287348761) (lf 1004423674591936554) (lf 53332287348761) (lf 53332287348761)) (node (lf 2056431) (lf 972878680487821348) (lf 2056431) (lf 2056431))) (node (node (lf 84626873552489231146975240) (lf 117658683621460) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 94905178124558541550665754) (lf 13825409102) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1153045214564942040) (lf 990910671653404760) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3490079) (lf 97861903990832) (lf 3490079) (lf 3490079))) (node (node (lf 1826977) (lf 9664659472) (lf 1826977) (lf 1826977)) (node (lf 1459221260487139394) (lf 9298239982621621616704) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16040943819) (lf 1062924286098538504) (lf 16040943819) (lf 16040943819)) (node (lf 3293523) (lf 7969876248729490063420) (lf 3293523) (lf 3293523)))) (node (node (node (lf 22541666230281) (lf 105557411520536) (lf 22541666230281) (lf 22541666230281)) (node (lf 8633913991695749628042) (lf 963883575726948376) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 102158438020456222141603906) (lf 1004411578487455764) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8389615707) (lf 7969840197942238478356) (lf 8389615707) (lf 8389615707))) (node (node (lf 79724190736521) (lf 963877534318641198) (lf 79724190736521) (lf 79724190736521)) (node (lf 101717107957927) (lf 8855364989270316662824) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733439131) (lf 1004421476105519154) (lf 121510733439131) (lf 121510733439131)) (node (lf 8658034753) (lf 118753162035236) (lf 8658034753) (lf 8658034753))) (node (node (lf 14698111115) (lf 1008926174237950042) (lf 14698111115) (lf 14698111115)) (node (lf 35738222026781) (lf 138553498501216) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990887) (lf 7231790284410349322248) (lf 1990887) (lf 1990887)) (node (lf 3440943) (lf 1062952873400696880) (lf 3440943) (lf 3440943))) (node (node (lf 2214797329) (lf 864770301345923088) (lf 2214797329) (lf 2214797329)) (node (lf 14430036103) (lf 9298167932724164952142) (lf 14430036103) (lf 14430036103)) (node (lf 16175177957) (lf 76971183046668) (lf 16175177957) (lf 16175177957)) (node (lf 3473761) (lf 8117540278809540624454) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1204359) (lf 3277173) (lf 1204359) (lf 1204359)) (node (lf 10773348921001831055364) (lf 9298167898639304491024) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14698537163) (lf 1080981566367072342) (lf 14698537163) (lf 14698537163)) (node (lf 1974385) (lf 882786895388770324) (lf 1974385) (lf 1974385))) (node (node (lf 11476787339) (lf 864780749122306076) (lf 11476787339) (lf 11476787339)) (node (lf 35737416622097) (lf 102265050841116) (lf 35737416622097) (lf 35737416622097)) (node (lf 5704933397) (lf 105015977410596) (lf 5704933397) (lf 5704933397)) (node (lf 139105067180253) (lf 972868784883023908) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1220629) (lf 963877535123947578) (lf 1220629) (lf 1220629)) (node (lf 66524816023607) (lf 105565330604086) (lf 66524816023607) (lf 66524816023607)) (node (lf 12839366271999406669852) (lf 1062957271447494724) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 3227913) (lf 882796791798988838) (lf 3227913) (lf 3227913))) (node (node (lf 103914654638229) (lf 864770297587499024) (lf 103914654638229) (lf 103914654638229)) (node (lf 516143) (lf 864791192066850870) (lf 516143) (lf 516143)) (node (lf 6912794663) (lf 801715503818473480) (lf 6912794663) (lf 6912794663)) (node (lf 3178821) (lf 7231970451485188653106) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630618117) (lf 3539327) (lf 4630618117) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 12482723864) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15906611341) (lf 1004423672310235144) (lf 15906611341) (lf 15906611341)) (node (lf 16577880275) (lf 801722100888240148) (lf 16577880275) (lf 16577880275))) (node (node (lf 10537279629) (lf 819747502097350696) (lf 10537279629) (lf 10537279629)) (node (lf 1089971177395601554) (lf 1008892084881096732) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 135804250415303) (lf 122610042732580) (lf 135804250415303) (lf 135804250415303)) (node (lf 1007711) (lf 828760191729549348) (lf 1007711) (lf 1007711))) (node (node (lf 5838921751) (lf 113260637093966) (lf 5838921751) (lf 5838921751)) (node (lf 105565532897448) (lf 12885590080) (lf 105565532897448) (lf 105565532897448)) (node (lf 1843423) (lf 1062960569982378058) (lf 1843423) (lf 1843423)) (node (lf 3408153) (lf 828755795293700138) (lf 3408153) (lf 3408153))) (node (node (lf 778273) (lf 8855193839290336739344) (lf 778273) (lf 778273)) (node (lf 9445602264933595545760) (lf 1080969471202066496) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1974441) (lf 7969822176946659196936) (lf 1974441) (lf 1974441)) (node (lf 3359055) (lf 8707746009480191049784) (lf 3359055) (lf 3359055)))) (node (node (node (lf 10134560903) (lf 963877532305375248) (lf 10134560903) (lf 10134560903)) (node (lf 12416524425) (lf 864791188308672536) (lf 12416524425) (lf 12416524425)) (node (lf 1071978770998018190) (lf 860278798225293332) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8121147447) (lf 7231952420594004721684) (lf 8121147447) (lf 8121147447))) (node (node (lf 13892706439) (lf 14631329882) (lf 13892706439) (lf 13892706439)) (node (lf 466965) (lf 131952670539816) (lf 466965) (lf 466965)) (node (lf 66526426865689) (lf 103360468844592) (lf 66526426865689) (lf 66526426865689)) (node (lf 2023647) (lf 972880879511109668) (lf 2023647) (lf 2023647))) (node (node (lf 84628054252200188107210760) (lf 123156241842260) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 103916399583387) (lf 15033172052) (lf 103916399583387) (lf 103916399583387)) (node (lf 1153045214564909216) (lf 6567671468958578475016) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3227941) (lf 891813885987192880) (lf 3227941) (lf 3227941))) (node (node (lf 1826971) (lf 783705505637187600) (lf 1826971) (lf 1826971)) (node (lf 11953940565910645915652) (lf 1008919572671791182) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15772246187) (lf 6936642381429482881036) (lf 15772246187) (lf 15772246187)) (node (lf 3277145) (lf 1062952873400860732) (lf 3277145) (lf 3277145)))) (node (node (node (lf 9740061028098951421956) (lf 113262784528408) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 25841409253391) (lf 113257751363608) (lf 25841409253391) (lf 25841409253391)) (node (lf 133605361377491) (lf 945860935041040404) (lf 133605361377491) (lf 133605361377491)) (node (lf 16980599019) (lf 7748515297854340235284) (lf 16980599019) (lf 16980599019))) (node (node (lf 79724123619464) (lf 878304194132918326) (lf 79724123619464) (lf 79724123619464)) (node (lf 135802102669479) (lf 92367030485032) (lf 135802102669479) (lf 135802102669479)) (node (lf 8191345281055680184474) (lf 1004418177973239864) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 17249050865) (lf 990910671452045348) (lf 17249050865) (lf 17249050865))) (node (node (lf 33537050976269) (lf 1135026965952036954) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570860061) (lf 819750797746552878) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925315) (lf 747672307484622856) (lf 1925315) (lf 1925315)) (node (lf 3359031) (lf 990899676335603760) (lf 3359031) (lf 3359031))) (node (node (lf 6509830161) (lf 927820696129224720) (lf 6509830161) (lf 6509830161)) (node (lf 1630405) (lf 981902372551442516) (lf 1630405) (lf 1630405)) (node (lf 1957999) (lf 801717704855011340) (lf 1957999) (lf 1957999)) (node (lf 3162467) (lf 990910671452045392) (lf 3162467) (lf 3162467)))))) (node (node (node (node (node (lf 155653) (lf 3195245) (lf 155653) (lf 155653)) (node (lf 12953329809) (lf 1080943082922999824) (lf 12953329809) (lf 12953329809)) (node (lf 1777861) (lf 1135026961187029076) (lf 1777861) (lf 1777861)) (node (lf 7449731119) (lf 7969822179145682452492) (lf 7449731119) (lf 7449731119))) (node (node (lf 11342585993) (lf 123158389325848) (lf 11342585993) (lf 11342585993)) (node (lf 131403384971431) (lf 138546787287064) (lf 131403384971431) (lf 131403384971431)) (node (lf 981902380672499858) (lf 1004423673115541524) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16846250203) (lf 972858889278717972) (lf 16846250203) (lf 16846250203))) (node (node (lf 82814444134824463330082835) (lf 963870386754863158) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 9076653869361651925158) (lf 1080956277599633448) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332555817045) (lf 1004418178241675324) (lf 53332555817045) (lf 53332555817045)) (node (lf 17248821441) (lf 846767993437683750) (lf 17248821441) (lf 17248821441))) (node (node (lf 85837127663781805736280084) (lf 1135030262339436640) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 106115557187741) (lf 1080959575597416494) (lf 106115557187741) (lf 106115557187741)) (node (lf 8929278100447367282850) (lf 882780298319003656) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359035) (lf 115454224498736) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597579) (lf 3506553) (lf 1597579) (lf 1597579)) (node (lf 88859811120682653817520134) (lf 864776894657298456) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 129207314800843) (lf 666607518017028104) (lf 129207314800843) (lf 129207314800843)) (node (lf 13577380161132323242032) (lf 747678905225494548) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 7453250302387237781643) (lf 963877533110681628) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 62125695639569) (lf 119857237147676) (lf 62125695639569) (lf 62125695639569)) (node (lf 5973385237) (lf 108858027065380) (lf 5973385237) (lf 5973385237)) (node (lf 141304224522429) (lf 846770192460890148) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 5704491029) (lf 1080966176089964602) (lf 5704491029) (lf 5704491029)) (node (lf 4362543129) (lf 123157516910646) (lf 4362543129) (lf 4362543129)) (node (lf 14832853149) (lf 972886377539240006) (lf 14832853149) (lf 14832853149)) (node (lf 3195149) (lf 8707836071577133973542) (lf 3195149) (lf 3195149))) (node (node (lf 121506572181645) (lf 1080943082922508304) (lf 121506572181645) (lf 121506572181645)) (node (lf 1581121) (lf 1008906380142968886) (lf 1581121) (lf 1581121)) (node (lf 1892519) (lf 972852292208689160) (lf 1892519) (lf 1892519)) (node (lf 3342661) (lf 882803388868755506) (lf 3342661) (lf 3342661)))) (node (node (node (lf 10000343173) (lf 13087408144) (lf 10000343173) (lf 10000343173)) (node (lf 31339370061863) (lf 14630469656) (lf 31339370061863) (lf 31339370061863)) (node (lf 1062970471896088716) (lf 1004403881369075724) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 1126035163082014898) (lf 81369229557780) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 5301739535) (lf 12215148598) (lf 5301739535) (lf 5301739535)) (node (lf 3825623061) (lf 9298140883638609985564) (lf 3825623061) (lf 3825623061)) (node (lf 9076798002144061472918) (lf 860285396503117862) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 115457138689183988937637950) (lf 1062947375842476068) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14429905047) (lf 1008919577168183374) (lf 14429905047) (lf 14429905047)) (node (lf 1531963) (lf 12885884992) (lf 1531963) (lf 1531963)) (node (lf 53332555800657) (lf 122610311200848) (lf 53332555800657) (lf 53332555800657)) (node (lf 3440925) (lf 972870983906623530) (lf 3440925) (lf 3440925))) (node (node (lf 778263) (lf 105562780467216) (lf 778263) (lf 778263)) (node (lf 614467) (lf 8855401031261475225664) (lf 614467) (lf 614467)) (node (lf 7315742795) (lf 846751502105542664) (lf 7315742795) (lf 7315742795)) (node (lf 3178833) (lf 945857082321141816) (lf 3178833) (lf 3178833)))) (node (node (node (lf 11208417415) (lf 107212852920344) (lf 11208417415) (lf 11208417415)) (node (lf 10994736881380117200906) (lf 105558753935384) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 62128917192721) (lf 1004400583371014164) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577781943) (lf 7969822183543728963604) (lf 16577781943) (lf 16577781943))) (node (node (lf 26939175854089) (lf 1335416) (lf 26939175854089) (lf 26939175854089)) (node (lf 1499191) (lf 819747499211669544) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 129749620613168) (lf 1794139) (lf 1794139)) (node (lf 9445859000902036996286) (lf 990899676335603748) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 6107389979) (lf 1008923975214694486) (lf 6107389979) (lf 6107389979)) (node (lf 7010609527555859234970) (lf 131955757547606) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 106994141370981130044981282) (lf 8117197971152999383048) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227943) (lf 990893079265738800) (lf 3227943) (lf 3227943))) (node (node (lf 1826959) (lf 819734305072136208) (lf 1826959) (lf 1826959)) (node (lf 47834057990151) (lf 963883578008715342) (lf 47834057990151) (lf 47834057990151)) (node (lf 1639378441600868458) (lf 76971182948364) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3244381) (lf 972885277557784644) (lf 3244381) (lf 3244381))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342701) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 303139) (lf 8855401004873196158992) (lf 303139) (lf 303139)) (node (lf 118760544960648) (lf 1135039055815114836) (lf 118760544960648) (lf 118760544960648)) (node (lf 16175194287) (lf 990868890010124300) (lf 16175194287) (lf 16175194287))) (node (node (lf 5033271307) (lf 13087211544) (lf 5033271307) (lf 5033271307)) (node (lf 1071961176664260774) (lf 117655797940248) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 51133264076883) (lf 122606686879780) (lf 51133264076883) (lf 51133264076883)) (node (lf 2072701) (lf 8117513229723985657876) (lf 2072701) (lf 2072701))) (node (node (lf 14161191059) (lf 100066497855542) (lf 14161191059) (lf 14161191059)) (node (lf 1515577) (lf 113261375242286) (lf 1515577) (lf 1515577)) (node (lf 51133398294557) (lf 122608700489796) (lf 51133398294557) (lf 51133398294557)) (node (lf 3219847) (lf 801731998506172454) (lf 3219847) (lf 3219847))) (node (node (lf 86322065875085) (lf 1135039058432458864) (lf 86322065875085) (lf 86322065875085)) (node (lf 105565801365660) (lf 8265123225404600696878) (lf 105565801365660) (lf 105565801365660)) (node (lf 7315693605) (lf 747672308155727880) (lf 7315693605) (lf 7315693605)) (node (lf 3350935) (lf 972892974139195440) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1089541) (lf 3391869) (lf 1089541) (lf 1089541)) (node (lf 100616656707719) (lf 819747494782369816) (lf 100616656707719) (lf 100616656707719)) (node (lf 13624713357) (lf 105012487651336) (lf 13624713357) (lf 13624713357)) (node (lf 13577380161132188794928) (lf 7453232284685629177876) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 1206980094170578948) (lf 1008913529384468508) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 3959873587) (lf 138548935098396) (lf 3959873587) (lf 3959873587)) (node (lf 1761367) (lf 6375997476) (lf 1761367) (lf 1761367)) (node (lf 1153060609606779068) (lf 101158828245028) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 10470203538) (lf 105564055699520) (lf 10470203538) (lf 10470203538)) (node (lf 8120639513) (lf 105565599039546) (lf 8120639513) (lf 8120639513)) (node (lf 139103322218653) (lf 111057050402890) (lf 139103322218653) (lf 139103322218653)) (node (lf 3375377) (lf 846770192460939306) (lf 3375377) (lf 3375377))) (node (node (lf 8117288054694580748428) (lf 702640712344371216) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 96718788228421268288241696) (lf 8043708263219759530048) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15503777959) (lf 801715505831755784) (lf 15503777959) (lf 15503777959)) (node (lf 3293511) (lf 846777890384609336) (lf 3293511) (lf 3293511)))) (node (node (node (lf 882786900221427845) (lf 837759150552727568) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 26940786647049) (lf 16912449560) (lf 26940786647049) (lf 26940786647049)) (node (lf 100949364644900102929465358) (lf 945832893937762316) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1024121) (lf 1062930883168043028) (lf 1024121) (lf 1024121))) (node (node (lf 9731956875) (lf 13087801408) (lf 9731956875) (lf 9731956875)) (node (lf 499763) (lf 102265856147496) (lf 499763) (lf 499763)) (node (lf 66526426882133) (lf 1004403883382341674) (lf 66526426882133) (lf 66526426882133)) (node (lf 2105567) (lf 909828284765110308) (lf 2105567) (lf 2105567))) (node (node (lf 48929945329673) (lf 113260637388878) (lf 48929945329673) (lf 48929945329673)) (node (lf 67623924949019) (lf 119860592590926) (lf 67623924949019) (lf 67623924949019)) (node (lf 106390194929471084095471648) (lf 990907373118521426) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3408159) (lf 846774590507466800) (lf 3408159) (lf 3408159))) (node (node (lf 1319063) (lf 119856431841296) (lf 1319063) (lf 1319063)) (node (lf 1663171) (lf 1008911877701107776) (lf 1663171) (lf 1663171)) (node (lf 16846266603) (lf 7748515291257270468616) (lf 16846266603) (lf 16846266603)) (node (lf 3162451) (lf 8117513249515194957880) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1122313) (lf 100066497314840) (lf 1122313) (lf 1122313)) (node (lf 1053944579064422562) (lf 105561169854488) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1513271053890756624) (lf 882786897200971796) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 8658034777) (lf 7305757411287486660628) (lf 8658034777) (lf 8658034777))) (node (node (lf 44533509398537) (lf 878301994572759086) (lf 44533509398537) (lf 44533509398537)) (node (lf 93694038668630720082395158) (lf 864783495485456424) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 67626072629275) (lf 882803389875388466) (lf 67626072629275) (lf 67626072629275)) (node (lf 8658067521) (lf 972888576092618788) (lf 8658067521) (lf 8658067521))) (node (node (lf 14698127515) (lf 117660831383638) (lf 14698127515) (lf 14698127515)) (node (lf 9224227823600260169882) (lf 138553095848026) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876163) (lf 6567707497755597504520) (lf 1876163) (lf 1876163)) (node (lf 3195179) (lf 945859281344233520) (lf 3195179) (lf 3195179))) (node (node (lf 2214830097) (lf 7896071233846752313360) (lf 2214830097) (lf 2214830097)) (node (lf 14430101703) (lf 9298140911126400680014) (lf 14430101703) (lf 14430101703)) (node (lf 16175177963) (lf 828739301008605196) (lf 16175177963) (lf 16175177963)) (node (lf 3375457) (lf 8117540277710028996676) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 1335429) (lf 1335429)) (node (lf 1368227) (lf 9298140877041540218896) (lf 1368227) (lf 1368227)) (node (lf 12175328513094792527882) (lf 8855446079352376918102) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040911023) (lf 801722100888141844) (lf 16040911023) (lf 16040911023))) (node (node (lf 10403029131) (lf 878301993364799516) (lf 10403029131) (lf 10403029131)) (node (lf 35737416622121) (lf 92369446043676) (lf 35737416622121) (lf 35737416622121)) (node (lf 6241820755) (lf 122607492284452) (lf 6241820755) (lf 6241820755)) (node (lf 8389500989) (lf 801731996492808228) (lf 8389500989) (lf 8389500989))) (node (node (lf 14161240211) (lf 102265520816186) (lf 14161240211) (lf 14161240211)) (node (lf 8120639543) (lf 11677925422) (lf 8120639543) (lf 8120639543)) (node (lf 68725987057693) (lf 1004421477313478724) (lf 68725987057693) (lf 68725987057693)) (node (lf 3326211) (lf 7969822193439333613606) (lf 3326211) (lf 3326211))) (node (node (lf 121506572230797) (lf 9663873040) (lf 121506572230797) (lf 121506572230797)) (node (lf 532543) (lf 7600923349557583544374) (lf 532543) (lf 532543)) (node (lf 1941733) (lf 747672310303211528) (lf 1941733) (lf 1941733)) (node (lf 3506497) (lf 6936804531906789441586) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630585349) (lf 3408255) (lf 4630585349) (lf 4630585349)) (node (lf 8486322024707362447522) (lf 92367030124568) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15906611397) (lf 972852292678778888) (lf 15906611397) (lf 15906611397)) (node (lf 1990771) (lf 765693303735009300) (lf 1990771) (lf 1990771))) (node (node (lf 10537246859) (lf 11275624488) (lf 10537246859) (lf 10537246859)) (node (lf 133603213598867) (lf 8043708243428550230044) (lf 133603213598867) (lf 133603213598867)) (node (lf 119311441748167) (lf 122609640030244) (lf 119311441748167) (lf 119311441748167)) (node (lf 1056891) (lf 5369102372) (lf 1056891) (lf 1056891))) (node (node (lf 1237015) (lf 1080969474624847936) (lf 1237015) (lf 1237015)) (node (lf 66524279021593) (lf 12483231802) (lf 66524279021593) (lf 66524279021593)) (node (lf 778331) (lf 1004421477716131914) (lf 778331) (lf 778331)) (node (lf 3490067) (lf 6936777505910978658346) (lf 3490067) (lf 3490067))) (node (node (lf 8117414157133615890572) (lf 7600815242275805528080) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 141300197728441) (lf 9298086860234290741312) (lf 141300197728441) (lf 141300197728441)) (node (lf 1974501) (lf 7453313342881852227592) (lf 1974501) (lf 1974501)) (node (lf 3260747) (lf 882806687403638840) (lf 3260747) (lf 3260747)))) (node (node (node (lf 4764803079) (lf 89619862028304) (lf 4764803079) (lf 4764803079)) (node (lf 101716168335497) (lf 1008901980485435416) (lf 101716168335497) (lf 101716168335497)) (node (lf 1071978770998051014) (lf 105013292859412) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 13724936103172049240148) (lf 801722102901522452) (lf 13724936103172049240148) (lf 13724936103172049240148))) (node (node (lf 11745222795) (lf 1597524) (lf 11745222795) (lf 11745222795)) (node (lf 499769) (lf 117659019165736) (lf 499769) (lf 499769)) (node (lf 66526426882073) (lf 1062942977796333610) (lf 66526426882073) (lf 66526426882073)) (node (lf 2056415) (lf 1062950674377408548) (lf 2056415) (lf 2056415))) (node (node (lf 84628054144109948558278664) (lf 117660831105108) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 103916399648939) (lf 138552290541646) (lf 103916399648939) (lf 103916399648939)) (node (lf 1013431976714764448) (lf 1004423677678944344) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3522847) (lf 972875381952888880) (lf 3522847) (lf 3522847))) (node (node (lf 1269911) (lf 138548129792016) (lf 1269911) (lf 1269911)) (node (lf 1459212463387459588) (lf 1135012667536113728) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16040943787) (lf 8117540244724680163336) (lf 16040943787) (lf 16040943787)) (node (lf 3359063) (lf 909830484191166524) (lf 3359063) (lf 3359063)))) (node (node (node (lf 9740061023700435124228) (lf 105564055535640) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1433647) (lf 981897974504865816) (lf 1433647) (lf 1433647)) (node (lf 102157552558725185994768402) (lf 1004413777510744084) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8389615675) (lf 8117414150532183326740) (lf 8389615675) (lf 8389615675))) (node (node (lf 88520417976457) (lf 1008913530592428078) (lf 88520417976457) (lf 88520417976457)) (node (lf 101717107957911) (lf 927833890268758056) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510733373595) (lf 1004423675128807474) (lf 121510733373595) (lf 121510733373595)) (node (lf 8657969249) (lf 120952453726244) (lf 8657969249) (lf 8657969249))) (node (node (lf 14698373275) (lf 1008926176385433690) (lf 14698373275) (lf 14698373275)) (node (lf 68723839311931) (lf 16107110512) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892547) (lf 666607517010395144) (lf 1892547) (lf 1892547)) (node (lf 3211569) (lf 107757508788272) (lf 3211569) (lf 3211569))) (node (node (lf 4362346521) (lf 9298023783451228373008) (lf 4362346521) (lf 4362346521)) (node (lf 127008023109831) (lf 1080977168320561230) (lf 127008023109831) (lf 127008023109831)) (node (lf 16980517101) (lf 972854491231944716) (lf 16980517101) (lf 16980517101)) (node (lf 3490145) (lf 8117540281008563880010) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1335431) (lf 3252619) (lf 1335431) (lf 1335431)) (node (lf 1368103) (lf 1080943083460100112) (lf 1368103) (lf 1368103)) (node (lf 15772278987) (lf 1008926171352268890) (lf 15772278987) (lf 15772278987)) (node (lf 62129856946225) (lf 81369229459476) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 13624270987) (lf 927831143905607708) (lf 13624270987) (lf 13624270987)) (node (lf 62126769446959) (lf 105563585773596) (lf 62126769446959) (lf 62126769446959)) (node (lf 51133264076869) (lf 122608163455012) (lf 51133264076869) (lf 51133264076869)) (node (lf 139105067180221) (lf 1062940778772611108) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 15944596496403) (lf 981886984287633466) (lf 15944596496403) (lf 15944596496403)) (node (lf 31339772715033) (lf 113261912113206) (lf 31339772715033) (lf 31339772715033)) (node (lf 12839492372788973043740) (lf 909835982755938374) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 3293449) (lf 7969876236634862157862) (lf 3293449) (lf 3293449))) (node (node (lf 121506840682645) (lf 927820693310210064) (lf 121506840682645) (lf 121506840682645)) (node (lf 1581247) (lf 8265069186607118663734) (lf 1581247) (lf 1581247)) (node (lf 13208400242012120989734) (lf 828737101985349640) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3195205) (lf 846774591849726002) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2483200005) (lf 89619861536784) (lf 2483200005) (lf 2483200005)) (node (lf 1384489) (lf 12885426200) (lf 1384489) (lf 1384489)) (node (lf 129757137682628) (lf 1062924286098661384) (lf 129757137682628) (lf 129757137682628)) (node (lf 16577880243) (lf 828743699055116308) (lf 16577880243) (lf 16577880243))) (node (node (lf 10537246853) (lf 837761900606865448) (lf 10537246853) (lf 10537246853)) (node (lf 1089973376418857106) (lf 1080949679992766492) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 135804116164807) (lf 120959097602084) (lf 135804116164807) (lf 135804116164807)) (node (lf 974959) (lf 846774590507466788) (lf 974959) (lf 974959))) (node (node (lf 12282159251) (lf 113262784577614) (lf 12282159251) (lf 12282159251)) (node (lf 12886417590) (lf 117660629778496) (lf 12886417590) (lf 12886417590)) (node (lf 1827035) (lf 115455096930384) (lf 1827035) (lf 1827035)) (node (lf 3424537) (lf 7969822195638356869162) (lf 3424537) (lf 3424537))) (node (node (lf 221207) (lf 756683910288834576) (lf 221207) (lf 221207)) (node (lf 1153027620231151776) (lf 105561170018368) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 131956832239784) (lf 8117396129536604045320) (lf 131956832239784) (lf 131956832239784)) (node (lf 3440975) (lf 891813886658396216) (lf 3440975) (lf 3440975)))) (node (node (node (lf 11208302727) (lf 1008895936393117712) (lf 11208302727) (lf 11208302727)) (node (lf 101166412513416) (lf 927841584031383576) (lf 101166412513416) (lf 101166412513416)) (node (lf 8781650092016033906830) (lf 1004393986301149204) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7986667575) (lf 7305739396888977145876) (lf 7986667575) (lf 7986667575))) (node (node (lf 13892968591) (lf 15033720928) (lf 13892968591) (lf 13892968591)) (node (lf 4093943829) (lf 11275272232) (lf 4093943829) (lf 4093943829)) (node (lf 66526963769369) (lf 107758515421232) (lf 66526963769369) (lf 66526963769369)) (node (lf 2023615) (lf 1062952873400696868) (lf 2023615) (lf 2023615))) (node (node (lf 84628054252200188107194376) (lf 123158389325908) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 138001394393259) (lf 16107044948) (lf 138001394393259) (lf 138001394393259)) (node (lf 843877) (lf 6789032397843495747592) (lf 843877) (lf 843877)) (node (lf 3309861) (lf 909828284765110320) (lf 3309861) (lf 3309861))) (node (node (lf 1237135) (lf 7895990169053459496976) (lf 1237135) (lf 1237135)) (node (lf 1876165) (lf 1080977167783460942) (lf 1876165) (lf 1876165)) (node (lf 9224444023324234301610) (lf 666609716033650700) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3359067) (lf 8707836083671761879100) (lf 3359067) (lf 3359067)))) (node (node (node (lf 9731907719) (lf 13086916632) (lf 9731907719) (lf 9731907719)) (node (lf 61026049810471) (lf 1135020364117164056) (lf 61026049810471) (lf 61026049810471)) (node (lf 120410953375891) (lf 1004418175557320724) (lf 120410953375891) (lf 120410953375891)) (node (lf 16980599003) (lf 7969876226739257507860) (lf 16980599003) (lf 16980599003))) (node (node (lf 87970662170764) (lf 864791194952532022) (lf 87970662170764) (lf 87970662170764)) (node (lf 100617327796375) (lf 1134999473396285480) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029675162) (lf 1004423675531460664) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17249050849) (lf 1062968266563715108) (lf 17249050849) (lf 17249050849))) (node (node (lf 51129237020685) (lf 1080987066810892384) (lf 51129237020685) (lf 51129237020685)) (node (lf 4362575901) (lf 837765193840148526) (lf 4362575901) (lf 4362575901)) (node (lf 1925283) (lf 74770012209160) (lf 1925283) (lf 1925283)) (node (lf 3408183) (lf 108857020432432) (lf 3408183) (lf 3408183))) (node (node (lf 6510092321) (lf 9298086833846011674640) (lf 6510092321) (lf 6510092321)) (node (lf 13356277897) (lf 1008923970718318676) (lf 13356277897) (lf 13356277897)) (node (lf 7584211051) (lf 6936804511016068513804) (lf 7584211051) (lf 7584211051)) (node (lf 3309923) (lf 1062970465587003472) (lf 3309923) (lf 3309923)))))) (node (node (node (node (node (lf 286725) (lf 3244397) (lf 286725) (lf 286725)) (node (lf 15100813457) (lf 79172890951696) (lf 15100813457) (lf 15100813457)) (node (lf 14564237449) (lf 1080987063388209236) (lf 14564237449) (lf 14564237449)) (node (lf 16175194347) (lf 846753701128798220) (lf 16175194347) (lf 16175194347))) (node (node (lf 756683911430455428) (lf 131952334995480) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 131403384971407) (lf 981902372551442456) (lf 131403384971407) (lf 131403384971407)) (node (lf 1089988771729391762) (lf 1062930883168428052) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16846250171) (lf 990873288056635412) (lf 16846250171) (lf 16846250171))) (node (node (lf 10134659219) (lf 1008906383028650038) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 1134999473396580392) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725987057755) (lf 1004421476776607804) (lf 68725987057755) (lf 68725987057755)) (node (lf 1157563658807279808) (lf 91264834207782) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 85837127663781805736280076) (lf 1135030264486920288) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 139101174472891) (lf 8265105211006091182126) (lf 139101174472891) (lf 139101174472891)) (node (lf 1876069) (lf 74772159692808) (lf 1876069) (lf 1876069)) (node (lf 3391803) (lf 118753162035248) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1335443) (lf 3539321) (lf 1335443) (lf 1335443)) (node (lf 100617059377319) (lf 1008892084880637976) (lf 100617059377319) (lf 100617059377319)) (node (lf 8634058124478159274122) (lf 105012487553032) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13577312605488510795824) (lf 6567788569145960087572) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1155085) (lf 981874339434151964) (lf 1155085) (lf 1155085)) (node (lf 62126769446929) (lf 123155772080156) (lf 62126769446929) (lf 62126769446929)) (node (lf 6241820741) (lf 122608834625572) (lf 6241820741) (lf 6241820741)) (node (lf 139104127525053) (lf 972870983906312228) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 83418980732527781374738436) (lf 102265521111098) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8120705081) (lf 131953610063926) (lf 8120705081) (lf 8120705081)) (node (lf 139103053766813) (lf 990900776048754758) (lf 139103053766813) (lf 139103053766813)) (node (lf 3244301) (lf 8707854085975643488294) (lf 3244301) (lf 3244301))) (node (node (lf 121508719730837) (lf 79172890460176) (lf 121508719730837) (lf 121508719730837)) (node (lf 35738222010417) (lf 1008908577555513402) (lf 35738222010417) (lf 35738222010417)) (node (lf 16040911015) (lf 990866690986606600) (lf 16040911015) (lf 16040911015)) (node (lf 3162439) (lf 972875381953134642) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10000375941) (lf 878297594512916496) (lf 10000375941) (lf 10000375941)) (node (lf 26940786663433) (lf 15033171992) (lf 26940786663433) (lf 26940786663433)) (node (lf 129757137633420) (lf 882782499154460684) (lf 129757137633420) (lf 129757137633420)) (node (lf 8121114709) (lf 945837291111579668) (lf 8121114709) (lf 8121114709))) (node (node (lf 5301723147) (lf 13087719478) (lf 5301723147) (lf 5301723147)) (node (lf 466995) (lf 9298167905236374257692) (lf 466995) (lf 466995)) (node (lf 9076798001593970114710) (lf 860288695038050342) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105595) (lf 846777889042399268) (lf 2105595) (lf 2105595))) (node (node (lf 963870385950048390) (lf 1008919579315667022) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 33539064487979) (lf 138551351017536) (lf 33539064487979) (lf 33539064487979)) (node (lf 106390194929471084095537232) (lf 129749620613200) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3490077) (lf 8117540263416377835562) (lf 3490077) (lf 3490077))) (node (node (lf 778255) (lf 113259361976336) (lf 778255) (lf 778255)) (node (lf 680003) (lf 963875881427320896) (lf 680003) (lf 680003)) (node (lf 7315742763) (lf 7748479262460251439112) (lf 7315742763) (lf 7315742763)) (node (lf 3211601) (lf 972878680488017976) (lf 3211601) (lf 3211601)))) (node (node (node (lf 13355901063) (lf 92369915805720) (lf 13355901063) (lf 13355901063)) (node (lf 102816082649227) (lf 963875879145439256) (lf 102816082649227) (lf 102816082649227)) (node (lf 1513271053890756686) (lf 860288693830090772) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16577650871) (lf 8117396136133673811988) (lf 16577650871) (lf 16577650871))) (node (node (lf 26939175837705) (lf 1597560) (lf 26939175837705) (lf 26939175837705)) (node (lf 30239992635415) (lf 7600923341861002149928) (lf 30239992635415) (lf 30239992635415)) (node (lf 51133398278219) (lf 860288695843356722) (lf 51133398278219) (lf 51133398278219)) (node (lf 8658067577) (lf 1062957271447273508) (lf 8658067577) (lf 8658067577))) (node (node (lf 10537361555) (lf 1008923977362178134) (lf 10537361555) (lf 10537361555)) (node (lf 9224227824150620029098) (lf 14362280022) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892581) (lf 666607514057605128) (lf 1892581) (lf 1892581)) (node (lf 3309863) (lf 1062950674377408560) (lf 3309863) (lf 3309863))) (node (node (lf 8191210140627507527822) (lf 837748701165731856) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12027664488512300269574) (lf 9298122896727891165262) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1639378441399517284) (lf 747674509326467084) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3277149) (lf 1062957271447371844) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 1106053) (lf 3285391) (lf 1106053) (lf 1106053)) (node (lf 319523) (lf 963849493148254224) (lf 319523) (lf 319523)) (node (lf 1663051) (lf 8265123247394833252438) (lf 1663051) (lf 1663051)) (node (lf 16040943823) (lf 747678904554389524) (lf 16040943823) (lf 16040943823))) (node (node (lf 5033517067) (lf 10940022812) (lf 5033517067) (lf 5033517067)) (node (lf 1071961176664260750) (lf 1080987063388209176) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 48933972369477) (lf 12818186276) (lf 48933972369477) (lf 48933972369477)) (node (lf 8389615677) (lf 8117540251321749930004) (lf 8389615677) (lf 8389615677))) (node (node (lf 12013723795) (lf 107214598504502) (lf 12013723795) (lf 12013723795)) (node (lf 4362543159) (lf 11677630510) (lf 4362543159) (lf 4362543159)) (node (lf 68725718605853) (lf 945863680263340100) (lf 68725718605853) (lf 68725718605853)) (node (lf 3260675) (lf 7969795171841569341478) (lf 3260675) (lf 3260675))) (node (node (lf 103914386186389) (lf 138551552344184) (lf 103914386186389) (lf 103914386186389)) (node (lf 138551351550138) (lf 8855446057362144362542) (lf 138551351550138) (lf 138551351550138)) (node (lf 827461) (lf 6567788562548890320904) (lf 827461) (lf 827461)) (node (lf 3375425) (lf 990907372917112880) (lf 3375425) (lf 3375425)))) (node (node (node (lf 872488965) (lf 3416479) (lf 872488965) (lf 872488965)) (node (lf 100617059360903) (lf 927833887449874456) (lf 100617059360903) (lf 100617059360903)) (node (lf 15906611403) (lf 909801897895477256) (lf 15906611403) (lf 15906611403)) (node (lf 16175194349) (lf 747678907372978196) (lf 16175194349) (lf 16175194349))) (node (node (lf 1206980094371930116) (lf 107212853674012) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 102816619585683) (lf 783712102706954268) (lf 102816619585683) (lf 102816619585683)) (node (lf 48934106587207) (lf 14965932068) (lf 48934106587207) (lf 48934106587207)) (node (lf 9445872513899808129212) (lf 103358119936036) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10000416900) (lf 963875884313002048) (lf 10000416900) (lf 10000416900)) (node (lf 35737953443865) (lf 12482936890) (lf 35737953443865) (lf 35737953443865)) (node (lf 16980353181) (lf 122609103142986) (lf 16980353181) (lf 16980353181)) (node (lf 3457297) (lf 882798990016774186) (lf 3457297) (lf 3457297))) (node (node (lf 8117414157133615939732) (lf 92368640737296) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 96718788228421268288176160) (lf 8265069192104676802624) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1974503) (lf 6936804508817045258248) (lf 1974503) (lf 1974503)) (node (lf 3162443) (lf 7969840217733447778360) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1105927) (lf 864780748316999696) (lf 1105927) (lf 1105927)) (node (lf 31338833158153) (lf 819750793317302296) (lf 31338833158153) (lf 31338833158153)) (node (lf 100949364644900102929432590) (lf 972854491702034444) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8121000021) (lf 6789203541226405904404) (lf 8121000021) (lf 8121000021))) (node (node (lf 9731956871) (lf 13825761358) (lf 9731956871) (lf 9731956871)) (node (lf 3422855189) (lf 105564391079976) (lf 3422855189) (lf 3422855189)) (node (lf 48934106603545) (lf 882798991828877354) (lf 48934106603545) (lf 48934106603545)) (node (lf 2105535) (lf 101160438923300) (lf 2105535) (lf 2105535))) (node (node (lf 48932092846101) (lf 113262784872526) (lf 48932092846101) (lf 48932092846101)) (node (lf 67623924883483) (lf 123159127523406) (lf 67623924883483) (lf 67623924883483)) (node (lf 106390194929471083827036192) (lf 1004423677276291154) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3440927) (lf 882803388063301680) (lf 3440927) (lf 3440927))) (node (node (lf 1319055) (lf 123154966773776) (lf 1319055) (lf 1319055)) (node (lf 1728707) (lf 9298167925027583557696) (lf 1728707) (lf 1728707)) (node (lf 15906726091) (lf 972852292208951304) (lf 15906726091) (lf 15906726091)) (node (lf 3227987) (lf 8707836081472738623544) (lf 3227987) (lf 3227987)))) (node (node (node (lf 22541129293831) (lf 107214597963800) (lf 22541129293831) (lf 22541129293831)) (node (lf 1053937981793255562) (lf 1135012667535654936) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1728595) (lf 1004410478975811604) (lf 1728595) (lf 1728595)) (node (lf 8120901689) (lf 7453331363877431509012) (lf 8120901689) (lf 8120901689))) (node (node (lf 82209907429036952849072140) (lf 927848737299611694) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 93696104730989123407855638) (lf 927833887852838952) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608357357961242) (lf 97862910869554) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8658034801) (lf 1062960569982205988) (lf 8658034801) (lf 8658034801))) (node (node (lf 12550627475) (lf 1135024764781297750) (lf 12550627475) (lf 12550627475)) (node (lf 1548349) (lf 131956428636256) (lf 1548349) (lf 1548349)) (node (lf 1876131) (lf 6789068426640514777096) (lf 1876131) (lf 1876131)) (node (lf 3309867) (lf 972880879511109680) (lf 3309867) (lf 3309867))) (node (node (lf 4362346525) (lf 8265006115321614434320) (lf 4362346525) (lf 4362346525)) (node (lf 13893165191) (lf 8855446074954330406990) (lf 13893165191) (lf 13893165191)) (node (lf 16980484331) (lf 846753699786522636) (lf 16980484331) (lf 16980484331)) (node (lf 3408225) (lf 8707836088069808390212) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1597573) (lf 3506545) (lf 1597573) (lf 1597573)) (node (lf 1400995) (lf 8855446040869469945872) (lf 1400995) (lf 1400995)) (node (lf 12175328519691862294538) (lf 1008923972329013334) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040714415) (lf 828743699055018004) (lf 16040714415) (lf 16040714415))) (node (node (lf 11476770955) (lf 837759151358033948) (lf 11476770955) (lf 11476770955)) (node (lf 26941189333009) (lf 95667980976156) (lf 26941189333009) (lf 26941189333009)) (node (lf 5704933445) (lf 105015708942372) (lf 5704933445) (lf 5704933445)) (node (lf 8389369917) (lf 828753594659684388) (lf 8389369917) (lf 8389369917))) (node (node (lf 14161436819) (lf 107214866645050) (lf 14161436819) (lf 14161436819)) (node (lf 35737953558569) (lf 138550143057966) (lf 35737953558569) (lf 35737953558569)) (node (lf 68725718556701) (lf 990899676537126980) (lf 68725718556701) (lf 68725718556701)) (node (lf 3178761) (lf 846767994779959334) (lf 3178761) (lf 3178761))) (node (node (lf 121508719730843) (lf 783705503086870544) (lf 121508719730843) (lf 121508719730843)) (node (lf 516155) (lf 864791189650931766) (lf 516155) (lf 516155)) (node (lf 1876165) (lf 7969741112153366380552) (lf 1876165) (lf 1876165)) (node (lf 3522881) (lf 828760193340211250) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1409392645) (lf 3473791) (lf 1409392645) (lf 1409392645)) (node (lf 8486285992611741450374) (lf 11677319192) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14832672909) (lf 1004421473286946824) (lf 14832672909) (lf 14832672909)) (node (lf 942163) (lf 6567806583544469602324) (lf 942163) (lf 942163))) (node (node (lf 86321394720901) (lf 11274838056) (lf 86321394720901) (lf 86321394720901)) (node (lf 837769598262853778) (lf 8265069172313467502620) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 135804250415315) (lf 118760074313764) (lf 135804250415315) (lf 135804250415315)) (node (lf 1056879) (lf 118753161773092) (lf 1056879) (lf 1056879))) (node (node (lf 3691192343) (lf 105564055994432) (lf 3691192343) (lf 3691192343)) (node (lf 106115288719529) (lf 138550948364346) (lf 106115288719529) (lf 106115288719529)) (node (lf 778327) (lf 990902975072010314) (lf 778327) (lf 778327)) (node (lf 3326229) (lf 801734197529428010) (lf 3326229) (lf 3326229))) (node (node (lf 270363) (lf 756683907872915472) (lf 270363) (lf 270363)) (node (lf 869299194305118368) (lf 963875879145603136) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16175112361) (lf 828737103596027912) (lf 16175112361) (lf 16175112361)) (node (lf 3293515) (lf 7748515317645549535288) (lf 3293515) (lf 3293515)))) (node (node (node (lf 4765048839) (lf 107212048072720) (lf 4765048839) (lf 4765048839)) (node (lf 12416524455) (lf 1080959575597105176) (lf 12416524455) (lf 12416524455)) (node (lf 999912930287337614) (lf 81370236092436) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 2023543) (lf 7969795161945964691476) (lf 2023543) (lf 2023543))) (node (node (lf 13892706443) (lf 14362632278) (lf 13892706443) (lf 13892706443)) (node (lf 3825508373) (lf 119858042454056) (lf 3825508373) (lf 3825508373)) (node (lf 66526963769429) (lf 105015306240048) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056383) (lf 882808885621522468) (lf 2056383) (lf 2056383))) (node (node (lf 84628054252200188107210772) (lf 119857706909780) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 103916399648923) (lf 14362001492) (lf 103916399648923) (lf 103916399648923)) (node (lf 9445746397716005191840) (lf 1062972122370768988) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3178789) (lf 846777889042399280) (lf 3178789) (lf 3178789))) (node (node (lf 1269903) (lf 6715398548333900709904) (lf 1269903) (lf 1269903)) (node (lf 1459221259480481796) (lf 963883575726997582) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16846250187) (lf 666609713886167052) (lf 16846250187) (lf 16846250187)) (node (lf 3408215) (lf 972880879511273532) (lf 3408215) (lf 3408215)))) (node (node (node (lf 9740061028098481635332) (lf 105557613084696) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 26941189349415) (lf 1008919572671741976) (lf 26941189349415) (lf 26941189349415)) (node (lf 102158438002440724053245970) (lf 81370236452884) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8255135803) (lf 8707709960891962720276) (lf 8255135803) (lf 8255135803))) (node (node (lf 720655664502898824) (lf 107214061633582) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 135802102669491) (lf 1008898681950863400) (lf 135802102669491) (lf 135802102669491)) (node (lf 120410684874907) (lf 1004406083345154104) (lf 120410684874907) (lf 120410684874907)) (node (lf 8657969217) (lf 129749620490276) (lf 8657969217) (lf 8657969217))) (node (node (lf 8043618171440365453450) (lf 1080983768276009050) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4094124061) (lf 138554572243056) (lf 4094124061) (lf 4094124061)) (node (lf 1892515) (lf 7748299118475156291592) (lf 1892515) (lf 1892515)) (node (lf 3244337) (lf 945863679390810160) (lf 3244337) (lf 3244337))) (node (node (lf 6509830169) (lf 927820693713305616) (lf 6509830169) (lf 6509830169)) (node (lf 8486466157489704943750) (lf 9298239990318203011150) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16980484325) (lf 990868890009862156) (lf 16980484325) (lf 16980484325)) (node (lf 3514795) (lf 972892974139195472) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597575) (lf 3375481) (lf 1597575) (lf 1597575)) (node (lf 30239724216359) (lf 9298239956233342550032) (lf 30239724216359) (lf 30239724216359)) (node (lf 13893197963) (lf 9298167939321234718810) (lf 13893197963) (lf 13893197963)) (node (lf 62129722499121) (lf 972858889278357524) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 11476885643) (lf 927848736091652124) (lf 11476885643) (lf 11476885643)) (node (lf 62125695688721) (lf 113260167282716) (lf 62125695688721) (lf 62125695688721)) (node (lf 6241853525) (lf 107764957872164) (lf 6241853525) (lf 6241853525)) (node (lf 139105067049149) (lf 93461709930532) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1946361877) (lf 981891933633462330) (lf 1946361877) (lf 1946361877)) (node (lf 66524279136297) (lf 12214501430) (lf 66524279136297) (lf 66524279136297)) (node (lf 15101305051) (lf 108858027147334) (lf 15101305051) (lf 15101305051)) (node (lf 3326217) (lf 972868784883367974) (lf 3326217) (lf 3326217))) (node (node (lf 103914654638221) (lf 79170474541072) (lf 103914654638221) (lf 103914654638221)) (node (lf 1564859) (lf 927841586850152502) (lf 1564859) (lf 1564859)) (node (lf 1958119) (lf 846751500763267080) (lf 1958119) (lf 1958119)) (node (lf 3227973) (lf 7748479285549995622450) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630683653) (lf 107212047581200) (lf 4630683653) (lf 4630683653)) (node (lf 26940786663461) (lf 13825064984) (lf 26940786663461) (lf 26940786663461)) (node (lf 120959836651660) (lf 105012755988492) (lf 120959836651660) (lf 120959836651660)) (node (lf 16846315731) (lf 846758097833033748) (lf 16846315731) (lf 16846315731))) (node (node (lf 702640716170477700) (lf 92369916461096) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 8929061901273685835922) (lf 1134992876326518812) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9076798002144061571270) (lf 120952655151140) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 974943) (lf 882803388063301668) (lf 974943) (lf 974943))) (node (node (lf 14429642899) (lf 963883580894396494) (lf 14429642899) (lf 14429642899)) (node (lf 12416630952) (lf 119859653066816) (lf 12416630952) (lf 12416630952)) (node (lf 1827031) (lf 122609640030288) (lf 1827031) (lf 1827031)) (node (lf 3490073) (lf 7969840210036866383914) (lf 3490073) (lf 3490073))) (node (node (lf 221199) (lf 95667175669776) (lf 221199) (lf 221199)) (node (lf 1153027620231119008) (lf 1135012667535818816) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1925227) (lf 8707691939896383438856) (lf 1925227) (lf 1925227)) (node (lf 3457359) (lf 7969885253729721565240) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13355786375) (lf 1080953530431176720) (lf 13355786375) (lf 13355786375)) (node (lf 1400875) (lf 1008906378532012056) (lf 1400875) (lf 1400875)) (node (lf 62128917192783) (lf 105013292957716) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577880279) (lf 7453313349478921994260) (lf 16577880279) (lf 16577880279))) (node (node (lf 7600842263877932630150) (lf 15033983072) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 499749) (lf 138549740404776) (lf 499749) (lf 499749)) (node (lf 12691792317210438565912) (lf 5369225264) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 1958111) (lf 107757508788260) (lf 1958111) (lf 1958111))) (node (node (lf 1269787) (lf 131952334995540) (lf 1269787) (lf 1269787)) (node (lf 102816351084699) (lf 983124) (lf 102816351084699) (lf 102816351084699)) (node (lf 876645) (lf 6936606350433440595976) (lf 876645) (lf 876645)) (node (lf 3326245) (lf 101160438923312) (lf 3326245) (lf 3326245))) (node (node (lf 1564823) (lf 8264925050528321617936) (lf 1564823) (lf 1564823)) (node (lf 1613957) (lf 113257751412814) (lf 1613957) (lf 1613957)) (node (lf 1941613) (lf 7969660049559096819724) (lf 1941613) (lf 1941613)) (node (lf 3391835) (lf 891820483728162884) (lf 3391835) (lf 3391835)))) (node (node (node (lf 11342520455) (lf 117658683621400) (lf 11342520455) (lf 11342520455)) (node (lf 91277957943850287122169870) (lf 123151745450008) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 133605092909203) (lf 972882532805312532) (lf 133605092909203) (lf 133605092909203)) (node (lf 16980598971) (lf 8117450179329202356244) (lf 16980598971) (lf 16980598971))) (node (node (lf 87970662170760) (lf 927841589735833654) (lf 87970662170760) (lf 87970662170760)) (node (lf 135801968418983) (lf 8265123222106065813544) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956933029609626) (lf 1062972119954849848) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17249050817) (lf 765703201487142950) (lf 17249050817) (lf 17249050817))) (node (node (lf 51131384569877) (lf 1080987068958376032) (lf 51131384569877) (lf 51131384569877)) (node (lf 8389140541) (lf 864786791604420654) (lf 8389140541) (lf 8389140541)) (node (lf 1990851) (lf 801715503818375176) (lf 1990851) (lf 1990851)) (node (lf 3424567) (lf 972886377069330480) (lf 3424567) (lf 3424567))) (node (node (lf 10805813393) (lf 963849490866536464) (lf 10805813393) (lf 10805813393)) (node (lf 1777863) (lf 1080981565829988436) (lf 1777863) (lf 1777863)) (node (lf 7584211047) (lf 7231952416195958210572) (lf 7584211047) (lf 7584211047)) (node (lf 3424615) (lf 8117540285406610391122) (lf 3424615) (lf 3424615)))))))
set_option maxRecDepth 524288 in
private def p29611 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42ee10090baa08314fc82041b5843206d2824c3a1209117a610a85e8a26f03fc0308236a26b055c899c7f10e7b208c39e51318516036406880868e9b1d340e4476990461da2897c04b02511dfe411877ea25b08041de512b80c2449c11b42898dca0a240f3512980d216b41fb512781b2035401543d987820f62892c5330df2152a7b8ce4b1ee205ec6fb5123a246124425284a11cf5448e891849b092e39f2891ce8b09563fa2243c3cf090d38ae7158f1d095638c2715c4a5094238aa890c3a301a240d288fc49b1fd544763788537222a11c43ee87df106620bc3f687d7219206e4258511b8de2135c289910d223307c43a4c7f9030a1e643a450ff83fa43fa88bc9af054e2b6a88ac1650cee11c427751138cfe0d9a2a7c5330a9d2a2626d84d7099a2a22888c6090c0e1612887c7f11043208c410510d8a6607c4289854aa21716942de510980ba011404351078d921b4435444878c86121a882c53f0cc60fc426251038a7e406487686630989121e08b848695072bec5418073140d440637d907921d6161287fc5330df2152c84283aea1fb0f342ed8584a1f715d400f823886d30e7c1b450f9821a122287bc017003e021a87ad0eb21d943ce022812b21e3006c04350ef8a7e14ec27150ed80ba08e2875c5ab0b4e1b92874c29f1705439e1e7810d090d439633f8368a0f31bec83c50e38dfe0eea870c3cf090d1c763f5871ca1bf08542d28234a1bb030c140436b873e0daa86dc39f0cfe0daa86cc16b0361435e2ed80a304e10a461d18290a1ab0e7410083b6a1a70a34868c6150c2216121eac3c107a90996108808b04c9156e380855a877f1c141df50cfa19e36740748deca19f03ac0768d5c8e270f142e487130422023c13243db8b160f6a3b5c58b0b8e0f04108808b007609943b583da8f471fac3d147378f1a1cda80cc5ad203143360928184a19716542d29094a193135c2a550c7873a1c1410483baa18b1c142ac50c38fe6430640a88130c5542fe3828209077909fe301839b053e030c13f50bd81a203f285dc38b21731bfc1de50b78dda0eb285ac5330dea11942a650b3840a0ef2858c3c10b160f5a857c207212142b638290ac8203023c13140fb8202073c07d50ad8a7608242ad50ab8b2216247734fe78b12163c7f3448b822e122a177c39905dd42a638c879ca14f00d40178e08a1030e5484050a5806a0f5a851c2f320314286015813d05660c1a84fc53f204200ac0b381e6a13b1e3c3b8c8330ee1389670982431c49426e3f79099905e1d0a84bc4dd2065425633d86790b09424e102909181a203fa847ceb51e0e090c6d14237842a08da80cc215203142361ce83bea11719f429386aea1130f2c10280ff00c6034c1fb5087840a040222cc54101ba1162842c7950feb1fdc3fa5083840a03fa840c1fd076141fe02386b3005541f633b816506a541ee1cf868720f3181c37241b58c86045c15d41b38366072c0da505b8aca416c2f350778b36015c1f55075848641ce806807520e31d6438cc82b0e3141be30686328e17165c7dc85951f9e1c2c7028ed305c60b7c1688e651f5e3e64836c10b20d7011c834c1a30251419e33f86e4a0cb1bec3545063900e1d6a830c6930bcd417e01780e9015141763d3879aa0b7200c41487faa0b317142f150578b8e178a82ac35b03cd414e1eb85e720a31e7c403c81d100d413e0cf80f5017d411e0c981e68ed7411c3b5504d833604a2385ced3007208342c3856f0ad60f0482582e31f32399416f810b057a3ebc1a283551e7a022c2e382650ed61c2c3cd880307b6194c2f3504b85a23b4a824c667028a0c1a3d7c7af208f20a43cd421b807608442c9821aa08b163c01f84ab07b5410e318862f0dc941063338145098540fe0f881c90a961d2c41987eca07b04e432c815b0ce240ee39f87f7104940e63058632a06f073c0e682910db20c2281ac60d052140ce1cc81370cb60bc4818c6710ef620cc40f41338cfa13f2096c133002604b2817c097017d40b629d855a8bd3169412b82f900ca08e22f2c5e90abe1792815c6b3025140a62e285e68d67042408381e688b3185c22c428f87460a3a358c6b10d8e1aca813c54108b11eb63f587ac90231b143158831106620423e8c8290f5d1e9e38587a68f6f20a43b5470d8e1a1ec23d4c5c70f6d001e00380030b8e098a388c7110fa11c3638687a88f6f200c2f34713882a1c4c3b7476d8bce1ebc414880285170e8c14547138e261eda3b1c76310561db23b0c8290ec14096086813089bf195426f8670a0471fcc397c8150e5d408609f8143005504f60a0813d00550ef61ce83bca03f19f40b684fca03b030c14d80f0a0371654319501980d208e280bc53d083611625cdc38504020ef21d7c395075d2bb608582ba95c72b8c193830f06462b92571cae317360c445764ae3862a0cac5714a5ba02e4064196831514b5406680b8b9b062629b280bc327061e0c945304a8d89b2135c2658a8ca02b07340ea81b0a023073c0eb81b0a01b083410d4f95a01a40447ca500d85aa4032805c2d52015404e36786c702d60da2808c2c705b23af27cad00d1f29403e085802b0afe0af2806c2cd05be3aea805c2df1d593e5676382d11f294026030806503cd278614e82a713c1401e0238130a00b0f0425183d4a00716042bf807f010600aa800c1fd0759) (ReplayFast.packedGroup 6 0x47360b681b08e971cbc3a550db82d6436a8e5c54f226744cc0ae51c98d921b4435751c78bce4716395880ca387197c37251c18d060da431ec63d0dc946fe10091bd8e060ef28ddc20121b146e63658290a36f1e548dac7f50a9d46ce343836aa36319f429086aea35f05841b98186a35b0e0437683aea3571454375854ca35304cc0da90e4a34f174413651a58e02440a8d1c6fb22a5468605d9180a2e71bf48b9516d8cfa05b48b6519f8a9e44cc0ad519d881e11328cdc6fd0a52451a8ccc28b0522184413851698a521bf48b451978ebe1e928cac3ad2282056a8c9c13d06114646065844ea31f1a24280518d810a424a8c5c465054e45328c4c29b018645661d7915901dd461e06780fe8fbb1f743a0518582ea13fa8c1c4270881460604280faa2ff034c07f517d8e0642f421d906ea2f7017411b51798bf618ca8bbc40301fd1a6634c854ca2eb169411b5173840614b42ac51718a5215628b7c16d09fd03e60eb80f8a2db106c27f516ba0c6179a8b4c2090ab1459e05d81ff22b5459620f80a4a2c7034c8b0c0bb01f9440e1019102902f205c315515f82ea1a2427f46b787da115a316c3ed08b61b6426246278c5a1adc313515d8dee0eba8adc0d301f945663988794a2af034414751558df20eba8a9c5f5207145460b18186a29f034489c514d8df20ebc842854ca29719f427f48198f2e20628a4c503228f081c2ac5145a1321cea8a1cf6309423d6289dd13b0a9d450639f8794a27f058c339847109dd44f6300862aa2771fd440b51398c1a0a3a895c617051d44a630282808e6703c4399862aa23b1c443d048018a961a6634c88010fdd408e81180f0877f0e741df5115817606b2881c52b0ab144063a987eca1eb016402d81e6a1bb16542de50d383921d52399c7331031432e305845aa193006404350c58b2a442a85bc3fb098942961f684c4a143163c7585097892e390283cc60d051941d608b864305794186007801b0261414e05380faa09f0854880428987460a2281fc3a1214140f6299903ea06f0f0482950338cb2447280ec3a321a5403e10a90f4a00b00cc83a500189aa40f241dc215225520e610a9102906f1bc48644835864240ca419c58920c120c61909096905f0864807482d8a6a445233dc67b20f11c4e047871290570e6c86e48298a764312411c215219520761ca90b687b70f041ed481b87824292080c5c90201205638186329027074481b47f78086413a1d8c39507610986108826084c708441314419878a10623f5c1f920391536299854c87d70f0c1f542f187320bc2112c20f0449088e107822285030e6c1404415878a1052176c39905d90d461cb83508fc30e5480043ad872a0eb21d5c39507550ea61ca83a887af0f041eb4799807e40121e9c3c107a511de1e3847687cf0f0c1f343e987860fa2239c3c708e511d61e38474889b14e422647358f321cd23cbc7990f2d1e2e3cc878a8f071e643c147338f321cca0e4c7f7039104163fb81048e8f1fdc3a347c18fee1f023c6c7f70fc11cc63fb87308e7f1fdc39f400d8f1a00323afc78d0ebd1cae3c6872a8e3f1e3438f47e98fd61fa2394c7eb0e511f4e3f587d2901f205440947bf902a1efa2cec8230b391f6641187d8900320bc41647df905e1f7a3c3c82f0f0d1d4e41987528e2b20cc38a47dd90661f723eac8330fa91eee41987ba8f0b20cc3c2477b90661dea3ffc80f10351f9e40787e68fb7203c3ed47e5903a1f923e4c81d0f911ece40e87b28eef20743bb4727903a1c9a3e3c82b0f8d1dd641587748acb20a42b2470990521c223e6c8290f991b1641b86c48ffb20ec36247fb906a1b123aac8390d891d4e41886c48b3b1ffc2ce4751900216722b2c7fb0ac91d3e3fe856483931d4c0e4474b8ea2072239ac75503911c863a781c88e2b1d2c0e441058e6a0412048c7210121003638a800c8e1f1c3c00647098e1200323a1c1f10a6615343f7882f0e8605840c286750fda20cc3c282d306a70e5c1a944ef8a6a13ba258c537096112ce29b84b2889f14e42274413878a104a20bc3c5082d10461e2841088f30f1c23c454b8a66152a2a3c5330a8d15262998548a24b07f48925113873e444a099c53d0265156e29d855aa1c70e7487143bf84120efa876c21521d943f610b90fca1cb0e7c87250f9879e43e2851c5ad214542d60fd90b4a1031be484050bd840a42f2245c643091541161e09044a0fb0e5c83e5077878641da81ac3a32069407e293901e851b0e8c146429387460a4a22ec54108b909ae10b826a84df085c137426d842e09b227cc53d09f1109e1e6842695db086457644578a82115a22ac54108a9116e2a0845a860b0e84182430987420c22185c3a10615120e1e7848286db0e7c1b64367873e0d9a1b2c39f06c908e610a8238846b085411a423b842a08ea138c21704e10ade10c82b68577086415d4485879e1212119c2150465131e29f84c6898b14fc26244c38a7e130a181c3a106050c1e1d0830697370e7c5cd42bf84320afa15cc21905710af610c82bc84e7085c13943f787960fda244c3cf091112fe29f84be898314fc26043b9873a0ee21ddc39d07750ede1ce83b68aaf14ec2ab45018a7a140227ec53d09f913ee29e84fa89ff14f427f45558a7615522a9c53b0aa5156629d8558a1f70f2c89450d7842e435a2c1c58321f5)) (q (ReplayFast.packedGroup 6 0x10fa55cc50715714a76344817506d5465e2e2858b232d419e37d906681f3072c07c4a19a542286294cc057044549262d28c9a8f0f1e1c1a94d6d9ada0b441698d669adb35b41718d7e99d70d5417982b699cf02340544cbd86aa0af2658c08d0b8a1052654c5c704c9326e1798238992f19fc3554c9385e60aea635c0a101460daa3bbc66724911db604685c50eda10523b2c7770ec9319e11f900c98c713c487c46e38082494231cc2c10dc618e467582cf18d518e616086e30c720b442558c628c73164c020863918c60f643d2875f18cd11e6081847898cf164c02083a1073a4034161823d0676319a31cc2cf0b2601041d0839d07b21e943af900d05ae08f419d8ce688f318e423c4c7b8b2601041eb4c558f2e209a160c6e305824a5464b4c3f834604b22f3c5c70bcd0b1608690068583324c61f82c518aa0e7c1ce82c12532326a162c2c519251b8e63d8c3f253a0e7c1d0839d24264b041c78cb1193e315424c86d7073e1b8c367839d071a06a480f8cbd0d5210cc65484e716b14b0662a82e119354aae3b0822298f7164495592bf05c631ea8cbc3d920a2178a63dd29d18f6125c62f804118b608fc8cb52bf873e0e8490952ab873e0e84909906385c631aa419c5c710651c9683185e28e331c9438c8074a54b1c8c3e884148e1b1c3420a476f8ede1ca46634c5b98b60e841d190df04ae4aac9528c97257e3152952d2ab18b60e841d190df04ae4a949608c67059e339a960c2d725814aae1d08c5b0746169495552c185864a9463152bf858a4a9464952bd806a0f648548074a5274a4c806474f8f5a1d3a95dc71f00ed4ae6190833316351c863bf8720a56f2b2414d8acea56b0e7c1d0810b057d4ace81d8156a5630a9c14f8b7ea55f13c424152ada3de331a955c23b2553003c00d812ea54f0b4467552a5873e0e841d182b9056e15cc00d823aa547022c05442738bb6028c13951b58b9210523c0d1b50f014a8626a84dd1415286650789a709a62862838d071201926664cc831b1335105e04785c9082d4a7e04680aca53b0e7c1d081170c860afa94dcb4506322ca2645c39f0746469a62dcc5b19154a660d1838ca52f47140564cc7811602b2662c7270eb5316e62d8cc50586331c94ac3a1073a0cf2949c75d0f460f5a948c1a5200d4a3e04b826aa51b12d487344778c72040c23b528b808a4a26086812e98b70e7c1d0921305c6316a943c3a107460174119525789aa495a942c37f10394a0e3bd878ea5031bdc0fc82a722b149fe020919787a6465c806527d842e0854146527b88fe131a31ec6410c7949e673082e31d9d49de3809146a4eb1b2426252738d9640b2938c2070ab549be0e79026a4db02740498440a43307ec06292190a9d49ae05d81ff036149a60ba868909f9499e06680cf005545c637e9170a4cb082441452638406155a930c207205947660fd846123b1497e32e813b05e1497614891990d962e6a92dc37b1665496628a8186a4af04e432c84b0a4ab3b746e5824d1ee5494e22f8a3ea4a3164c1ec46bd8fe21fcc410880f0ce21af4311507f812e085c83f52438642490a927c321026e493632d82f0a497135426d8bfc954b2a945b6850915592a962838515154949260a284c6a33f07dc8cf524783ee056a922c13702722c82921c137247d490608a811103cd48fe37881f709ba467a91ec70320dd48ee1cf816b03cd478606d860b23c148e60b5836aa46f05b421084fea46b1b1c341868720361612918c22705252fd69188bf4a46702ec07d4bf5a2e616ec8d089fb93f6308450e846117e927ee4fd846508c62fc24fdca1908be27ea918c5bb22e6459c8b252298c2e037422d5165a4522dd20b4c16901ae4592903c13b240d48be0cd86b2a45b484c7ca522b812e4612914cb7108ca274a913c08501fd46162e8826ea1b70e2486d515583fa45528b6c52322d9279629786ae8e9705ac8724745861e2792397c1630a1a43320b9c17302ea46141b5415381b208bc14841498e9603ba078c1fb0a6603c4396872f0e2a1fcc0a4854e81cb010c05f40e382c20e5c0f680e50306038c07387210e7a054a072c7450e821cf438a80e502a548960298224a413185c9045223851648860ee830a8bb31764138521f8da2198433390e709f9487614582670279486e1579126a433113490bc7bf0fe54856155830aa41b04ec906521382160ada908c1450989483e1528adca41b14dc1cb865d055a0bbc3c187fc8d331bac34c520ba24e0a42904c0dd0521481e32e82eea40b116486b912a82e7108c0b984fea407106c36386cb09fe48060eb9026a3ff0cdc84686c90d9647ca8a2d145031547f639e8720a3f70a7c58a51f98ca62d7a817c047205d47de02380be8fbb1f740c347438a2a1d0a811c073204513be0b184eea3eb075c27f4769844e0a3414586d90ed147ce11382910ed3077418442538ed2094a895c0dd225547c605491ef8e561e928f6c7a507ad47061cf91c09fa739cc2558fd2a3d743d404351e983ae03fa8f3c73d0f220ec28f2c3ef08ad44ce0f884d9024244cc88651e3a132061a8a6c1fd22994616137826b0bb646128f0c3ef08b5477e09e833ea3bb1f7c3f751db8e8e1e528ecc0c501dd475e3ea87ed0a9d475611782af0055474e38190b2a13f02dc84f51d182ce05a401551cf82de079a85cc2052171) (ReplayFast.packedGroup 6 0x46dc3f053ad8ca22d729d5c20521194ea65a282a315b94e9e02a8edca74b2d149d1c2a713a5440633b9100a74347ec4e94eef86de274c5258b2916a647e409b853907160e1c5558eef166947e68fc8b78a73f15a42b39093273b45fc30c539b96c219345af5399834604a49cbc021017d4e5632889c8a7274e4c14f829d13894e4e58582a7137d4e4605d8392a71f2d1c9c6c2a713a94e2e3288ad29ddf047c071410182023bbc36586d30d564e267548b769ddf1b2c3698eef0d561a542dc8e9ca21f443c2a7537f828a4df61138308a6df048c55052cf8e52339a930c2a5135142ce56c8a2b09a62b52057c65b0ce102ae32d92ce800702bc00180aa9dbb00d476e4e9d95be3a7415190b3168d496e2308b50a15344cc5ae4eef8c3e3b62773cee7138a0a8c4d74ee7854a0a9c5674edd80ea42a440d4ea98c9a2dd274ecadf054a2752080cedd02020b5476a41018b720402348c0d10515040636986cb0d563b7492d8edd02020a8c1bac37f15bd04062cb8ee71dba1b2c2fd81011d3a0dd485f83bd040a1a441528247132a273c6c5840b1dfa13744e9469195be2b644d786910d2e42d423286238fe6203c31143758d962b3c14c82a5048e2c2c4e28d8b0c2e2ce42058ef724c2117c5a041018da61b2c9b98ea902020ef40e5836b26de4dfa080d3731d5215a42c386d3159e2d1c14c8375161600d430b8b450c960f643cd87b702023bbc9be929d18d6109a9bec2bf26fa2cb29c3c29b16252cde9c3837f06e22cda9c3cb2d06f22d1a9c2c0d103fe03fa1e2c08d07894e0e54b829d15394e06329865116f14dfe15f8acd26fb0d1c762537583fe06aa080c275050a040475453738ad2159c9ba43758ad2159c3658d8b00ba45ec64d828526e63b14754837526de0d1c1518b2ca6f707fc07b537995be2a541c08acea6ef0a845a1525b96ee0dd41bf838316862e6c554437596ee2ccc92d8375225a2d0a9bac285046e006413753738da60d9c1b4828526e3027c137536f877a44b492d82a5040a4db64d489c306f6275292dcaa924b62dda15fc56b0ace0bcc64d801b057d445e05d9117225a2b3a1e2c2130789472e0fb91caa46b1b4c91a51d5843247528acc1f922b140fe2bf903ea3bb14148ee46558b121952943c03b07ad49fe2c9927ea433118490c525983e249620b9c68902e546260fc9188a0671344819474386f21d0a807d287201d4d869b08842a68712841ea532f8b3e4d0a440c1f111012a26544932ea633142498c51d789a2475a9b5c0392019419e1cf9066a6d300ec1ec518b83f6462a89fc50d227d20de299883690631bc441853678e0642329a0c141268149ee32f927aa46f149491b51ad83de46b28d5c1f1235520a610288288203084408047e18df21f829b2c0d32195407e29e901ea6c7072c0eb80fca6c30a5c45a535f91960a5445a535d871e0e4c0b5836ca6b7022c2e38262a6b3107c06b8456a423199c90853578b3e168437253558cb60bba9a9c09701260a3a9a8c43901f54d3e0b684fca69b080c2aa534b8db21b4c3229110a68f1a049a3534983aa07340d6534782da11ec29284fca68b174c21353438b9616542c25341845a0c2299fd33f1ac7358c07480ed1be9358e6b180eb1b494cfe7c3933d9b9e039c705533b85c60b4472a4c2d98b6090c11f8c2ca67318f415e53378a82034c0f3533583ea055a440c5090a9521fe43f88810b094cce0f781f903ea26423e7c7e50f9d305e2998537182d2ac65588125023e2992558ca2502462ac2998c4710a1a3a32997ca8d15222a342678c16a65b3a1c1718ef4a657183c2c253298a3e106c90185590396073c27f86d3204d4c9e06284630c02113a992c09704e14c8e36586d30d514c860b083770de207c4284854b0fda1fbc3c2909920fa0b4c0c2531f840e03f298ecad300e6272298dc20107754c660b19314a3bb132c41691dd0a914c5e0f88184a62b07c40c351af83de46ba989c2a7139d032606280c90e4602a2988c31b06322a42987d12505464c363fc87972101475e37881f723ae495a985c2e305a6325223bc4af08ed40be0d1902e95f301140974aef95de2bdc22f8af8a61308f419f47d58faa207a983cbdd180e11845025305834a04b2093c4d3024d33d61688cf4a6070e243565301834647da97fc79b07b14bf608592fb808e04ba97cc09704dd4bde5ec851117d94bd60ab92f3a2820eb2978c50f0a2a300232ac6930ca94bbe0108130a5db0084008812ea00b014c80252c18a7614f496052eb821604a2974c44b25bd4b9e02290f1025d31962e882708e1f07f437c83b1210a449223ccc6505a231620adc73902b50f161e2847902061c3a972cccb21f634a28f6c03b015a1cac8f652e38ba217e223cc4e708f14b8608582bca3df331c8f783daa497137492552df80ae166c1f4470f8e221c3a96ec1f70de2152c887d10f0ce14b6e0d3812ca5b344d42a552d7866a4002602c1a90d55300e22f8c02957f14ec29e8abf180a142460450378b1640da96ac53d0a824b4e05185db084d4b4600c80be8193031c0648708a59f208433852cd8032109a965c30b06794b26025812ea58f042c09747278e4e1c6a860d0c107614b1637a8465218642d21d5c6f7075543068608792a0e341c403d52c38a7e14f4086848489170f3c24552c18d4e069c29852a18b9e))) (q (q (ReplayFast.packedGroup 6 0x2d22793c6cb272a0bb49d58205077a3a741c380b301a2466415f86df01720e2c370902b0c2e04045538a9f08be4cea74ec56702024e5417681b7053202ec3658205077a0dbc11f85691d3a186454b8b171622034c28a939f22f6426c30f8f27080610c422b509b83e2029c171909a9d3b4e5417680bb167f1b2c10283bd07222cfc6c9c0d1017202cc3658205275615b437086df00fa00ac8ef91ce967f08149cf4775a7e613fa3acc2050d964eac06893e124b90bb69ca8e9d020206dc12593950eb22d0c5b7829516260bb459f836f0eea1f8455487951e2e1fd489293d916e90bb65a1824d047e092c9c882ec8eb3093412582a3277e2d043ac93911b261dd6068856d0ace1b8436f81ff016202dc0c9838903ce4de43ba475985464efc30b8b3908be08fc59f8b4701761d6454e4f178a262d726c9ca9d0dea2cec89993cc967f1b4c36586aa85db0a5458986f903fa2ddc053856d0da602ec55483810a2a0eb43c887950efe1d1c8d79259166606f40af836906d602e4155937305da364c59380f524351d661c191ab0fde426405392592632058459f8b2d253a4dcc78b41b7a72a2b6c36581b727561d6474ec2070d964eba3acd3bf0c2e2b4456786f7014e2b640fe845f0eb22a54a06940f0fde4264567837d15a604940c44759a77e03442b681ff016202dc9bc87588eeb50148cc4759a7920c3c9d493f1279906de05393951d3a02ec54a875915b21b2c10283bd06de0c348a4939d00da42b42648a2b03d6047c8a28158831306240db818a8eb34e540538e9d020202ec54a86cb040a0ef41b781f10eb20e1c566816115ba503498a90990fde20dc5694759814e2a543658205077a0dbc1d28adb01c215b42b485870ace1b8436c839115be1d6430c80d3016602e407f91df22f64cdc1ab830b067d1d660f882750c2e0aa4568877508be1d6484d803d20193a761868adb014e4e543658acf277e1bdc30b8ad11d3a0dbc88b8a9503de0eb43ca87f50e8e4544a07c45f0a9a50362898ad2a22f03442b681ff016202dc9bc83389d3b2b6c56786f7061a029c9ca86cb222e2a540f7837d075a1e543fa874722a22b3c54a81ef277e185c56886f70da61b2c22f8e9d0a9a140c357515195b2451c28f850322a22b5a9d7d39d081640b288bc6cb222d4de637086df027a48ec0f3919902ce08bc0154e9d952a2b3c74e9379275e46aa9cad2d1271606e61529395241d0576326920e82b305740dc8158a817049488d5409837a06129c5d38b15b94f8636986df0d961b649f18288a13714548d5909b031549869308a94a6ef4f8456d89d1052e2c4a773cee715b64ddc4e847438dd61d0a60dc4d318353aee75d82d31c2d26ee16d8e1c936b26ec4da89b988be26e2528c32d14a1501e19a8a6aa80b019411c4d7b84a209146bd4ea19c220b4c75053b38ad2159c85e93b301f946560fa9194a8032a24a0053e7812a4f9aa01d075061550069e88c0aa7ff148c35453fd94da2f3426c8bbc80d301a411b53e380ca4f8a9fdcd89048e3a6a9fcc22706794a0e0298edc97971bcc0fa928297632ec42308bca98ab0eb462a8670a7ef135c50253f5a7a2308454984d918150d6e0eb835b05154fce0ba816d072148761ab82bca437486c0ee921ca4371b8436f86d903ce486c18553f183ee137409b86f10a9e1fc49f6c73d0efe4d541698156a663047c998520da41a2d929efc3870c9a2dda9ecc4d716b94f465ae84d716dd4eb632d813721a5040608092d1a75a2dd2710c6f103ee13742a74d8b801e4b42080c6cb02024f446c593ab0b7238829eac2c71d813886205920f1c424f549ec4d8b8b72362a9e8c10127be16e436593ab27a2483c71093ed1da94f7e2dc93dea7df0cb41938a3ca7bf04046c553cb948e3b162688a429c434f44196920e9b174f2c9e6410182024f7c2dc8d8b0806102c85693ef010201f419f92111c42187c77990b327d60a649f883b30ad2159c06890bd277238747628efd85a63b02710d0ad1dfa42cc14c93eb1c424fc69f284dd162138861d985690ace034485e93b91c423b1664d869106aa4c92710ce2105a63b129f7d0ad27e2187c9f78ef2a7e342b477e93efa41e4f4419f84dd09aa48445b14d8b87664e7c9f78d8a9d2b0b4c74a53ef8b72483c9e893ed8c3e4c746c34d8b9b1616e490793d1263b194498e53eb94962dc42698b66a7d30a944e453e7832602fa9f0d3e105320a944df5399808e4e629f2ca37053228aa111c76304451d9e3b387ad20ed1d96111876505514f8e17c8238a7c326bc14f8ac8a7bf16e41a153dd806a40da8dbc1fd236d4f6e14f8a36a7b33b543378efca7af4f5c5a25283a49e4a0c1d653d7853a2c529e5d3a927963b549eac61f1d9d0fae3cd87a707d54e7610385690ace42bc9ce4d85806236129e9c81f104e1dec3cb82f103720eb21adc35b013e46629ddc1f527754f464ca82a514554f3e14e8b0ea79b28ac1518a3ca7970ccc19a8acea7932c6c1518acaa78f44d42a753c5947a0a9c4ca53c38246055a9e0c54f024644d2907d20f13a54efe9df829d05462b229dfcacf05322c2a854d0a915514ef608f91caa77713748db53b98dc21b7c0d1902a9ddf4e8430b8eeea76f27241538b3aa76b077407b53b381a61862965c0d10d2203fc9928355039a4b2a9d8d125275f42143f051b78df2) (ReplayFast.packedGroup 6 0x1bd41a68617284e1e043de86cb023a07dc2a787f110421f0c1dc908d03960804854836f03ee153c3f790990da617ec58e8b2113822a648eb921908de103c2808b2309ce13ac08f81848f87509c3de830d27e21bd40fb854f0fe2208459087bf8cb219c23dec33723fe089c409434d869a1b64a1394430c2e1e045258b7116521bd409b83131c5a2d7c0fb93c0869b185ca13834d0f031e045a784630d891e0622f8465231a271a1a6d4270db2510c30b8781242e291c5a78b25273a0d34362d18d139d0d3632d8137073214e437786d30bf603140f993270f7a1f0c3df877f0e6a1b149aa815f069a0aac5988369070e4e3a90bc781284e1b64a218617231a1bbca279453147e29044ca92172435514e37781f70a9e1fc43f688210f7642a44e0932716391e063c094518ca22d6a3c0c4ad04ea509c11e93730f01513ea158e2d14811e0636c942728861e04a26c65114811e0637787810ca22c7aa25c86910d61612a24c8e511ce1612a23c8cf11a21612a22c8dd11be1612a21c33726fd510646988d50b0950fe18d80aea40f197409d86d30db21f643bf9206a87b0ac41b4543b81561fc2a1cc2d31d8550de26e813905c24f1a89ac4d903ee048489a910c80cf0fdc033830aa86b136409c91d709364f1aa19c217042a1a42a18c1f70dea117c5a99001169550be9b78a41024a288aa16d0210989481e258920708de0aac322542b89b6135c523521ba496486c88681f70a22288c85d8a4ca853138485654278c1a185406385bca84b2ddc85d8aa8a41f483c5ba542393a60a6c58a542182da1222a0fc6510c9a2bf29f0d3e115b15076328939aa77f4efc54a541b93920a5c56953b9a7722b7a94cc4c5253212faa0cc09b04dd505e58b8adf052a2d1aa0ac50103aa131a8cac13923294eee19993baa8272b745a28295162950461c08aa6a2df07ac8005137a2f644da293c52722dd503e1aa826ca81b2d7c59a851302c21d242a453f38042006c06f52b7a26a1522585cb0b256e271414a89bea56f26bc585d2b705420a5c58551ab828a0c2a0aac11f070646ac28a87f10fde1cf484c8155037a4c5a063c5b5018d4f864e7829716214f664ca8297146d4f3656e89d3052e2c529dfc9a9052e2a5a9dcc9d5052e2c5a9d9c13b09614ebe3539264a73f047c0918abca6df047c9b7539d96e20c845925119a23215329cac46508be271a582c6f116094e4e99d8efd1c39485e90b9326a71f19345b95387939e0a7c58853738ece2a3298cc1370dde491c98ac73f104a02ba8b0c1ff22c14bce28f8552a55714541c093b0a53304fc244525d826e4d5292cc6f10f0145068a09334a49f1964259478183ee1e02925c6f50a9d486e37a8546a41b148427f4b1986e22c628fec37d1531477e1be91b6a39f2a641c08b2a8f03493c26e8780a2a34e4c4e88b13a70e2d0a389c713277e2d0c14a8b12818f16540635149947a28dc14e8a4897ff134c5ff5145817204f21afc6e10dbe1b64185835f03cd42a632d83210ce1031e2b780c69c5b136426e8b5e889f153c3f887ed0efe1eec2278e2d16a541c60199070a13747f40ab504783ea047c1be92f302b140c608981e69fa3117c9214f2796823a7614e8b109c6705141844e2da49e2c72713d2ab0ead388e59c82a7138d031e2dc80c69b271b8436f86cb001e00640308065017e44b4100904693870ab44e1480d80824a4a003c5c70bc6200c40687b70ebe001c8064b3f8c964e3a546c59b253122de818925e8eb30734262444d839a40b20dfc2ab075a0dbc1b441b796360a9c4e040c7a72a06dc06382052765047692593ea82030b4471340c983de0e0440e40c78202031c126824b036e4e540648b43052a2c4c068931f16de1be407e8a4903fe42a2064c24d04960a8c9df80d1263e2d0437a80fd147a07fc54e91331675031e0db9395020208342fd87130c2e034498f8ad9116e2b6c5678ad10dea07f422f875906de0f7407e8441088e28ac0ff840f0a062a542a687ed0fde1eec84c844d037e031c98a9317007204740644759a72a06dc38980d115b603ec036931f15b21bd45678759074e03f40ff8a2b152a44cc5694759a72a06dc38980d102022b6c30b8ad101f64c7c56c845f0db20f7407e8fd1039a100c205927f1fae13145464713a77e2b6a310c45f15b1100601c82bf25450bb601c8003057f331480641b7a72a15a42b382ed036e100415f861888031b2c10280d3273a156485684310802115a15fd19b057e1b2c10283bd0722364c9ce42bf8d9608141de81a924c906de1769395057e2dbc0db86cb040a0ef41c58aa906de029c78b83871666058498a90990fde07c45ae883716e906de15f8101036e08fc17686cb272a2dbc10283bd04962ddc3758621155214543ac8391068a15a42b3861901a6112497c86cb040a0ef405c939f22f629249dc811f1c66388c21887131c591d6615f8b6f272a04040db824b05da2ddc3758b3f0c431b2c10283bd0ada15a42b386e10bf62e6c05880b703262ccc3ac86750c324cdc09e9021241a2c9a15fc2ed0d964e5410283bd1d3a0e2c0db82990202093412582bf152e2c4458786f522664f9215fce9d0d964e5405c80b305da08141de838707164eac08081b7049a092c37086df0c2e03448cc902b057e3c9c99d862121362d6c88bc65116e1426e22f8a3f2266)) (q (ReplayFast.packedGroup 6 0xc49e693bf27c21bc47628d93226601b45514d93a8362c3a551c0311d8a4f349f0944f26ee4efc18680c7025a0cfc32693b9023e2a8c6c98e1f1af2093407689ae9b2718242fa860b0c0e1b8436986df0db2138c1ff8405028a1ddc1e782a9061608dc82780191b2611ec9a284409d8b4f645154aa3823e1bc498e91ca8ecb1d942764a9f8ca2292a522ca4d0c9a292a521c16106ee43323c0c1f709b2048c28892d88ef307541b647658062209c3bc86cb0eca4eac0188781040a290c2b9861b0af21864069825b01fd1de63b28031148615cc30d85790c3208148b18765283a466c365876500621bbc10283bd06de4eac186877928a2137454f874900a22c7a521c0311d8a4f5c52186c523ae2914793876523be466c55151df8062192c4094a458062186c3898a4500a313740fb81370dde01428ebcb09053a2c6a762c7651d8a466c8fc8ec50eca466ca0e51b78b9617e254fc4dd15324c649f8806d08be03fc0698a9e9d8b3b1485d919fa83a47e2762c6cb0eca08141de836f27560c347628b7116be2aac37a8e2d0e913b1637786cb0eca08141de836f27560c349b794511c5a388c7628eef8ca22a82762c6cb0eca08141de86ef06de4eac18686d3163a1d2428188d511a64cbc3544e239c5a19345b0874915592cfe10a821906092c8e2ea92f8963b07ac2a587f10fde1cf484c8b19a812055a3fdc537227e19cc3ef87fa8b3f167c2de4aa3968e0a7458b47798f861de2522d38323421d92521c0310d961d943bc87c3104f204c32893d690272c3c14e8b3a8f870cdc9d547798ef219443c0cb1505322b723a4c1f7023e44d4289910d037a1d223bccb0f05322b4a309c61326551d9601893a10ca22c3c14f89c8806318340188b5d0c1a00c43288b7487cb05141f287768e3b0c9409d469187062a720dfd03b266900c6a138031037e1a3e04290ae8c23132485641bf837e13b6a268a4a827707d409d41bf837e13b49d28651276d13b601894270c2e1ef41df90bf061a3bbc85f83bf061a4914328836f13922d2429c864d16c242ec1c38aa126de038c59744eb8ca251020dfc03109c206fc9d293b700621b2c2a98529167d0f96321830a837f50a4018413b823e0df497a40318276291c0639427006204ec5a0931307ca04745b8808501a2185430894450da61b6407f80fb039a13ac59280d101fe072c07d86f7016606fa275c22706161a441589324889f0ac418543e582762dc4a13803116824c4c04280d10dee031c30a8611288a1b4c36c83e5164a03fc07d81cb0166113c0dfc65b026e0ccc0fa8835287e087440f882723321dec3cb81bf05dd113e26d8b5a87cb021411381450d220c2c158932501f50d7e5208511149904ee09d803106be113c1f28ec51495113e30b925287cb28f40fe924b0fe2208437a8a4b148619649f7867114950d7e09d835f289e292a1afc13b0c2e494c018813b278a509c36c86f5147a292c0fe924b0fda0d7c186831b26fe28e21afc3951496021429986d30d9617ec8db836f06be28e432d87530d1e13ac526435f8db2089c719835f06fa288a0dbc3cf079612fa09dc1f70dea00c430b813b0d8a06dc922811d07ca117ca188b391c462d4c58e806d01a202bc07f8825104e07fc3fa873f0f2e2a7c892815702fe1f821f2c1b7023a04ec92280310d8a07dc37a93c709da06dc08e81f724961fc4410813b0dea00c4362844f236e02bc0fb9437164106de7168617284e00c409d81b701a21b1437a808507ca117c07f8b1d03fe04dc54f913516911b1695c929a87cb07dc09d86f507ca2ca409b93c709db048c5af43e583ee492c3f888210c2e509c018813b036e021437a844f277650fc1b7943301a21b4c36f88c723fa2c640ff923b2472099c07b80b7204106de9d281b706420f92275c6ab0d5a12ce21d80fa889f1bd40578b1a87cb07dc37a93a51c4606dc26e845f2876492a09dd427044e00c436c813b1c6604741f2808504b90f969d293ef089d04eea1382270062184430a8617018e1b4c36c830d07ca047422780d1010a1a4409d845f01fe03eca2381cb264a4b2ca1e413b861a1bd409d835f844e1a44042943301a2184436981ff01ee025c99280b706be05ac9bc82f506d20e24258d41d11cd04ee0fb84b1027204ea258cb3d23be2a8a227c1f70dea185c9d28e2308be113c15391b7286e272a227c1f70dea2cf4a1a93b687cb509c11386110c2a031c36c814506160aa41f1d041069b0ffc3bb42a984320f3c321858482774dbc9e34031869a509c3de8031148e2c945b8811d273a49143628a4703e61bbc3268b7321762a9c028c11f262a055a018c34d0c2e509c3c087bd0d960e9411e82750bf614cc37a803116ce292c5a993eb165204e40fb83990cba153c3f887ed0fb21dfc3a984b1096611bc1f283e300a2274c3b293ab061a497a028c5330da617ec06292190e2a103c276815f0a022daa018c6f5069a185ca1387810f7a1b2c1d2823d0c22185413a80c70bf604ec07093ab05520c343bc871d006228e4a258a4309a219349038a4d0fe242ec92581f1144500c608e81f7248a467c9e3803100ea014402a8053089d04ee37a834d0c2e509c3c087bd09d614cc36985fb147e28e44ca8a43073204ec32d81fb018a13442a792190fe21fb420787d90ea61c5425884ed02be11bc2808a4489d7) (ReplayFast.packedGroup 6 0x443e0fe854ea1d31bc432c84d1221d2f1608b848897272e4c4f9832d13352e4e1928327134d1d663ac902c93c7196c18d8c549333164c40647458e8a2664199832113c51d163a289f2971719343288a089713072c2ac4b8190be0a7442749ed840640b24eecb8113da27725c0cb81053e0a6c5e24b8197020a9c5c44a0d93b627ac14e8a0493db27b414e8a0c93c32e2c4f08bd105362e4a4f0c9e121d12e2e50e89e113e52e1e5468b9109a62e2a546c4dd09aa2e1a3b1c2630ec62a3290ec2f506d9456e6e792d91f8d40c66b1933c979f1b4c36c94148dcf1b9c5e74c1b8dc21b7c36c830b03ce487437086df021e40c25e3c20722b52a4e76c82d11f39062e5e38a9303164acc2688a8a95272f1c9428c1b15252f1e5e3818b25661344533829d14a5062e26e84d503152f1e9428a9309a62f1a98ac0d308ad31563798c5480d7033c0355073806641ca989c58b274d4bd675382771d353d260fe81f103ee2892792cf2504ee3d2296cc14b1d092c7637a8b1ca56f07349da4a93a56e2a4a965c01d0032003c116813d00d54ade536829d14b14ace5478a69053a295281fd341207d49860db942c9c4707347114ab394d207ac55951db8b1a41c25e3cb8b053a2f1a0c5d261170d05561be815523b6062a94dc58b1db9060e0f7837d02aa476c0c152458dc21b4c36f86cb24894a166108bcd053a2e42930cc15053a2f0a049c0950126079a92fc049017d494e007801101bd0d5e0898357056d4916875823aa44746941c8521b83ae13f290bc125144d47a60e591e8a42b0514154830aa40f075c1b651ff89ba136c5dc452d8a5a49da589c1cd162547e619984db0311475e26c8513256d440609a830aa19b14cc8808880a09f034c913503d8a12058c81e4f2789ba477a78bc5d504d93b1695986709b2f1b4c36586ab08761ab2532c4d714c9365689a81bd0242446a58cc32127e12a6e09b93ec948b138c20648df842e085410c9222903b4984554472f86fa1cba3e1cef3047e3c7a3b2cd95049a3a620aac1ef06fa0eb209dc21504b9031e1268d96806313b401881550eca2dd406387c3209e081c09d881d234a2aaa40ecb4516be0c940c4919b16f11f0e0aa8b5f018e194c8b48b7889d715cc2bc861882ab031c0aa941d0062466c3288b3b161e0a6c4e44189824207d41c08517103a1e443ca873d0e8e2c620aac0c722d2507209dc4c90ab5031e3b281550312031c5248a47149638b4520813b09d6291452644eb947a07f428888370ff21e5c9f792848277290452386f1144644343fc8797147a4fbc1be87e0818f06240aa8031018e504c09d91a1155504ee5a28b711c5a2d7c07cc6f9064a3c9a063c18902aa1d94063941d09d62dbc5a080f9148a2a9a07cc8dd11be444419986f303ea0df41d687950e8e047c7168b5b0276411c39781bd027201b45b490cd03062d8c23d8503014e03e409944eb82aa0624a0e84eb0f86291605d852f0bea111c20480fa8f8700c48d087128e9314bc2fa932289d750740c4815527de13ac3a486f109ba07dc36986cb26de3c5c1b791fd026e055c39e87f10d5a140c2a547498de23b1454e44eb80621d9437884dd03124fbc06387c3148a182430381550da63c5c1b78a9b0e9213aa54dc37d06e22a6a78bd36f09ba07dc3f087910f2a1cf43a3815702b206f403680fb014e060c7774a4595520df478b93b08f871b4c5a188cb119a2a743039111023e1f0c58e851316751f0e1b783770e922cb23c0c307060a050411b474985620d9c9b883688d6b16ec1a1418982aa1b2c10283bd06de06245258a470d6a42ec1c38a2314760584a058a408d6b29140c4c6cb02aa08141de93ab061a1d940188189162a2dd45b8839b0c1614cc0fb8b5301961ad459481370e922de485d838715562cd408f81610e2a1ce471681568e930624365815527560c345b886b5165204dc5af86eb0f011ad60188189162a1d945ba860b16a6032c30486cb02aa08141de836f27560c3436c87c323ae42ec1c38aab166a05845b881f70a662c541cd8e2d16be1d2428986b5148644dc3a087850e2a0d4c09a9214a3bf1bac08f85151639475e0c491f89c47077407f418983125142589c1dd01f91de636986d905621de4185418982aa0814365876516264eac1de836f03121b2c3698eef09ba1bc41868179023e388c58e850322c717d43544b138d964eac10283bd06de0c3426e86f116ba192c3a4942482ab1d94018815516162c4c2dd89d0a09f508c5a24f2786fa1d22589c15516253b1659d8f2716352c4e0188765162616ec5854d9386ee038a057c6f1015d2a8e0e583bc82ab055485d91f902aa062685d941c82ab38b43b286cb154642341dc81e906de364c5ba89d314962d7c5b88aab0c16144c0908b5308c21524a0687ef070e42645bc818901ce05526c9c7650062364c5b785bb27c1364e3658aa307720dbc84681cb1c5a1d9401880c71b26513409686f11c5a4dbc1968e651c46138c76285bb15513b1658e87490a0614245ae88d511a62d64888847b0265364e37893bf1d8a364c196874895472a8c716d04f149638b45b8504fa856513c5ad4aa395460cdc1868765209e2dd44e98a4b16be2dc45558b290c1607ec08f8513026e2d4c23092b6a09f2a8c19b94511dde513418686f10eca16ec5ae8b271e4f04dc89a4aa3861a)))) (q (q (q (ReplayFast.packedGroup 6 0x32e402f84a1094e12ac6a98d4d19064a34a2a8d2680bf1e843f38587009e314ca2780ed19c1013e661945301da3392000c0990ad6161c29c85370002013c02f8c5707a61e6c3d087a70fa21f343f383e728c651ac6298d211a3a349c631841298af000402f804f013214e429b84a70956125c62b879b0f4e0f9c6528c711a41315e63d90b1197e315c659803b058a3102000c001082601146304c878942129c6a98d4918c634ca630c5b9010d104e04c85390a66104c62b90450f3a1f1c233861f1921314e29a853328cd104e04c92d70c3e086e1718c60813300042c38cc3008232e463d879b0f4a1f443af87a70b2a3544695809905c6321a04cc56f0ada14e429a8045021a00ac04484131a7602640518c5319aa086c11e80869a5714e429b804f00be0f9c695511d82f2409265cc49722390006070856b0a7214dc299946d094212ac24b941b28a611a43e287c70f4e1e74858800107ce329462b8cb3251a32e2a0dc0e10b0e14e4299946928360f5aa36c0e10b0e513a88ec3d9223a51ae29a85370c6e11caa34c04119871654661544f8a7214cc234944f07a51f3e0758cdc8a3314d429b8637092a14643e784728a3314d42998693092a1462a32c61f19b90f6e29a8537092e18dca3283da98e30b8c9458c70a8cf1a4c28c5465a23a11caa31c5390a6a17142085461811a104aa2fc17d0a3551763e887e2a8b7043401554598e02154aa2ac05507cd514e29c853318f6506ea2784688eb71f243ad52d78a7214cca29504f8dfe0ee2633c59318cd3c5e1fd941a84e73c5c1399026a01308148274ebf83e601cc96b4e538d96116a6b9d00904752bf657e82e305a2394a5c2c663098917661ae85d895fb386c1698ebe950b183481a94550519288651090ac950718f415c4a21a4ca18343818633086a17b42dd90bf0c1a1c0c9328633203610ec5c2840b0d4e49f429d839d0b5e4b6c25885850c7a18fc51086530c9a2a0c6b64a2194422824542945915f9288684b8d73272619440768a20a8b301cc6b6463f8c7e18ec37254578cbe1b9431f84c69dc312547704ef9892e3be2a2ac0d504e1514e63d944f08cd51462d28238a89f1f243cf544d8cfe0db2894c0cb22511efe37c81fd07621e4441087be8c5318042318628a88f3f2c24b8fb8a887196426a8670a8830fb4852932b83ba116a927c2a72655420609c86f307621e4439e87d9266a126c92b504b82721354927454f8dea153a7ccc3ed2451153e0fd84650a9d1f96199908080f7412c7cc407980f6000403c451d8fca1472823c325208d2e16068931e941b2e1450654378b9e109a583d41f160d50d693e802b224e01741484b0795f6194c5834293842a0a4aa18c1f9075d33166628cc6a85b272459d82a716b9505659d8371165d4e3e295934ca70750549c79382a77f4efc7bd84ab1c95159e2b385710bf150ae2319280a56717342fc42ef8f221e3c3bf878525660bbaa14c5af0b6a4252a01c145242241040349402a84f1b4c36386328b6f0d0c18345b18b6216dc84a54258b2a15c42de5423849a49ea9f5c17d030238fa9e5c58b250d40ce2829032858b069416246e78de21b9a4d5c1f31355483633e920ca4bb0c8492e43e58cce0f928c8c60523214d0e01a9342a4f716349b545278cfa149a719c6671c6501a62d68068a49704fc93d52378d0a48da3a5c3890e953d267a4924a823b4fac08e93caa2df1bbc8b7454b8de2152aa0ed05107a5506e2149314a82b12849c154138b0a512ca2284d311ad485690a9040a81b117c5ef84dd14e150261f6921095032a0460353fda1ae10fa9f6ceb705c639229f0c05d27414dfe28c87e58fca1e7a310c62115b5425e9bf9096a77f12a42538e40900b1f1c40285e495230cc454845a78b4e08d25ffd3bf26552a065ff8a811517132c5454bff89b22ffa98cd3192655188e37a86230a994f363bb84e2a7832b3c515833315b9475e0f8812123ad18863108ad0a77f206431253bba63245729dcc4a707b14c6640c9318a36b023c8da4e8d894a127c2488e8ca76f2cec5508373165d4ed60a284e2a74f257c49d845f12b54e965ae8b5b08be2d22731ce5b092e398a6c6c24f1b194e862d38236a14316448504dcd8956126c7db4d77808240da6b9cdcd1ae6125c6bb4dcd8956126c6e6538f895639229c1cf79094a39029bfc49b09563dda20ac7af08294de67818d9d04863ab29b8cda51e12090c75b51ff9b763b4c1218f1495132a248ff4a5d863629720a5ce1f02963b4a8ffc96112b613444a94bc58c862f128e3c03d1ae52ace2e3808b238e02a2513ca2715653d2637a90c2972b0c845ca4a65a7fa47fc5324ab39e922aca9aac6e10dbe4c46920848494bf07f40fa88828f174c443c5833314bd4cf674684971cfd4c5e0b18509262d4cae37b83b0a63b3de44cc8eb694cb299453453198dee18a284bd0971c8d189637b8624a5b31bdc312881922b945160599144974b0f2c1e4840c944f3d240fa81ef144d1ff608686448f174c445d24783872e196c18a82ad0ffa1e0c3c59355256706f41a952b18a52111a793ce0301ce36da6c9d0750eed089602b82248f0f0cb4793477d823e04dc19082ad02c2364c92e86bb0f0e1df2942c3ed098d1b9e37986e682ab047c0aa4bbb89c2154a5c2d2b1170a2eea4d5c1f503d626aa5c2c29b1709) (ReplayFast.packedGroup 6 0x50c20d83fb08aa115c36c81dd01ae036c85281430792024400085370a662594309848107be00aa0ddc1bf0122050c20d85370a661d4421b81bb07ea12440e28c3287eb050c0df85370a6630d40e2c3fb1e2e03a40e38a0a837731342488c4e828702440df85390a6e14cc5f181bb028610645ed81c5084a441432481d5086e13fa0e2c14307f614e42998001037e024429b8be3128a251c0dd84190a6a137c35c847b0b0a16fc0e28d25186a104469941c58a7214cc04881bb17b6127c1fa81c518710fd629c8533000206fc048853717c625144a3814308322f6c24f84df0d7211ec2c285bf07f614d41fa8d371a4e104602a83e70f561ecc20841c58a6614e429181c517e51ae628081d507f6130220cc5390a662f6c0008143085a06ec29c8533128e251429b8be3012206fc20c847b0c921a1621085848c9314dc299853917c644142d992b714ee2fc457889f909b601cc61a4419800202440a183fb0a7214cc4a389450a6e2f8c0df84bf084209820a1c5330a7202440df8bdb0286086e10d84a1093e124468b84f11a1d086e6898497094e35242788d52838b14e4299865317b5050e29c853317b6106429b85330a722f8c04881c5128a251c0df81bb081a168c000847b028616120e2c5390a6600040df8091037610342d18bdb128a251c26f821b09f106ee20185390a662f6c0df84090a6e2f8c9088b9d14ee0fd40e28bf1064206ea212c5390a6619f420c43f58a6614e45ed821b8832148c04841438842148c2f7843c8223184c22a845b084a07745c28584812306fc29c85350a6e14cc0888143181e2fa404881c7898212fc0ee86d908b5050e29a85370436192410d81bf02860fd41f686848287071c0df8111097e086c1f68142838f06fc29c85350d921b6481681cf038e409c5ec41c7837e0444364902d039a13041e586630cbe086c00085350286255c0e3421b837e11a20ddc4db037504460df85350a6e044410d86b908d2304a35cc5370a6a086c608864b17f5086e0df81110a7214d41fa83ed17b2086c0df811108d31bf4294855287eb42b429c853507ea07340e78203098a1b6422d8bd9175a2fac53a8ab50242136c35c43f5a05a1b2436586fd098a4cac0a1c5390a6a1a145ec41118a6614d460081bf000214cc29a853917d202449148b8d0a6e303c9088ba312e60f3c9ac83f503ba0444810814308b612241ef9245081a400c0228aff043e38aa1facb85214a1b6432f8455038f10742c241bf8a6a14cc0e383f5037e11a23d8c45508ae1b6435fc1dd098d06fe0df86bf0f620ffc22a84570da61f1e0eb85008f631afc0df83ff08aa06fc35f83ff0ee6148c35f83f5038e000429b85330f621f163298c188f630f3c23d86131302192c4c2479d8a461dce22a84570da647d23a8c4f909f61b4c90046c182ea463a35fc1c707ea14cc29c865117e11aee29184f887eb071c0df80010d7614e429a853317b6256c600895d07da0fd45e7847b0c251aee0e385370a662ff22ced32917cd071e27085350a6e16746088651038d167627081bf0d024ca429c85370b391a0637e86808d0b14e429a821a8d0314845c4920c87eb115481384b507ea075c28084df8d021a142c244678c16409a0dfc1bf083614dc26f853908ce14cc5f19265175613245f2840517ae29cc0e286b9866606ea26fc4df037e106c29c853309c22fc226fc1bf083614e429984e10ca22f6a0e2c4ab0952345a0dfc46709be06fa0ddc6bf0376071435c8ec48bc3034c22d41bf8a6e14d42998c0f24ca2f042648c11038e14d42998537181e1afc0e286b90c96304c8b98a871582048419981bf0ce1119e29a85370a66119c2f08c0f0a5219265fd8c130c9630422f0c5390a6e14cc28f841b17c516765eb8be50c962f9a2c3c58f1971158e36c8451098d119e23384df8a6a14cc2708c0108d3194460e44678a7214cc28f852308362f6c20cc65317e5104e00a802702550d4e00892ee84c3168432f858484372fac3258bec838f14d429b8bfa83831f243d54105807600343d783d6813314e429a808f0b921062048c5390a6a14dc2998c0f07da2fa2037d46328ba314a027c7c70f6100061ee8595009e000429c85331a3601bc04887c528ca119a048c7d128c610c4684406f8002311c650806f05c631b2037cca10ad61f3c01c85390a6611a43e5872b25460b7c66782d11a0233b40858cbc80bf194c3b6404f8002165468d8d170d26337429c85330c3e2014233400d8a7214d4a3040018ad600042ca80990f36017c3e8800d187a30a4a31804107b630bc61984f121f20b8c612400d8f3a1f1c3cd87d10a7214cc027946308d2119c07480ed001a31042188caa801b161c006806f10190036171879b0b0e00d43d087db0ffe1e9438f841309be0b6403b824305a21dcc0e386c105021e2429b87a70a720f9c16f820d0fa2518c2c38cb90f6e0f0435d81c1038a0d4c10d8105001a02442e3826084371b0435f88250ea2086a209c5870826137e039880c8827208429b87a70a720f9c01a871f0d821afc16c80770486167410dc20d0fa2518c2c38cb9078215ac10d84130aca178426f8c87260a31349468c4889bf1afc35c85370a66137a209c5630c9240da04cc587103630f461480412161017e3d087e700be30f461c84a718a5017e3cd87a70ad6161c29c8537006a)) (q (ReplayFast.packedGroup 6 0x44e22c1c57f005215ec2c187bd05762a8c54245838dfe00942bd83cd079e160c1de83870d3e09c465c87c72271160e30683a3039e074c65e90350dca0bec2c1490992121ddc4b3484b90961ddc42d483f9c4220fa659c8cd199632ca669ccd313061bd44c54cd38dde1bc44bf4ccf84020e2c8714ccba17612c2542c257150925ee4bd898692971184232894a998722543bb88a492f714244bd4cc18dde3afa65fcdeb05a2378265ec0250af61b4c33f8271051d32e6014801f004a15ec2ba8a8504e205dc11c9139039e07940ee908d05f60a2265bc2ad04e52a8e37f838715464392454c8a90a1e14544ba48a9915a141c4544cb3804a0f2400b83cd017e10fa35dc3cd079e19f435d4cab8c2e0f2c1e680dd08b932a60ea81cd035d32967ff84971fd932863058454993f13744b14c9b87960f3c09b813912061ddc4aa4c9785be3b0a648c12f0365321e16f82e1059a3852642c6a10d361b92641c63f091131fe7f284ab1d0931c60f8850922311a6628a81f10d31172e2e585cd0dc9318e631871298db137409b8321248d1e1e1c18786905b0a4414681cf105a09b2608cc110779318e7738c6180622fea62bc3f118a3199c90a4c4f9c3e0b4472b4c4da1a216142e8828e9463135c5184a29a73e04945144c499d0a03ac6ef4c4789e214c2620c5cb0ba2455a518ca3109ba2bea61eca2b15b22b3c54a8add15be13749554c3b93a2496c5b74c398bb20ed43724af395e611845804c35823e0562619cbe7022e410260ac4d9182930be9a980e48e8711943a14b7b86262dea614cb4527462dd2613cfd3094a12847354c258d96455a60ec6ff192d30662488fb6982f127c73f4b7f96fe0a5c14a89ea96ff2dfc15089da84db17441364c1383ba0a42608c1cf0521285e9fb8a1684db3194136809b0521303e9a9943497fb273c85689c494f3118453c4bfb81a20a42233c0d308cd2fbe2fa86328a9b07c4284854c97db1c2c2de4beb8ba24c925f3c66723552f962788bc48edf1dbc6544be38d0e0db238cc71921f52f7611c90df00c20a3a5ebc2d105be0b8c7284721844e0a42139c1370e424972135c26b01ae09ca003c58d047e09dc30f80068c5318a465b4bcf894e4da23e0c579091118a61cf83a105c60b4463f921319e103be3ca87c108c61804062919d018a118c3ca87930e62203c0778629014e177c2214bc18a7e470a5d6c6fb175717d48374ba381a245825cec0d1263e2e363809277087618ca5c4c12d277d0d4615384632775097e12f83509697051433390490616089c1a14aff8d6604ba560c0d30c5a0fb495b840d085a4c52543c04528b529d662d8c27048e323a539c0c52855282e330830986860c224fcc703077126162b390dc92cb1c0c9d5482d870e0ef240dc24104863672406cd8d1e05201614f86030fbf1bd42a7846521851f6e6e68e628faf2f143bb47cf88e2495a3e5c15903ea479a3e2c6d927c20c223d9c43f286e111a24ccfb91f96126473247ab8662501a3cec5710ad216f2131c44b04c51dce2ba856d0b791d462bb856f0b790a4e10b82928e33410480c46bf87461c0430686e48d73039c0544685a59e1d72324cc9f20c60e7c1d09213254d18560fa81f9134515869f58dd702fe37ba108c21101161c22200ccc10ac234641fd8d290ac234642008d45085a34e429f854108962d2c20085611a3210b469c8d450896192429d85410c2a2fbc2028d5509962f7230acd450d0a18546ab46858ac2346421c84008c93158468c840108721b7c36686328ac3192461d85930ac22032324c59319c6203411e824b047e33f4665805d0b4a326c67a45bf8d0a1e7a200cc51007235142008d190b2616fc1ec87a50e56192405492a3011a334c96a8d388d0b201c82b44018802102461d464981d6338a30ac61f19c516fe2558497190a4b0c6a7459da3e2206a2b0c24d19c51006628803919c6093407384011a72023405485610e31100696a8cd30802164c2c68d190856355a2b0c53f0a82014c02a92e4882b112c4e34263882a31ea111c08b0ac2157c2ae822304c51586806859d0eae15843db82628b3b389c80644ef8a9e421492744818a1620b223dc74b02d6436497e81ae884b143427744198fbe1f5a208c3a30c2a1b921facd5b05a235621dbc205244d086e37e85210aa505560aa84e2838f2f1482041bf840a0eda0ddc2070aa905561f686bf08b5050e20d83ed0ee50446192815481230fb40e34001837e024408892f30286044404881bf000214e436486c7036e06ec1fa85550396073427f84fd220a131423d841107f6086a208c93b0d090fd6048851f0221071636586c92881050e08880910a7214dc0a1932917c9050e0888091037e14e429b8143038a192c1fa8553205a14840e7901717cd0fd60e2864b0222024429c85370dfa16720e2c5390a6e2f5c0ddc111265202420a1c111012206fc36592f28223050c0dd83ed0222194460b41bb828606fc04881bb0222086c29b853308aa115c36c81dd214a1e743e24111828614dc29981c50222050c0df85370a660fd2088c143012206fc00085370a660f3c08881430a6e14cc0e241bb828602440df80010a6e14cc0dd8411038a0f2429b853302232ff423d895b0221104629b8533037e050c0dd83fb07eb071c5fe41c587da2ff20ddc1c5081206ea0e2c1bf0122) (ReplayFast.packedGroup 6 0x961e483cd0a52009421f41b791b6151c47381b70ee617d433b85350df60d141cb83c9079a10f422085030a5e029c22e86f310de1d048bc875288bb0f341e485f5087a14bc4ae83cf119a22cc0968031212d06de46a85f507920f34463850511ce40cc37885830cee14d41cb811107960f3c2b6845d113e22943bb88950af6007c44886050ea61fb40db88368af71bc439a456d8a0a239c08881f10ada22022a3c8e30a8e236a2bac1f10a2644342b6c7ef2132290a2a3c5470a99155e23893b28a9b15fc2b6857b0aea51122a3ccd311ce04442a68557108a151c3008603127a23bc8198505003e188c39ac31b287644922a3c8d519a615342ab873508be211433b8535072e239c08885050a8e1fb43f78753213222a422e81f114851cd6422839711ce044449e90330c46196c86688a9113d155e33b8535072e239c1e583cd079e215c819885b0aae196c39a87530fda20fc22f87b110a51cd6300860310a632ac423454d82ca19dc29a839711ce04440fd84650a9e1fb42a6865923ba1cd22a6c1110a9e1fb429a88e707960f3c2a689550eee240c32d87358ea618043018cf112791536088854f0fda14d4282854d19ea1cd432d87530c02180c4a08cab11e51cd647b92c48a9b04442a787f90fda07ec1e583cf11ea23dc3a98657098e04d439a80c3018a153247bc6010c0615363118cab0a9923d6088854f0fda07ec32d87530c02180c47a801f063613ba47ac3cb079a0f3c3d888ee804b009400b9173233602fa476c11f262d23ae986910e915f07dc9e348ad999e2332440c6f11101228e186904e911b1bfc9d548859c220b4471b487f870a2a1243ec37f064e1f8243dc13926692196068872090970a5487f47dd86624aaa3b9c3cb079e196432d89088eab1c04319462387960f3c48087771281155e1e583cf109515361e583cf11da1ddc479445d87960f3c32c865b198506de0fb886482230444672887b022313241e583cf08ba13040e68111036e1b242ab88850c46260a1a8c60106a111762bf856d0af615d43aa887f12da136c4aa411188ba1534671811088bb1534088845d014e140c2648773115e147c856852912f223344c7896302c607bc89f83810fb91dce2a6887d022115363b9852b0a9921be45691af12451dce26483cb036e1b64364845d004a0f2400b843b081a18cc3b98085017d184675689991eb1044667081110c222332088ccfd022225c4437852912cd0446452857b0aea15b42bf887f03ea117405385030dda0442444c4a1183121ee26c8d0890df150c2bf856d0af615d46718cdd12a9117622e875590fa33b222ecd0108ba153445188ae8a9b15343118ccb1109188e26d8c9e8a9b260c66a888c88bb0f2c26481b70db20f341e784c103ba11740ea86d10a0221bc1cc86570a0632f4487862310f6334c444898312f2253c4c7898b11ee14cc339845f0eaa1fd42a6488983d60f2c1e6845d073213741908975128e25fc4c3853502c6180433993ad0ea6032c3c788eb11e921ee1e583cf09820f24687840c8c470f241e583cd110a21ec0f8840d0882177c31188891a1f16ec58990f68c47117c3008622997b14a465e88851996223265eccbd193f327c4ae4d0989ae2232680c9550afe15b42bd857510fe136c4b64cf5854e0a7c67a4cfd92aa15fc2b6857b0aea21fc26c852b12cd22be29588ae90fb1354266887c99eb007c4794cf1995623c2676c88d099e258a671cce312ba339664f887c99c7132c267888499c315fc2b6857b0aea25544b38cdd89b221fa66ac4d9193d332e26b887c914713240db86c9114614ac43248a389b6440c451490f899206dc36483cb079e113426048eb803e0324475486f87960f3c3bb886f121e136c4814cbd89b6136429489829973093411f8d8e996707bc0b1818498e3076c3724c25984a092c1228e9a984b3adc1208f08973b007c4784a8582d60d92111c03904451c96019858d0e4a4032063d3fb047e031a4bdc58f257923de3018601129e32ac47b42258b3608924a5c3c9079e448a468c6d10d55231e297843c91671bfc5f748a98d7600941e4852f01761eca422c3cb079a4c522c1c3cb079a32821aec60d1739007e4228583118e23348c6894b079e455c1e688d10d822a14612801f115225ec459401f91a2252c8ab801f01a20a442ba8239040a0e8c3b9870326ce46f48be906f05f60d742009042984b081406883a30a76415485f4a85840a15d4068894b05224f8c9b387729297034410280170dbe0e8c815803107920f3c84b88d491a30814012857b072209c461283bc918f21142c188cd0d7642e41c380250af609c48ab86df01a2466437f93ab040a0e8c014857502ee079c9f1825501fd21165d185828e671bbc39945838b0621144664733818a118c30082a50e6522e617d8238908b12c442290bb115d211625890bb0f8f194445145838962233465988450a5205e42c187c7061a32ac2bf856d0af615d446888e3288a118c45c87bd118e51249f8944a917315d42bd856d0afe511447181ed0a0622e4152894a8f8f05e42c18529108a32ac3e3494b929615fc2b6857b0aea2344471944b1172031481190b48f8f1bfc2bf856d0af615d41e683cf211a0ee40e5836f0d3e140446888e311b65114a2584630dea058c08f8c708b0700942bd858326ce27e40e7838704e2))) (q (q (ReplayFast.packedGroup 6 0xe6c33b907d0ea60ba448686591776241210dc273073214a446c839904e61bf42c08027043615640e5813309c24382167c52907310a4e37e91b0850303bc14d8cda84fb09f4140837311950a0610c82170732444c13e8367122109f685f827284f7455484e828084f30d2c3a04273859e086410b8399222603bc10a82791192223c46e816103e209cc3a08f05069609f413d82ad118a17ec46590b9060a0a4c45a42738432085c1cc911304e517ee29980ef0736086410a86f922aa1e543c781c90bf61d4a13cc0ef059e09e410c82170732444c464888f11ba00c40b081f10a661d8c42190b911960a7447087838df62fba3b1c219042e0e6488988c901de0e6c070829b26c2232c18288c50f0621a2167c219042e0e6488980ef0736008c00a82cf0dfe42e41de8843017e07a443488c9111e237406181610a661d8c9b08305118a1e0e65b88e48ec7223c0138217002a3cb46f4817b025638d2167c219042e0e6488988cb06ce3cd47528027002a0b3c094876285d71e3c3b887950736030c0fc882b05d607223b1c0ef042a085c71f8e3904ee38a23a0c0ef0432085410b8f351e9a09dc78547358002340a35dca5f126607dc43a46898176223a2fdc65722010e661cc88e88833193443043bb8c9a26221ccc64d11c90c1610c8215066e0c1418186c9039a0eea1cac20123990d3e45a80730b0215bc2be857728950d1e28f92648527007410a80151d5e3c1404382431b3d09ce4648377111d03be461827301de50cc39a834f08c21f1442f40ef918603bca19884281df1d044618219042a085c93e828b0db21b4c0eb88df06da03bc45e8347117503be461827301de0a4c93e86d911be085c10a828b039e1b2c2fd9079072a242c47e86f5211a0c34436890d1c4213743f692190f764c9c1cc84190e8208640138215002a4dcc74c812f2675106626e813905a622ba1ccc7410432085410b8f371e1a023c2e48762872b230c13980ef24fa1b6446f8395067a085412e806d10ea490c49b4395843249f43698217042a0a2c0eb836d039e1b2c846830d04320e541a38926872b08649f88871068f0ab40188f52852749f436c88df042e085414581cf0d961a2449588ff211a0c3443c93f1129903be13981fb01c214cc4618689042a085c37c8293072a0a9c1a386bb22aa03bc93e828b0db217ec06088df0f8e23fa1a3c8c305260e541538219042e3d4c1a38f30872b1f144704293918609cc1498219042a085c93e907905161b4c9038924869f1a2410a821720f22522149c6f903f61a2410c82a7052645348aa80ef12260e544a185090a0e22743a5895081df140c15380ee85270dbc14988c884e710644618689128a1f144be86010a72086410a8217286649f4145885d0e6a1b6436586d30182075c0e788df06da241c49083990f8e24cc1de836f110626040f986ef0f060ab479b834f04e51f1e1cc8219042a085c15386f703f23d4c7988f0706920ba61a582e705d2434a3e2c215042e41e23a0c8c3042a085c83c87408f6351341c647738cae0c2a3a0c8c30d1250cc3b987410e6a217c23089488e830864461927d0da6085c10a828b03ae0db436c88df286608f400a9131211e1d04152884d10920ab465c8ec08e83086442f892512161d044434773918650cc11e8419042a085c00a897d10ba0a9439a9131211d1d0615680731b591cd620c88c30d121cd4312c62510b91cd620c88c30d121ba6232846312891aee8c5914d0c4b117c42843ab8c4a20641d54413882625cc455850d12b5104e20988a70a0a2282209c5090a26255a1b3c88f06e623221b2c4130b02009c870889b125a21d4497933112610a4e10c821706ca0d9c0eb86d305250d460fc83508d13037430b82928833230c93e86cb2206230c93e8215042e0a2c0e786cb0ab2230c93e8215042e41e414581cf0db2237c10c81d70da60db436585fb205a13248b8851f09c21a2435d8893112e229c450841911611aee35d891d11f2245449289290732197437487fa8d77236447488c511a6106632e84188d13254c329896e8c470ccc840439582ea0e522c1c1f10a2a152a2bfc2af06d915ee2d2825921d915b60b5887f06d6190436382bb066e4c6a0dbc1fd08be18040db4561a8861f54825455789a621ea2a6c60d0f89151e724849f1c9512c6722848185c63ad21e7c4a109223faa1e6c50d0a2e144c60f43cb8ac23dc21e4ce071fb205f473843958432085c344836c836f1bdc86041118df223aa014c5131485009640d880c803f1b4c3564017803e239c3e388d5022212c43a580250afe00a400b83cb079e04bc15d93cd1295044600f886b0a8e07dc47384b1036e044448b8899072a1aec48f8505106e1fc439e93c310d612c4473830d066622b200fc8e70a8e1bc443584b1036e044400f8917221a1aec3f8891f0fb20e5489a83210f9e12021cac86b036e04dc09c8480803f239c435801f0666155c46a401f879e0f3436088e70a8e1bc44358111003e15342ab839512b2326c478903d0186032c1e4455791ce151c378886b004a04441e583cf221a1fc44109135226604d40368ba509c6131c32b86708a9b12c446683871145151e2a68025804a12c21cac39507362e72240c3cb079e246c3bb88fa88bb1b4435644198aae106424041b7836e12c21e4c93d108a215a0dbc6bb036e) (ReplayFast.packedGroup 6 0x3a4029807687770eec193832d10e90d3e11081e9003a00544628869065a0eec19b8087069e0d920f4c1e901dd088607781e904420c54189888a84430eec172833f04b60d9407782cf0442087c0618219004e085c00a858101d201dc09980711d560b4c8348e128b0308642bbcf5305a23ad2099c219197d01de16781330892030c10c802700ee3aac6f082d320d6384a03bc03300ee1c5c38f87a70f4a4b7c63d82d11ea20fec7a742cf8432085416744199d560b4c3f5407180e20b4417185911e5238ec09481a302f237ac662900c86cb08641b243bb84320a4e75682d11e9507a614f88e082671ba40f4884308320eec099829286cb35f41688d9a859f3c041688e92826746943808581004e0b3c93285590aa624b40e584e106ca4384329813312710eee4a4893508c225f493285290776263220cc84303d21ba407781f9053610644a4846112fa257c061836f110e21ec4b484e108d2194c4c64419919e10643748843234a16042b7857d0aee1184a22441990861ba410b8219074a030c1c9838d289a072c8b8829391ba118446741e98dd2186c31287a90832218c294846922e220f493284c909c207a443088550526213c31188588f5303bc14f84630f5225444a6864b12751ea6294846922e221e493284c909c207a44a6893b1256188c49f4417882e1f443d4489d9c760b4470946e98432009c00a812f272518963748624912b14940b68894913716542fc417582ea46a244cc85d0359225e05185db04dd22560ff911491270b4c75e489181b600aa447c0bb26e9220e23189b88d0b039c01986852845220625f92110cbe0aea3a7c74f07d10c6e37981650636196c9e9487fa4d210c4360487b82460c94267813922820ea2438c04b25111d9e3b38224802f005c626486f802e482a436c017150d137e00b84de84c3005c130486b802e50d242fc017213d217600b91d08b63005c2d8485b802e464a42bc0172851214e00b914490a3005c9654613802e184a426c0172695212e00b932e9093005c9334847802e41fa422c017246920fe00b91d49077005c41d4837802e4442415c0172039208e00b88229037005c84a413d802e04f240cc017204100ae00b802a8b0b005c2c2480d8c3e465a3fdc0170102303c07e45e58d2617923f5c12f1c251f661698eaa8fab086410a82e31d29040610c82150202383a3e7c51f1051058e0b184408f8f13f43d9477d83b231c2014c1f100510f3e24f83ce8ee708fc40d44ef83fa13ba3b1c04118cd09ee2c0827a8aff05bc2bf47418df2443a398cc2d14e91cbe30687208e5b163c5e7461583fa185235fc53b0d7d17ee9b080ee8a5b4d7c0774001800231da290c0011a1513a60008c30873300046a14373800233ba1b8c00119a10d9e0008cac8697000462543498002351a18ec0011a590c160008d3c85d7000468f42e980023502173c01704ea03bc89340ab863a02aa140c3770ef90146196805084fb0c5454d427b8cc240fa13cc6f11b2909ce1c191de849317d4958421b86322f2a0b2c6f3287d058e2238525084d05260128e931d5a09246be41358732030c1b780ef0b02086401380230afa08541c581490a5a459c46588dd119e1814065827b043e23145f381631096140c09a4163802e086410a8be70b0215bc2be8577282504d62fa80bb026a110a0a4c0c307160dbc07782151196210c0fc832307521e5439881490fd601b484741498df645cc46e846122a6233a09ac42721c2407a061c28104f2086c0b1839901de0e6c10c82150a5e17d413e8273239214d40b282eb1086030c0fd876305d2029c18288cf0c0a11848ec81490e5a04d43b88785061620ac83e82e711890c1614091a307310a0614082eb82c602ec174c1630732009c00a852f19210a060b1839921760a02149c0ef05260a6c14f893485272e04077428184361d0413c80ef0736086410a82171086238446580c30c060a7c0fc86f722ba3cb47828cdb0f1e0d241a5871505d21d4c09a8773118909f61cc86fb02c617d484588d884e7058c8d288dc8437058c1cc90bb0432085c1cc911311920dc446541c981de260443088051311058e4478163108609cc8cd839882c709cc85f81c9119609f40b1853501de0a6c0f6821b0432085409a8281118a0c0c18683a90f2a1d1c39788d2850304dc43441c9839209cc1cc88d90bea0a4a13cc3990432085c88988c8843703bc14d80c307361c543c794310de623920e4c8cb04fa0e6413986fd0436072413c897704ff19f429086ac84f3086410a8be701de0a6c0f680c30732085c889839b0b02009c37b915d0f1e0a043b8827f04f21c540af8161123a1484870813284f303bc3018219042a2f9c1cd81350616195c3a982790432085c1cc911305d5072610c821504362f9c07788cb053609f40f680c30732085c889839b0a6a058c47086030dee45743ca878f039204d418586570ea619dc175c919027221c210dc0ef11960a6c13e81ed018609cc10c82170732444c1cd8215043614d40b182eb124a242c4c486770de60c6c32d94310f2a0bbc0e482e71e090bae0b1853509ca03bc14d81ed0186086410b839922260e6c2c080270c061bdc8ae87950f1e07243b8882b059e0c1447c82eb05ce1d4c7d184e909123e7a182c0ef0536180c8ae878f0ee220ac13f87850dee14d406183990dfa)) (q (ReplayFast.packedGroup 6 0x76c200853f041a33cc640810b034e1422106c5410a7e074c315847905de31641e38637092208342c884030a7a31cc62e80570b361974637804107d6494232ec40318e6076c20084350852322463c8c750b8a112c3a7462b8cf211ba2a0c46f03b6100496d853f19020bbc257840318e514fe0fe853b85c632ea237c53b0a7e11bc32e453d80ba1b32237c46f05be14f4651849705c2316433b8c9503a61b6c36f879b0f4e150464686cd001e18aa36fc58f0cee32540ed8401268630ac02292eb034a4da4621454185be1b6c237862b001e15041dd8ca68db714ec29f84e319751b3612b92488c570b7c1708c590cee4b1c64a453d85be0b8462c8677192a122e08592c888df11bc65a82df1a0911be23792c305dd074e31581d319ee0b7c64c41d38c5619dc67481db080232641718c690216069c0e9912f19f1074e31586df19fe1b340e9908d0db633340ed840119320b8c63481a70a7a14fc33b8ce9091633ec24b86f9188a1dac1a2838c8df318ac64c867719d20b8c634810b03b64a4420046df8c56076c2008c9905c64b0463446db8c5632641718c690cee33a41aa81db0802069c36681d3211a0e3236ac355072119de33b82c921de07f465d46c19346268426889a68cef0aac33b84790cf3076c96d84008cef14ec29f865da1de0474683462b83b6100431582d905aa4b6c64e462b85b20b6c62c45418a7e1504312c5a307ed15c612687248a130114094447185e60cfa1e6c57122f50eee2579076875f34546648c37048626621c5c0e90b390bbe29e853f08f2122c3158c7c855b16cc2c241fd8a7614fc08e41e5823e2aea0f0c3bb17b5076e0ed85030daa1b3429f853d0a821aa40f294370856008424282ad092a07820edc1db05de07f455f42ef8a7614f41e682ef0a0a142c56342ef8a7a14ec1e68ac50a222b0a0f2c1db055a0e2c17781e5075e143423842ef892a0bba238c53b0a7a150455a851317d10796225849503c90bbe1778d3083cb127c25381e52586352c69183f91a210ebe29d853d0a822adc2828ab48717125469f82efa586079625481e4855b076c550853d0cf214245ac41fd83b614ec29e81fd15722aea0fec53b0a7a4bc20f2c1e5094e101463741e5893e32020f0c4a71a21076e15681e103fa142c0f282ef06de140c36a86cd0a76074c0ed8541035a029c05d89cf169e2dcc1c58b4114e6458c5b742ad83ca078496184710a7614fc5b18b71099a18920fec6c103cb0784282853d0ca22daa0f0c53d16b219745b0853b05de2d6c1b7850303ca14fc0e981db0a820e241c58b2f16922d5c59d867703fa1be41568b1f03c206b405380bb139211840629281231245645ae8b0f05421cbc56941e185de0dbc1c58b3b0a7e2d5c29d8b5b0df20e24597867703fa0ab458f85030dbe1b540f086cd0db6046c38f8307055641f435487850bea1e3c5ae87e1075e0a741918b0f23e62b4a38fc53f16ae0c343f087910e7a155c520465d8a76141c5ad42ef8a7a0bbc32e86af0dd32d842838b588d5f14442828b6c8cbb1974238c53b0a7e14f45b18b6908e22d6a32ec65d0a06074c0ed81af258634fa32ec2ef0a06076c935853b0cba1b043578b5a8d8314ec29e8b688d5f14ec2858b728cf314ec5ad465d8a821974282850717c21184504465d8a7a150428e846125ed1476500851114290bbe28181d303b606bc96181b124d605e436a86cd0d1a1abc21985f508720bbc28e90ef1a29147628181d303b606bc36a86cd03621abc21c817924d64b0c34684330bea0bbc28e86c10cba124c37490ef0cf11ba629e854118062f62360c53d1a5e343469f84e709262d6228ec1db0a06074c0d886d50d9a1abc21c8433035e4b0c29d853d0a3a34bc6868d3f09ce124c600451d82f2076c281926b03a606bc961868d03621b5436686af086617d421c82ef0cba43bc68a84930a39197696186258a7614fc2718d4a85df140c26482ef0a8a1474246849d1a211476366853b0a82301c31283ad88c62f6a177cd2f1a1a34fc657859300821274273851d07b10ab632e830f055a0bbc1d646799a6a139c6a5462b85c632d223cd30b08f1189650192631359188e069917708b517ee24486790d5916062f685f30b09106600890c8877711842318c068753010c8f5436586ca28c457d84d914690d965198b0309b62bda1a7c39d0e0618fa167c30d12ca2b8a110cc51026701a4908407789b613645f84071910204fc2604023836a1b0200ec07701860864013801d0046085c00a8087044216041b282cf1082219c45f80e900e20cb40998ead017e19341a1838b11810b3e1678219004e00541218418844317ec03bc5bb00ed07a61718e4e839319f49ff40779086085410c822100ee24345f381e90ea20cdc1df8a89039107a603b8215043208844868be712d6222c0f981e901860dbc49b887b12c101de0f48219042a0d3c1dd807703f32f9c19e40778ea208f40f480c30432009c10b801500ee07e41b280711d560b4c7098129034604cc074858083f301dc0f4834f07760c34061836f00da0ea449a89690de607e21d4c6ef03e60ea4328892c8753030c1b783a90f221cf4061836f03f2188c26d89528c470564091895283f313548ca407783d20d3c1dd830d0ea2030c1b7888710ea1bbc0fc83a90f26203c0778603047a0b3c12d862b06ca) (q (ReplayFast.packedGroup 6 0x11ae2c982432505013e225846b009e46d24c4ce9b1dd6023c77641c19e123dfc0e08f828e1b137496e41c1a5d2112c0e045c9840a44da047c5c9011e112c38692e8930f014c121929a93070e842c286650c7a1e024c0c44b1962013c235497f952229a24beceaf05c638fa2f5c5eb0be2206c49842638b92098a4bcd093067925de01f8e1292eb0c1c4b486c90db2406a4b9c405087d25c616c89ba921709641ad92090812165400e8031051a243c2d992e30b9a099c1c486a7121630bc3e3496f81264c024b6c38725c525ae97191a7070e45424b4c665060d259e44b843e8fef010c86487f692c707742f482909287100c908857a8f7f0e8c3df801100320084a28886e8fef1fdc4a149618a3e460a4afc441088e257628f92d292b709a41aa89598cca0c2a4abc20126cd25164a2832d16f525164a28a5892ab17742c2494b92960972467c595130a442c3518c63073a233a4a9d2110239233e467898492a316544a348cf919e43724a7c07d230d088652a8a8d172105be19f8205073a18c49158595087610e42fa820d072216bc89b816f0816388c8f489370c560bdc1b6416f905202e419f8221023a04b44a7807d02de0864451494fa11210324a6c81506851a1e83786fb07251a0e1b686830d0d252e2d2872e924f0a1412e42b5856a00aa2b8c39f0a7e15c44934639a60218e24a4c57f1091251e2e585f890bf02c442f4945862a293a4a1c04327ce0ea24a0c5f70bde19920b7c205073a03cc42980b3017605bc0f3456f8afa15bc2fc441f883e409a49fc21900551a2e44a868a82df05bc1c8493d823e2aba49dd1e910c524e60ff81ac926f1b441ac830a926b19dc397491b8d3e246a499c5eb0df617c434e89318cca14fa497c6d106b20c1a496c061047123e600c88f8925714c421e45ab8766210a2c1c27501de0e8c29f82910cca16ac11c40ab8b0602ac3f84071836a01c2494c4ab10b117362e689278d06161247cc00f11f1198e5e086630b09228e62788a32871134e5208bb709a62ee2265c4cb09b2133c5e14905973224145e6492588fe138a28ed20521f5141628e85050a0e2822491c1f713351a1e3438584924327dc22f8a0280f3039c03c491f89e24b4a48ec6db21c1246e352853e9233311c2204917895612a47f649159cce126c7e646658cca19842c246c194321b022ebc5d70a7d244e0f38bc1028d244605c802a921f09b4146490d8ba216121fac0eb01da0fd2485c27501de0e8c35185ef0bee18fc2c24909a73e28a452049078d3a1a8c29f4905864229a2481c09b01bd240644b844091ff073c8dc48fd80a603b494d4095812a02fa355c0c30df6215c35548b98b5622e247dc21d18b618f417f85cb0b0923e600d886a91ef075c0e781ae91eb06840ca81e691e711f429848f184ae442a477c2e11c2d21fe04b85db21ae21fc21341c1838211aa475c5af0b09239e1718e5891c72e3c26e8a5691bf2c2c2dd915091b3165406185af0e0618bc46c40fd840a03f246dc35323ed2366359858491ab042c01547d985c61f62092c8d5024604944c848d5933e047c4d648d389be229a302c6052431233e34e8724919b07440f180fc89f3137c27c48c98d921b6431948c7821e051a18ccbb306322e7a27fc6d709fd231601882910eaa454245ec1d720691d6e30f80eb24f61d6c236455f857e157c46242bf81d600e415f88bc918b03ac04692a51179230e40c84c09183187c2f248bf8ba2503a45ec03919cd22ee059802a916f1a4c7c8431f8cb60c7a106c607041922ce7b18ed3047e3c52458cef3115f0b447d348ad9d9e3d7c11f8f128f871f0c7c34723909a18ca108d2a304221c8a122c24504963a62455c2e31ce122a631e82ba914f175c21348a589be13fa451c2e3189d228677a817d1bc90b7616e8e3c913f227c7b7411981fa4d8c08c8848913f3cfc7eb8edb1e32001c7ee416f82de00aa449c24d13311ae601786b8911715542a981cd24e90c7e10f831f116d221e71090850fc922060ff86e490f72f5c4498e1890f3098493040f989b203e243ad0fd0ba21102434c599002d219e1aa907490c7019403081e690c3117c4d1438b806a0e2a09fc4c3027e04ba42cd33d092a129c73d48558cfe0e1c356484f81ba432a423c4dd0de242a481d8c6c90870e7417d82f90f7e027e04f81e6904708040b5838503550d3e2ca88232565052e0a5834f02a2053470b434f9b02053c6b3414b829636220e9c1d3069d21060e991ea8753074c1d4483d83a62a0a2e5c1d30b951fae0e98c828fc3074c64247bf83a630e23d4c1d315fd10460e984108f27074c988476b83a6515a3a7c1d32671024e0e980928c7f074c31f472f83a635ca392c1d326ad1c7e0e990668c7b074c31e46f983a648ba372c1d324751b7e0e988468db7074c92046b383a6470233dc1d321e90a260e982888cf3074c33d467783a643aa32ec1d3201d18ae0e990428ae3074c83d454183a61aca29fc1d30dc9079e0e981e6899729a42658a668a77187c2b840058016001405444798a8a4dfc1e9446f86661efa200c05d04b245d21f5c46515e10f1e2cd8564875f15ac2de42ef8af2109a106c5ed0c6507f65248b19164d074e87781fd03a5076e121900c83a7083423781d30cee076c2008cf3197614ec64081a7021604c4007804b0d9a0eba106c46f0cee) (ReplayFast.packedGroup 6 0x2b340f5811f02c214e4065909b02722b543338be7280641d41a644b3809e2c1a18bc64d15b90c260278a74848b2a1c3488b46848300947568d81048e3a5a117c3a10c6217b42c086650c7a0c2a0b9c60d0b4d00960128773049a092c6c8416f842a1b44332865c826b22b41228240816f218c11b40b186fe3d8a027c04f233616d4027823d02e602c471187830062183430486070db202dc2e4806906460d0c71683071ec60aa49e640b78b6a05cc02780b101f6388c3c186090c0e1b641d081350616081410c894f0126161415989108163013c05b80b10c1a2c8c018868d02e618bc20484030816484452b8f331f263de475b85c71aed02de3c1804e8163013c11e817301022c4c05890bd01fa1e0c36c86070c124f841858219045e2122058c78306861532027c16f0c1a18240b9823d016e388c0588135009e081c89b40b18c1a03ec5918e230c121b6411e91d3040a17244a7830b043216d441b8779056602c41c8404f82de183405b80fb1646388c8f480310da605cc11e861b01c20c8c09a80bb00d20e4c716836b0c5e013c1a18b370a59013e202842d1f063dfc799804f1f0d04d636c823d061102de05b840b24e102de03e816f0c1a08f49f080310da61b2c36c8173016e474c9d58205062e03cc591813507221de460d81d5243904d609a8a2e862f02dc0b78173010201f4306823d27c2182430386d9162603f418580cd043200ac117c2b3038316d42c240b782e60704589814514ae02dc42941c182de183411e93e10db205cc505830b043216d441b416f847a070407d8b8d045e03ec38191d32756424c0b78814845f16bc2da81c101f602ec8f48e2d016e08bc202842d086e229418b8aa506bb375477d824d1f210c5e52f8b40845f0d74a138173038208f407d80b3017238b405b84ff0b5e16d405d91e90b6e453c117802b0d0e0c5c259843d0d121034271853108fa1dda344c3ff21f623cc38c45b786ba05cc0e0823d01f638b405b84ff064602ec30d917500360d0c1c99007052a505c2968a870d2114b6542925486bb05cc0e0823d01f638b405b84ff0b5e16d471186310bda23ec1ae44ff8b5e388c11e8a0b0b02232418440b7919623a447288dd0fba1a22058c0b1016e00aa259d0d7287a43f2233c0c726e107060e0823d02e6119c2008ba3102a509c46480d1229e085420483a1010212cc07a88530ff6079c08985b689674d8c22090d7072613fa233c1c1080203448a785a5042a08f40b985950c62310447d86650ae22fac58980fd06b90d7e4558ed8838308f40b9840b080649c4908811d184a22cc4a6840b24e205cc2019211023a30944599121047a07048e9835f02df02ec0b7435f82e60e84318840b24e2100c908811d184a07048e985af0b6a01b4589820d06be14fc18589370d160e421afc6610cca5124a25944511d2235c0fb86eb20010706318840b24e205cc2019211023a020403e85b5047a186c070835f01ea03cc219820d01660704296866514310d7e318840b24e205cc2019211023a30942d785b500da08f45898a0b041a1604a24944b0d76235c373900086bb0d0c4ba431b944628f218bc467240a31ac41f8368859f30944594295a0163d5c16d8e3e84370e4c440838e82e7086c018817324ee49c43aa840b096505ce0b9821b052a1c0c98493aa852b28f458d8b45168220c41238846843708f44dd823d059e05cc51e8b1b06822d1411e85af1d5a086c5a09271040e0d74205913726f1086e4238243106105ce0b9821b04671bec0188bee8437086c0b9823d074a0d0418b8f630df608f420593791756437a10dc4c924e238b20b9c23d04360c5c0b983a506820d7486f927109920d741d2823d08162a0c9bc8295282e2a5c51b91f9161d086e716821b02e60e9451383170466448410e83a515060c6c5118831239d0c6e1d28a8327620c6c533835f04f22c7a1bfcdbb049a3b4a119ce2d043605cc1d2823d04660a54a0b8b150fba2a5a119ce2d043605cc1d28a270dda08f41a083171ec60ec4387878f0ee20ffc9b28a15043f0e4c7ab421b82e62a2410d4173a34a08f410f8317046608f489083a51c5a05cc1bf9416846707fc4a78ba30465087e8d28317043638b410f93b0862f0cbc18b8a38843f140c376835f1746458405d81d701f6087c49c806d0f95087e1d2823d052a505c58a864b161d086e5238b71164a086c10e821f22422c420b9c36f06fe2dcc5b0870f166e140c0b986ae951b19f429f4a8395062d7a50ac697162e2d5450a8b2a951350445b947cb82361f2a376c6f30dda2de2511ca4d0702288a543c37f06fa2ab2542cdaf1f5200d42c590b10f3e201c82b90591e72225c7d54a83968a292c555818916f129d626484dd24e22b623d8c7b1072529ce2c5941d0bc5299e55589e3153119de62d867694bf2dcc5238b7116b647e4553413382662f9a52bc4c924e2047252ac50b16d1293e158833889ff0da4133883e83b3076427f4a43a34a138a517c0b1016e2862514c487224528661d0813d0056079c089830a90031bac4004a15843e44a24ddc703067e4eaa4dcc76b170a1612191c32906460cac5364991903249845c2865f0b01090675a8f0704823d7a4c7c39f03cd07060e08f86931b3cac7af8f031eba023c7ad468b8e9e18f4085868a931728bc57a833315cd13d621384f5088d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x417496f485393821194592484f8882247c22343af8ae60eba423c4c912a5210e4218f79094e3e42421c4a1093e3dea41fc4a50a8d0eb6983883f08ca0eb241fc9eb0e1e280a415c56b0bf1209614c82a513b50a5e14b8299054a27644ef89d71fa2265a14bca17052e238a1f5c9b515e626d444183ea903f00ec6f04133a0822f1409947fb802643c23fbc5c514e51f567b782e11c911f2e5ad89c908c22d223e2c59d10d1005e2ce80168f7f129448b47838b1a179a3b7d27d10dd1cfe3e285b08d7b00ec8f746778b3a20aa315c6ff10a916062f5858082031f5408045eb809e00722ced4330039020e041807f010a00740154583843a19da2b6c0350b39126637786bc88f70e2423d446f8dde44f216ec3850ad90a6e62b921084df135423742638cce500a0d0c3230686017671e82e31d5900b602e804f0812100c2d7840b005a18bc3188419003a16041068343073a42b431e81a104c609bc2008e2d093218e43df8999047e0b447874263873a18f4201840b0b2a00744b188f91372021c022826283430684027801d0b5e00b42c0862f0c621654205805d041a0d0c1ce863d03a642b420c842f286e234c9a784ff21e6098e08e88a28343013c00e85af005a18bc2ca840300ba432c42781dd080208bc19f416f96762b4c15089c880bb013c2048403081600b43178631083200740b7804304d203942198087132227e44f6820d00ba23e497c88df023a18e20b7c04f0812100c2d7840b005a18bc2ca8631083200740b7839d215a42340e581cd039e432c2c0820d03a61dac31e89750af640d413781a1023a12643c187be834310bc46987c682df013c20485af081600b43178631003a05bc2ad89ed039a073c0e882490b02083431e90f312ea15ec5718393206a237c16e416f809e102420185af081600b431785950c62106400e8581041a05bc0d0826f11be260c571826283430e8c47c863f0c7a021c02288a30bd604720b7c6310b2a18bc027801d0b5e16040d08419085e50dc469816f0536237c4c18ae3023a33645e0429b874623e42c1863f243505be0278409081618bc2ca86310c5218fc315934f24d219840b790f3121e2b8c14d41a1809e100c205801d23c2432c427808703ba078c46f80451372047439f4195834206541d446bf9e8e3fcc7918ffb011e3fd231ccf7f1e663e1c7c1808f1e1116fe19a89f284c73ab46f68f591eb63d7c7958f5d0116098a16ecf5705ba3ab2016c02d0df61024a13804f083216fc072826913c916fe37d86332072110422385232689016606f81e6805b1024201840b1192509c027801d005a010c043801900b6016402e926101ca40d48d28269237e16fc91c811d166e227a2dfd28f112e1b940d0843c84d3010c0438019014e18e43fb402d8812100c20588c90c3600b413486bf0b7e1c0c85691bd0c66073401884c5104916fe027861b16160c8c1a18ead1ece3d642df8f2a8d7f09a4016840308162324a1386bf247a41e489c857b03ae48441b5811d06460d0c59b8fae86470c8c9e042698812240401684090806102c2da85af1192509c02786bf0c1a48f4837884f11f2021c00882690af209c43b78a4f09ea0da23b7c5a70ede15ec81a875503ba1fea3b7c5a724220ac408e9013048a3eba134c01d0f9500b6204840308162324027861b04d200b4200876f0e0642b43198031103e0cfc9088825823a3adc7bc8f931e6616fe2c985bf18f5207e846878b039a1fee262811c8edf2c2c1a1838f0726169c7958ead1bda3d9c7ac834502f201043b7402d84d21024201840b1192509c02786bf0c1a48f483c88f906860e3c1c9935d0b4e44242bd80870afe05e41589211005a04748708f3d1f723f3c702912323dd09a620489010812100c91e884f071e0e4c134826702c51f763ee84a5182d1f767f684a91cf912667a18fe31e3a3f840478fe485373d8c24c829a8f9721d42c247bf9d4e26247794007800e3fba0b2c04f003a0592167c2cf0eaa2514792800713324bd2003cee31e3a3f940038f428f173de475b8783859e26623bcc11d1ec51dce11f82e31c611dc6771823f1e390a6e5bf829a8eab22cc2a6473f9ec60b6c72447199d620b8c720429b85362ba2384c97124f10a6e4db829b15c113d627a84408ddb3bcc7c3824d1b9d1a1e1838b3f0279198e3438662860725a410a83028dcf1c2497f46bb84963692348cdb7049a3b3a345c3ff0e311a26198832f14f51a1e4bf832f066a2f32331caeb16060ccc519465d9d9e49fc7da4609967e216a261c63f098517ae32f84be8b933b4c93f8fb88b6f1e2c48244f99d8e3d5c1268dae8967044c0f3434d99ce471482c421182060842184c63f09f10b2e40c84c282cb20dc4aa40cb9252447c42c404f819625942d385bb009e05945658a2b15ba0c2406588b5096616bc1a680311d5a3d8c328840524fe3d620b2c04f14562b7418480cb12ca2b3c0fa813702ca278c412881f0e7e1dec0ab82cb24b9169e9f78a4b064a2d122a6cfb913323b4a259c5bb096514b65238b7106662d0227fc6630a7d0e6e10e8c5b00ba24ea065c0cb073608144a78257040a474c065821522ea22e48a7860d01a2210c3df439b8196095c1a1434d87421bec2f58632819716ec890830d009e2b24515839b067e12cc37d83430bea2b748e990bb20720c241c38a9515a2) (ReplayFast.packedGroup 6 0x12a442c4113a2be41d207ec8e31c850336089810f131e0ae2040c31114c1015e194831315c9002e35e8f2a800b3abc93f8f6880071024001802d0102002c85e82cf0b4203f40668447112e102c856840108fa2c4c20180050f3a109c27884c11c5a1f0c02b412795ba0cb4515400b81020b3c20590ad000a049c00583651f8e3f9409a8ef2801700b416780030832049c20192e7120200143ce800b1cc2092c70e4127805a001404082cf00061064201890125ce102c093879d08ea058c4d78a2b07d64dbc62444758016387411f8e2e87d7020420583d5a15a38b2093d2e7215a100c2bd853d108e228a005c163024a0a944844003801602042d080fd019a11f4a1b87cf085e020485e8401081603841678403000a16840018fdf1dbe3f9478d823f07d6049a001c4751bca3ba477a8ef31d3200ec24e83d50f361e943d3872b0776000c77881791142142470e4475808231ec4cc87a5047e1cac6f392a3112e3bfa005c00b005a02042ca910b081642b41678403000a16847f28fdf1dbe3c6c11f812704ea0fae13b88971e81049e9b984ad2165002e01680810b2a442c20590ad059e100c00285a100164b9c0938ee91c3a3a6477984a30f321e6c3d39077095a15f2093c42f07d5002e01680810b2a442c20587fb08320b3c20180050b4248a4a1b842f09ca2be41f58de51dd2387474c8ef31dea00ec25188a10f321e6c3d287a10f4e1cdc39587e720ee02b428d800b024d0fae4cc823f1e42379c717817d10390b3e1f582cf010242f407080050b423dd47c5858b1be600ec1eb87a50e5637cc95188971e610fae20580050b420204167847d01fa03342178f89286e1f3c75a90bd1eea3e1c24e86e30f361e9c20084031e0e3df483b84ad02390b3e00292e7096102061918080852f227c779413584962662040c40b052e020420180050b4200b41a18e031f6a3f247678fc7279626643cd8135088e1edc200894304ea48a49ad8f3b12ba132a14bc02d000a16541a1910b1f6a3b3c09a899881030c8c040411993323dd2040c00506863d7a002c409081611d42018005005a020423e8900810311d42018005215a04642d0802d052e2c4c85e93ab01fa01f40408401112e1e743a886c9019a182421384c507d610bc08e82ce87d72c4c201811927561b2426280fd019a1b1c85e9363215a00b43e3886d023a1dc214bc02d000a42b41f5841908ea100c08c85a100da27ec3ce832b084e220414b84470a464f441528b8a852f0ebc00e859521ba212c885811d24224414609829688eb0464002847508fa1124201922908022154856802d0f1604749fa916528120c544294475800a42b41ce8119005a11d49b18b13037e4eac10280fd0d921b1c33d80cd0ea2100c262889d10da23e223ac11925ce216a002c005005a11d420192290e2511d644a800501a62c4c3168bc702321de2002c32308ea225408c802d0f3a220443a8005112a2c4c016811d080620e46314475800a00b444a81190b42165458990dd2216167c8828bfb0eaa062c21781ba800b225407081190b420c8c7b18f591bda00ec23c8f6721621e6c3d287cd0e563d646f6803b01c24a8c0028f2b0bb64b4c427887509ca3d8408e848f095a11d223ccded00763ab42c98c7b0f4a1e8439587e708f24a8c7954479a5a610bc2728f650a8a127423c851b0d1a05e40c0821e90ab3d647568f5b1e06215463d477986461de244ac02d1dce0464973832300b9216e472805c904b1bfc54645d786de4b622e9c5d30bad15f6859882515010f3655e89ad08ca2aea08cc343073a168419f88f3080624149b18b130102081407e9337019a0f3442d9265217e1c1496d87cf114e109c9a2853f0af215f417b92af0231216e2d0840301020e745899363040a4cdc1e680fd019a42f40168751081610243ce840110b6109c08e8771025a042c292921f06151dc644a877115de1dce51488a28ee31dc43b98e1f095624245208299127924164798403005a10244808403067e00b41a1840b24221fec97390ad07d60ebc870912327d24c1a480d22926ed1f063e0842691e70cfc1a1839d005a1d442058403081242b490888f326c62c4c03e8081217a081407e885b08024cdc066889d10da042c18586c90da20ef447cd2db0f8d23ce205833f24220d0c20592e7215a227608e93ec88fb034c07e43cd81fa033485e8b130cce131c1e6885b042a22721e6c47d022e109c1e68be691d300c48ab871290472504459481da6ee00c440e8823121d239616d82d91c25238e1718eb291bb4b6c21f45a18816168246bc10b1f2922d616682df1d8122ce01887e0905715e4415441188224f8c14448ad9d6a088e16c8f5e80af42cc3108f1f1de6382c7f88f4500ae09dc11148ab9d6e0b447aa4509821a142241cd2111071227e4cc8fe4913b08645f34861934a21844ce45a1881211042d0802d10d311a44c245a1880600b42d0843e8d3721a44e445a1875e261486e869b0a461a842d087252532047431447d98fb22272441c3a1126105ee7ec8e0d02f63a1a40fc041103d21ae271904917ca1dda269c03110d64dda265c4cb09a52206385910b0ea921d6223931f019a2582265c4cb21660a8c43a8a8b151d21d62678c1489a72a0426982a3216521be1688f5290d32d6c2328b5c90b7212407e46458db21b4c322861290ab)) (q (ReplayFast.packedGroup 6 0xea2368c6d10c9a2ef46058a0706a22f7a3bcc2b9010d0e2e045838a8da32efc6068be106a22822302c6d1094e3b822d1d0dd0b4610321e7c605079d1b4677c8ee48c0b127c253860489f71b2436843cf879e32920b6c16d09f51b4636886d909fd1cce3998bc48e9f06cc86c92e088a310fc22887b28e674a7483a46eb857213ac41e46b380763792344c689059a325a344cfa105a23b6a304c6d10db21b7427f40cd819a0aea302c4951fd10d7e1af82df05c238722f1ca511705106e3448bb3066a106a1ebc3d70bc5023e0478313065a2ca2280c4df0a0115960d39106862b0e741d18b0b19b10c3e18a8327061e2e8218acb97062a2ef2198c01918c90c7e91b93470b09087e7ab8daf01ce37f204fc09b013d0846009939682e3111c10f8440824f042c3a740578b76049c2d7805704220efc3178701234a17d42c0816307fe0e4c0b8426d86621cca128c0310c6508462dd8211024f049c19142418b624192108c0570e02052431980310c21049e1df8056811f28e418a8a4a80af16ec0b1808f00ae38cc271408f84a217cc2f68779009e007431786310b7616bc093858107fe05c41b7821120f2260c047875104da0904302426d809e023c3a885f30bda18bc00e863120f2260c2c085f5073a42340e6876b135e27544e989cf138226fc4e586eb063d023e2198241011e26344d789990ac90846128862f0c6216ec2d781270be617b4027801d04da322c42284ff09c505c602789f90c1205c483c8b0b042105c613686b303ae05c481a91848c1327e402784330c1241e4585898c8c1309b491588bd0d6518164d98615136626f44f189b08acb3ed40768db086eb26544e989cf16322702128c251009e1d444e98995139e111c281870d0cb2196c4e58e33138109462b28779009e16ec0b183ff0482232412886050df60dbc56c89af15ba2b3c61e81fb13c602f405a8609159509462dd816304820ffc2b2877904a22b3c30286fb06e918160278633207241bc0188ad10c0a3d7c2258f5a8acb16ec2b281628c6b00ac92584e28acb1c0c319908d039e40d40188f591b3a3c0c01a820f1ece162c1e0804f003a16d41ff86331ebe3d6c41b90b10b3618d43cd87a70aca4ba42e38f5d112e3caa1b0c3610a7d0f5e82883d68f9b1184568460595ba2b2456c89af0c0a2b423e3c67f071902060f689a280af020402b46058de21812047cecb1d463b3c74b808f1d9908467ac8cd91b3a3c0c7af8ded1e560f0431f863d006a014c8678f6104223d2a3bcc4c90b76058a345c889288d130e882858504c2130a2dfc2e31add120e31f848286630cc419785be8663266c19889a688371a24531431185b20b1c6bf42519f5a3c446d78f571f5223f47d8424b849609446c3421f883614c20b1c31102c6049c3bc886882c70c4409388690ab60744093855b039e0c44206870113da16bca2c862f009e0efc1918469085e1604813863f043e1a2c0b14177803605da188c12706220fec3e3873702922b74234941e8f8f049c856861b0e0218cca2c832300623d9c7af8f5b086e10a46f690cf13023d723cccdb7029a398210fc127077e087c09383bf04890c460938469271e0efc1c98127077e0c8c3cc83111dce1f0e85787128f3311a4380863300623d9c8a18f570d2a2d823c5c6fd0d4e154a3bcc43528b102de2c180b68afb043c15d44b38afa3e5a20cc4b3083114f61c38acc8233046475a4427a016109c18843299d2e3b2c1dd8ed0816302c419480b104a214f23b8c45b01b645d2127ceb51b46093c7af4767817222ea0a4c149048200946bd4751a19e3c9c7af47378b2e442a399c993137a0ccc4d9470b8b4a2f720bbc01902ee218a36dc153005501a6034840c8d7b01cc0f987328d77441c262451d8a3a01a2316c60117b5168602a897a824f049c71680b1024e38b46dd85a1009e26bc7e380ed1ec5176e16f8fac8b43049c2d0862d1455168609385db27ea168456d45db824e176c316ce2d0b41176e56e8ad903ee13743858bed0b3e442c2d18f151f7e176c58c90e90ecd176e56c862108ca17844d745a18e16442c8ff405780ae28d418a8a2c80af0cb402b457d85a23b3a29ecda5049e3ada284c86322e90ca635d8d88824f049c194832b149513c66de86931b7d134e1638eaa89970344a0c44b385b20b5476d44a191ce3b1a213c2d91d5d106676982df1f5d0ea608782bc8623402c7ab408186520cac04042cf8c261152134c88505c63a820d0c4a10fb9065691487b281eb27fc4cf84d5140d03ce21380f31436118c5f940f388be11944fe40e58f4e4b7a043cc8710f501f65b08b3b07022a8202dc2e31cd5010e2308b38805b21842328a788007000c01680430622016c07a84190ff6039426982cf0402068202dc003005a0c4407987510806102c204804300da016c03e80b3017600ac2a086db2246230c5208b5f16ba2a845698b57066a45ba02dc003005a0c441d784030816102402184190ff6021c07284d304d22104167819500b64d340b68489098204743ea40f383ae03cc1d44311873a0e8c1d0871306820c42256c04f18c21c4a23ec4df09f9067e0cf819303cd11e6971890721c911d63eb84e2884f287c611846117ed0fae1708e4486cb0b84709410f821e12ca188c3a115c63362167c043031a066442041639dce40d458540cb8196) (ReplayFast.packedGroup 6 0x14a42f785f7003e1bf444185b31035044e01184e100b20cf400e882b022604b487382030a56440c3648175008e4b1c3be9013044e454411e819082eb20ac11e90150e9e4364185822722a22cdc17c80048227007401184e100b20cf4415811302ea021c24380cb032b50b4122823d000905d601184e100b20cf42a88087129a226a089c2030a56440c4408ca9035e1b2405e816702d6217415e822d0615016602c852922e2007c37e827f22e60744241812d019650b414a40599056128409682030a560164023811191ae04ba02cc74f1f29008e2028023025a044c85d80230222066405a818d008e016408981110046066405a80470a5e007c0ba847b17d505d686d8f9511de48b441780d92461044608990bb022614bc808801f004613240ba830d067a04443908966822305e411e923122a204448508195000904468a8865117ea04420cad15110ea224416f8eb107a6207c95641758a5e405422e8f9511de4df491687cf02ea099c0ca41138046044c096413d96f22cac58c8b7280b3007419e83a1027a067427192c72512199c02c81f8833b0cf411392c703f1044e011819d016a011c089801d0ac6138c944881907fe0eb22b1c199031a011c264833d258e4a243c043eb8ba2226a0cec82b00460fac271819d0afa404480a843f072a1ecc87c83ed0ac6116a2bec82b0046044c0ce833715da2104217882b003a16541ff82cf10a5067608984e30e0e0cf41d0819c87d74bb401143ad898e1b2489641918faa2cdc75741139056008c7ca810b15da4ad40898191200e10fc16ec5cf113506460118f9510562bb495a811325c2042c0c8870709c60676333895083231ef416e922b2375044e085812d09c604bc0c8819d0a4a19840a281e712c2494a011c40502260e74250833700460eb400f86ff0c5620f404343ad8046044c2508337010e06d41b0c0cb27350b361ce8201035e075c0b5817f8752021a011c4e30226128419b839d003a05fc01185ef0bee1a8430488b307d6021c0da909714820f3408f8e3f05be384a011c33702fe10bc415802282ff10ec217839d0a5e06ac100882b0d6e15f442982cc82f705fc0bd411386c2128419e830d09920eb4219808707fe044a1d6c3ad104730a4328942c875b06cc1e584ee86c3128419e84e30cce0e8400e83ad006245444118b4b044e1c1c1468361121d0eb625084e3067a0c3426483eb075a1f644be84c9048a260c291896110c10eb61f5843b085e140c186852f03561adc1d6498980a22742430c4ef06fa21845a14983954e0df45a041138226138a4c0c0ed01d635924bfc107098d25ee86a812c87173d646f68f2b1b3a0e2c7af44ef953a2a9c55484ef135125a6018890f22a10d464e48b4916762d749db835092cb273c5b782a71681053e0a781511ae923be8a8842684ff1bf413f4287850e5062088c11113a51e061d08f950d12138c0fc8b4b0cce051402cd28500b104460888b4509de2dc2330c2271c6515ce2b986610f010446610811117a1128625082d585b20b5416d8e188943128416f88ee92c3138c1f684748bb7176c16a82d91db1257688581488bb7176c76745cd8b9a0daa4a9cdb1092e36e24a2c10f056d0b864a282df05c2387a47ec45508ae1b2c47e430982fa0f320ecc57303b20c224a6c3a105ee172a4a2ce7305c63b6a4a1c2e31af920fe25484951d05151e03e897c889b20fc2a384a91f210f2625f84c10d9211320bfc17f079124f67fc849b1d0d24ee6d380e91bed24e67c7849b1c9524c6747849b1ffd142e282850a878b368c75a8f7d1f123d4c7c08df31f0a00cc02a83c491ff154c47f855492533fec24a8ff6923f096c001467b8336063c33d43ad875a03cc32589fa8ee706843b94917867a07e46c984e286b30bdc1ac853e91cb035c22d439f873e0ada20fc02b01ae107a360c8e513e1088611086c1053e5002423c8471de522d69fa88b514c924460e7902c810b021400149098dfa451a482c3b50e0d05de0bb82368c0b18140d9419587fe0652480c883067923f60e7855891f303b40758d6089a313344d0422184422e1c2688a588e671ccc19f40238a62021c01182b891e7091c11f8d8691cf135c26d885491c7238c27148e590c227ba471c3e50679018e03180de917b210c96d938291770e8431e9221204d05fe0bf81811bb922d630a931891430cf423a81f8913f3dac16f8eb482271ddc0898474913b492c15b48958cee492c169c2e705150b361668e7105a63e72285ca031436142c50948919e5e49fc74f48899f1238340738dd089a3134426e8a52910b27844ee84cd1419220629581b290f704b46134605825e04240d84035806a00fc6b3456d801215b217cc7d50c09016643182f900b10b3616682e11ca907e60fc84e290eb378493f8df087d70fac7b541ab83ae073c0d5448d891a3dda3fec28d0cee0a2c36c86d305ce042c3fe477da5da04bc09e810b06150d8e17a82f706c61df40f3486188be11944f4485988c62eba42ac86114ee118c547438b8b1e0e2a429c0f30c9a27ea2c1c5830a7d035e06b8890908f49fc7f247d585be26643ea401f8d96007a22ec6c908b9210645a8a92907306740c881e68e67138c5f387330eed160e2c18618814b029440c481d8e4a43723fdc81b0d591f5676b82d11f351f3e9098aed0c8248e21b1c1e706c6))) (q (q (ReplayFast.packedGroup 6 0x3c247bc8eb71f0e014c17188ab257a39248368d62896b01340338267081a1a4419b90bb004612d41f6812d030238b413f8c7e896b42ec09686a70f01099e1b08267009a019c00e833d0742138c333890707fe095c471884a857300740189151110617441464267809a1a4403383372176008c1c384e3025a099c17d87d9113a0ae217dc6a7073a00c4360818084cf42ec1ce84bb096a0bec0c0404d80ce0134348882b0b72095c97186770046099c45e939a84cf099c32684b78ed6274a026c04d0d221c1c2ca874e86c31a440028066809b1a44033839d0046138c482804d0b72226c4a385cf096e14741b0404d80ce1a441ce8023120a138c21d92db009a0ffc2dc825725c6251c44a84b72736425c32982668f9f159c415839d066e19a44a8474f8d224b8c2fc92b30e9d1f162f784fe8f6700c48a883a30a7d1e063b981808ed747ec5ba474f8d22019c002833d129a4d72399c64d16e11b4e1f682ce8d83032c25b89068d6f1b045d8846510b11ab61c787788d4307ec49146918b76019a1cfc39f1151172e4e089d3132a49644e745718d3612c217dd0971166032a094c18f025108be89c892d0519019e033822f0dc21b2c369881c845f0bec033801d00460d0c19f86a30d3a0e74117451da732237217dc067130908be4a0853e80cf17d4001806683a74cfc4d7404380862d02033c01d0b2a16bc318862f067e019c3488145045d019e1a1839d067e18bc31885af0b2a00742e582fb0bda160433281d30c7a15c41c891a50a3a103403388bb085e0f3c08e86a08a3b172c00e862f0b2a18c42d7833f0bda19942b88a4307210bee19f862f0c6216bc2ca82fb0ae20e4428e91a51489172e19f83430c5e16bc2ca91bd039a08bc1a191bd039642fc318862f0b96236428e8a448d43119c56946918b2a08749f185cb18b6161426183ff0ed5172e10e8c5b0ba2172c17d870a8cc32724304c9d50c96274a2fdd3e916b91756096804c8b474ccc512459f94ba298a127c24f0497092c348457d8c1a4e822a3c7d907ea4e4a033d04100cd143e4448981127513be14189028833189420640a5814a130218cc4a125c23e5215ec2bd0631068626481a082d3036c8f240b5816a05a21f8c39d10490fbe1c38c1c850f175414343cb843223521d6c21712190d4600e804f11c108be2f5822e85ab242c4674111842e256a05ec21911f5008e0118005000602f421c85a2817b0014011800305aa10d41ef80bd215a0444716933f135e273c4d489c90a260d7205ec2d5086a166400f800508560f7c011800302c60c342ef83411dce21a405e847b20223e1c813827e85ab008c00280030b450b361a18162832b2dcc5b4850f154d06065208b5d15422d7c5ad8051163d05ee4e48b5d053e2c3a088c39d040215f205ec0bd204a38b4277811122a250b422c827f125104466fa8f6f03023e4205ece2d09de05ec13f83ef0795001608880bd0856166400280230bbe04b400f8419215a11a42aa8567105617e497181cb039e1f148d9902722a211341a84111817a10e400281b300464d341ef801d10e204bc00d810b02260804088833d2082167a088c111036502f60ca80050046177c05e8211200e0b3485683ac859b128416a82e1067a0684a16847b08d2151a05ec19508660014011934d017a0fc489690bb21aa1b244158337059a4a24576813f0b3f047434442cd804600140ca843307e242ec41582cc87e34d3411e83f088f70474a04847a832b008c2cf8195215a106609683ad9c5a0b820cac59f000a008c20c8257075a154c23485550d96073c1489151108606521d6c419067a008c12b8005087e08f41d685cf0b661654628811c8833001421f85cf00461064234889a8b3f001421f85cf0b3e42ec44d459f800a008c9a6823d0832095c71683ada63a0eb4904915088f711ec4fd88e7033911ee53293f5116a180423d807714f6135c53b419da60e0674490457da0221ea40d945638b2a0ab214ac295083d15469768c64827b04f452644199c5a106223dca7117b6221c5ef40058046001485684351c5a0e7411e931d08320b843448031066e042c4548aed0d4220aa1f9cb47271a2dda002c435047a008c1f9938f0a52091443d800487e710d4217823d00460fc6716931d075a0fbe22c9150875b09fc14b439589424bac7ca42f989422bb47ca4005a85a01f400242bd86662e5214ac3ef11c909fe61d9395139e118c5a74267962e275414f8b76814b07540ee80a4803f007c8db417b82f613ba0f0c291121e075c872419d88ca07820c8c5671056005a02cc40b04b9008e02c90bf0046064419f8059073a00740ce843b04ce0844271866704fe17dc00f86ff104a1ab42fd881b07e21dda133c19d0046064419f8059003a02f410084e30cce099c862877c84cf138c05e843b035e05ac42e8beb07e64314399419d8046064419f8059073a00740ce84e3025a199c133827f0bee007c37f88250d5a206c1f88475010d09fe011898484cf008c0c8833f09c6199c02c839d130a17dc2cf87e083630ddc566419d8046064419f8059073a080427181450cce06740d99011072a4bb42a092c903624a143d941b1a1f220ac37f85fa833b14bc4c2419180b243540bac12d0941016601183431dce109a011c023217e101402c411390ba06c202cc02309c2007402c833d0226) (ReplayFast.packedGroup 6 0x12e602784050009031e30d83510062258c5108703073a130c08e80c705060bcc2d5868887c700c40a989851442000c381861b06a2013c147828d03ae073c0ee88b904620a242ca84df000a38b421a8439080a0d74818850a86f71c14881812c864f19d41bd8698864b178c193832514b10ebe36488d0875712e40f3400b9ece37b40058f588753169c12243638bb20a1c29f42e1998e47142f341af9c5a01ea066c363019905fe17083aa825f04bc0a4823d067e0e140bf85dd17ce41d41f1417f829204bc1da9102825f052411e90bf225a46fc36486c7075e1e740bf83a903ba06ac097833f06164b8491c941901ba06ba1d4c23d02920cfc8df823d225a0ebc36490bf04021cc430c86e5075106be13f857e82ff42fc8df912d02fe08040eb862d035e1b2c447857f04fe18ec1f683ff0b9918ee21884548c5b44b411e86c901860524023877d067d05fe0bf90bf0c33052411e833f028a177627185cd823a119a0bfd1bf047a0ebc100873103ce1b940c6817e8aff1c3484744ff84ae22e225ec21d241111be3fc879710f9116e102841381a20b2a1d8c2a3065e0ec21dec00302c50eae27083ed038a244422d43578dea117c89d846e85f73bbc55542e187da1b2c36c84e10eb109a68c08268825f000c07d8c3f004e08141ce87a903ae04bc935812c8597000c07f427784ee1bd4582427796021bbc5814269800603ea097d3050006421a013c047008a03ea00ac015004e04ba12ad39d148d09167ac8ead1eca129c93f4219923e4c742338eb70c520b7c4558f6f0d9a0bcc0858357001e413443141f984aa000a0e3c53f05ee20f20c0c1810062185c45f87d8830311642e89419204d040629781b2819f10d400f40b38dfa14a42fb87fa80d72ce422f8b4280b714bc358404d817604b2003d181017604b4003804d2302165412b804f087610e400f91e917f648ac2d985cd00b60cdc85c882b0ef1016e070808720ea032c31d94151ed23c146cf846b1d5d01368c080070186095c05980b90176016c2d9806b009a081485c83bd21061b2442480cf081a42241658117010d033e21b8218809b02ec19e804d019e09143588523038e0b82067c0e1184e18ec067404d87f64844026406b9c46016c05c80b30186095c1ff806b0056040485c919e82030cf448b82af03f1033e7b98f691e0a367c4c38eae80b702ec05c80c304ae081c8cd90bf0f8a03fc0678849067a016c0dd8c33086e106202dc24501c21014a17805a809b04741704007a302001c8cf838723360ed419b8257047a013c2dc85b32012424c94786eb009a1a9c34f8431086e0404206878b2112060434f8619123613fc25e9123274d040634f86a709c604040c0c5dd00621f62080c69f009e186427f80ef02021f6413b8268809b013c1da838721261bac9478e2323d242ec8cd804d0bde10e430c890705f6103425e818085f742ec8cd804f09c60bec3ec404d816642ec8cd83b5039216a4354874f103610141fd804d08261afa0c0c0cb03010866716939b0a2250bc747400786de095c186804f000e177c8c091e9017610ec21984390726466c8a58219081a15fc9c193ed14ca04749fa84b115820eaca06862c8aff00c431d890722461dcc33384bc8433466c1ff88a0800f46049c8919b1c5a001a026c4c9086e0fec35d811c800f388c9c880bb0172095c10c857f000e1a94451804d067a0e3401883588aff4e447118219233602ec05c80b304ae0ffc2bf8523114115fe711806b23d24c8c21e8bfb0bc2225c2d486c7067a0e343d8857f127d1c865a08e9d16dd08662d985b90176095c2168437220e4c8c19e8721071a0c2c36382b104320d544aa400781c24c8c21e8bfb112e0134a1780071af238c470f89871d211f1e465829d06a11e2e716878a8f8b081c8bf405b80b635c470c846b1c51071e264833d023a071c5f3405b80b63b5a03bc07717b51e2e63f88468acf159c97185cc8f031a8c34e87c48ed720fc49e476580ce231a1bec37706fa2cb21d4c3a9061518ee027863a8e9f08141da8093266e16a421e44b989722472334c04f2291105e2738416844b08946d0463b80622cec5ae8bfb279d16a60e488a70d5112f625e85a90c7619a2390c33d071a0e4c49b86a88e3f0d544a2470d91e61d92383d383086e1132368c58d22d649ea360c04f11d118563eb90488a231854289851115591a864098b5c8d2313cc21e46538b1e42aa30acb730a2e2a9a0d8c1b11529173606185cc8a3b1aa43e386b084c3098426344bb8b2241ca0cacaa5032912d630a86a083e7185425a81f313dd02060f5808088030bdc38f4069880201a2227c9c113a6196c2278994896b18543508a68889f273c38689d2879f2a9c5b9837b166101c694483ce80cf4844038400580ce096c00243619ede0b247aa42b986c2008a026ceb711560b8c9638e48800b1a44033804d057200141b0c78b215a4e3c1c942b9809a1a44033801d09c2008c15c833d06c245cc37e86a7071a15640e682570bde2504227856288f700c4390915086c30134348806709c2008c15c8393071e05ac295882b06de177c00e83ff0b72226c97185cf17c61474167848701961b4215cd2650e0a1a9c3e74267928635aa026c04d06c21a9c35184b5003a019c13385b90b66206c12b8691047a177c186833d0572210c850847b1b4a)) (q (ReplayFast.packedGroup 6 0x7a675d82d103d11b762028552878f0f1c49884951d151b6e254893883a307443d445e383a2178a33dc1d10cf5027e0e8809e825f074409746d783a21e02003c1d1000d071e0e881c6819b074406646d583a21c7a367c1d112950d660e883588d8f074449946bf83a220720bbc1d102ed160e0e885828d73074441c412783a2049a241c1d109051a060e888f4816f074405b450983a21422087c1d1021d09860e88260833f07440cf45d383a2174a33cc1d1120d18fe0e889128c7b074448d463583a224d22e2c1d110c5168e0e8883c8b3f07443f5457383a21e4a049c1d10125158e0e8863e8a9b0744397454183a24cda29fc1d10c7914ee0e886f88a1b07442a044ef83a214fa0f3c1d103cd0eae0e883aa88d7514402b441585420a8c4ea804f16ed053e0a7915a81bf074495480df0f510dfe0428926855f0dfc2a64183823e1c7482381bd00da414c0c1401380260abc34343fd83a21c921ebc03b07ad0a1e9148897050d02a630592290ee1021e0548e6b1ce2021c73b83fd1cde171470c84091ae214ec71f43fd815239ac21680a91cd6376c1fe84091ae10ff670c80871cee0ff4a118e3e87fb021c73b8e190b1a1d743948e7101d2417c004846a81530ff405483f51ae10ff671f8e291c3201043b1875d0f46021c8588e76815338644498e3e810f39c471f8087087610bc21a8ddb1cde39ac01d80eb011a02a439587a50b1e4a1a043c08707fa02149a843fd810e38fc73a8e7109de35c41fe8e6d006210e42158ddb1cde1154075841489df03b421c842b03660bec4e4850d0a26145c4e689cf0d022752043ce6b010e396471f81351c31021e00280851ae2021c736805501c239ac70c859308d7176471f40879cd6001404281d11ae203840038e1908d638a4851808689973e2c6f98eb51e620b8601c858d05c10e760258047088d0c56353904e857b0af42cf8a7a822304444d585a283a3074418a929519b10c5618a8cd7257e0b6c62f43158586323a0e8c3150d9e0744466839d0dba1b5c3d943d78b8e0f5a0b9c215106e18342b9817280f301e439386b8896b035c22b43c18782015437342eb87f20baa252d2d3088511fe4f38ba7175220145be43c7895212921e1c3c3078d11e622f8e2087430e84333867887d703fc4b54363882644da0f1c1e306c50ec60fa83b0875b074436f41f38e0240e20ecc5bb03b107c60f98543096902060f8808085ab018427740ff809e03fa15ac08505a90a1611e895c802b00543be426183fe217a089c0c30225086e0e8896e842f378c4cc8dfe82cb1614210816483df012c81241818b720ab2088c1eb03da07bc4cd40ff810a1b5415a85d10996420c07f81cd043617dc0ff838d030211fc14281108303174426582612106322c2b1816304ba09842e884cb2106322c2b18163042e322c15a85d10996098484180ff039a086c2fb82850f0208a40ff9181087210cc096818108310ad61f590b907d617dc36a85d1099611e46458261042e158c0b180ff03960974114822b075a46045f5809701720ad48724563800e0ce223cc3eb01fe072c23c80fa88ff09841488227059911e610b89410bee322c9158beb012e02e46cb8479055e1b6a130c2610d7e0e8e04290ae84c31afc068826100620a4486286bf01a209840188291010a03ec04b85d1042e08a41ff8563017218d2130c6bf0746174410b8269012e021471186c7000e01641ff82290b2a158c05c84e3005611fc13046c7a18a1afc13483eb0d8e2fac5fd812d1b2e0d543ec46eb887609a2370cbeb27f91b5691580fa8d8f2e8c35fd22b04d11aee9d790c68d5f08f400145158a5e4042288c2fb0a222d8428a8b5a83b310140ec41ab91ee10ec0d544a5894a24c2072c033201a40143ab846301c91aa602a85d8897312e41ae46a58b264a1a34cd2d3012e10fa283c6730a0e2002344c1d7039e06b2324d26f113118ee1c68391073a241a314d049017a38ca24ec331121d124e0ee83071259123640c826085830b042468f788583124c24e8f8c83bf069435841d183a219240ef80a713320b020efc23d00061cc20e8c1df0d9e074436e84050c5240b485b811c8c5b10e400246198d5e29545b944878dc21b2c36c862f12a1019e033848686c7026c1b145e7811a4a5a143c455050e115a2d0d27f1b0216847654129821204a22f1c007068517761688da88aeb42e41a140cd8c7a033203bc07714ed142e0f581ef147913ee36a84a0897f13642ba435d8b760766318862f0b2a013c00e85af0bea12fc1de800508120fec9088435085610e42c0945903b20d7225fc3bd0bea16bc02783150c6218bc2ca801d000a13ec20483fb0bda10d421584390b02076431f84bf06bb047499f850b06ba26ba27dd0ad068112fe27d84be86635144198870a862b16ec1d0839d009e0cec1ce83a115c60c522ecc24d20e5130e076907287eb096400143e38e52417a1ebc58b07ad0e9637f86fb1dcd0d96381834286a725f416f8364832f031c19f412f90c65142063c98507c62614063839d0e06000c1d28353040244b40978509032e063c25c92651c5a228a1f1c5950e060e7430d8351006218f44a688ea86a70bec4c2804f00060f8c830835322ea47dc2bf83f50cc10f8e4c28003009e35b49c980ed13aa274c4ca84b90f0e2ff2063c98500060f8c2e88595018e) (ReplayFast.packedGroup 6 0x543ec80db01ae005410390bb22e6454406e80ac81b7016c06b80150016081c85d819f067a0bd423d87d880b7056402d40d78bea1bec0058207003a09042d88c04815b09fc9c9408b8a5e441a012c27f09950056012852f02ae111c01290bb067a022c005804b04ae0052045c565075d0096012808b040e012c2fa802303360742045c0250b3210d4025800b040e007485d85ef087240441c486a30d3a078c04580b501b6035c1e5810d0c8a2402045c1e30b32012c0e792ed01be095c3fe4025840e0012005c2070016022c316800b0116081c002800b004a14bc808869d0d46077c04581dd039e075c103801d2176012c19c92c712820354185408ba1760c8c00582070342002c01282450712078c35181df034e04bc103801d02f23d947958ead1bda022c01c85f5015a1cac3d2872d1eb20a4c025810b024e4b8417380d709d509160978515004904be00581df040e42ec0d181a1084d00960ef812f004a42ec19190bb040e091413c81df02f23ab46f68f2b0b22022c213853b23da4b247ac42799dce44e458542458016077c103801d21761744122867f0e960e2408584271dce00c41d285f1073d0916005855103bd078e04d8c64825f011c0cc81d081ab0a2405b400b8016009685d83428017016c0ef8157040e42ec34681790712002c1d283231d5a3d9c6f680390b220b8479590d71eba179c814400ba1760c8c85d820703be055c1c481a7220e4c8c09381e3031e066c0bc9323220e000c0b1800b03ba0c1c20280251616111489580d50b5100960018ead048a04bc012400b8a1a0a3c9648b0b00163d942538f5883c7069c0cd90d703c6143496484448467171411c41df8466081c85d8ee700622c2c0ef8389003a09e477383a504a109f64e782a115b109e6363849c846709e48b9823316b509e60ef838904f241d43ec42798a5e1252119d0bb1676077c1b791550f1e1e143ec8389165e0dbc155907520fa407c5ac41df80b60d4c10390bb034317d47734159840e18b2077c7c701dd055e0d181de820b06843ee87bf094e3a3a04cc99509ba07dc09b8321013204143f8854b0a0619344ea90bb05f6047c0ab87390ef618ac4e1925c820b13740fb827c8133271432689d509ba07dc13e87910fe21f943a08233013103e64e089950a860dd407c85bb013103e64ca8b8b199e0bec2dd89888133150c8a8827f097a20c2037c06f0ca2274a037ca9f061a013c03780991c5a0dbc88b81210a2609e458e8b7480df013c54f812103d601bc18680310686219471687210a26152407c87f116861cf458e815900da04120edcad916de0a8c5a0410586de178c04cd0b9270101be1868a9f03d6048488b91d70a2613640de81370a9227043f79099030a0dbc13980f9165642e458d405f86ba094201dc48f1ed9003601981da800300ec1a5805f001a01bc18280990a4212ac1628000813300ec1a5843700bd01be24b806e801b017c01d834b001a01be21b8520801b017c00683490b1200ec1a5836700820f643cd87d128c610c418e405f801a0d241cc805f00de148462987e70f420dfa037c03b06960e6402f800d069210b4037831c80bf129c24f81050a4100ee006834900be0e641b3803b05d21a4c236852101320baa01dc03b060a127c62987e710120b7c41982d10e6a0dc4433837281331a4c23685210a7214dc20282e9093e314c3f184090f4e5154274405f801a0d2401d830506ce0264290805f061e0c7202fc5890a72017c1d840998852026418e430f85a20c3a04cc53919621ee4395803b060a00e4171929f0132000201dc03b0a420f6c18e851908520e621edc03b0a4214e465887b50e2251ac2488105880a0ba201dc03b07b502660bc81ee80bf162402f400d813200340828520875713cc1d541058b1e0d2c01d81050b0e0c7418285cf085e0e64236868d0b2a226c24385eb0b5e18c42b18584801b101404c85350a660d2c174842b086a0f7c18e8399001a127c3da87110fce51ac242851b060a447400044858a6a14cca2f446d8a6a14cc39684a726fd0ec600687af26d10c3e5f2837281330c3c219843b08720dc418e85210732026425387d10f360dfe3718366861f48ac29c8535086611645a68beb0876457a10bc30f1ec500be07d8751005e3d9c6ce8ead0c2216341fd907300aa3d6a017c21707f610141bf8ecf1da636047658de31daa187c02a802f143a281403a84d70e361f24236437f86fe36fc6dd8db71aba1d6c30f93f714390dfe1bf8fc100aa12ea1bfc0330b1a1764806800900aa1d747de83e31c01085e10b837f07620ffc157848513323eec7da858d0c3e1d6c83884dd143912167648ed50b1615b494d441180aa130a1d8c3b11d923b2c9898ed4876326647dd8fb30b1a1aa21bfcdb113323602197c8b908210a2e9aa93f3090902a61ff84050152102c02b41e583ca29fa103c085246506de373828b161e013c569837f036e081c20941b7809e2d7437b8a4107621e4439e832f009e155c5ad8b5d036e2d222abcb5b01a229047cc8b570aae4584a17437f96ba0a8c569426184c24dea145cb0f0d1e0214145821d044e29045ad8b1f10622d7a145c00701a22fec1bf828a8dcf2c3c59d86db840a021484840438086271224ac9390db6125472346df80620a3c8a846dd8a521bf436e43c79d1a0f1a1cfc883073d)))) (q (q (q (ReplayFast.packedGroup 6 0x5e402190bf22d20e42037c06b13a207b459981610086483c9bb8179066a01cc9028b51018a01bc5b793f504fe0222037cb33072e00c485f90ad24ca1324037808b8116056a044c6f1277901ae00180fb009e01ac5b780a7008642fc1b78705009e29240f58b3302c20e5c102817900620b2c8a380c10a0602b4037c13702722c9c5b286670c7a0e42035c04f166629245ba86f1097e2d72021c1890086013c38983230206076c03780ef0dea4ea4044806b24523e641f0856116790226021804f0206076c07781890dea000c389938505f60c8c04484c9030503be021804f0646022426480030e264e1417d8b4316ea1bcc0c1818880df010c0278323031202242648713095a05bc118806f16862dd43798363009e2d0c0ff80ee80df010c027810303b61bd40378acf0086013c1918189011213240018713270a03be0c182fa80df4ea40188043009e1c4c0c4816f02a6040c0ed81f7064609d425686c10506000c07080ef054643a459e826105f6093c03781b68313010c0278a3d14560a8c524416f8086013c08181db095a08740b793a924b24f220b7cb2716322dd2081c0430006013c3e140898086000c2f1816280873b9c044810304a20e9438081a1008609f40c489d513a6192c0b741a1961648a420183ff0599062615087cc82073b9c0c48005020506260ec8ee6820718c40d08ee700620d74264901b0112101410b85af0816160402b85630a7e0624021832302060bec10986291485084e1918ee701de00c4198892d280a21140b586e506d2066c0f4410384fa4aac56f810308290626205840509920224881832302de0bec4a980ed138a27540c4899481130d0c0018ee70112094438083a502c6092c2648acf15ba2b7c56c846f0e810226773804f161603bc0444103a55609f2044c63106ba17cc2f68031081612e420283ff048216bc2c085630a7e09e44418665108a124c19191391b6e3ed47de8fc51f2e2fac13890a70b1e040c24b821301120f0213ccae3096508fe11f82d90b7d08fe6c082db1acd03a60938d67047e35a2004c0e90b1a4dac839875d00120f8a135c4610579091e34a8ffc817b16942ca80bc848b0c344ab85bb064509062dd8163045b101402b40ada3c602b210bc35d097202a20f1c3e9089610ac7e141df81fe455a0e8c10b19d5070e003825c813302644e041af93a6270404c89ce83530d6483a41a38066471a0cfc08f09f607a20acc4f70d21055e023822d028a412404983ca82ab163c9dc40f1854a11940fd86f100e6137419a8f49247e472c36181c3037a03c2097c85709dd049e12682471c1d0406a178e4881c7107416740dd809e007441b40db85ee13ba06bc32f016d00060008810816b000407140ad80021d32045c0010e29016e000875280b301644bb8eb080b3010401e8e40804b0d8475b401594b600ba005c52f001617d401280da8017009404580150016081c00e90bb0d62441c99180d722a2216a012d0bb00b2081c0bc868d22e6022c056915102ae1ac41c4805b0886435c012405b80b21ac40cd818f02ae081c00e800b002a4c8c883808b217645cc02d80b50d9e03740088021083d0376005801501160164358910700b6081c85d80ad22a208f4041804b075102d602280b50796020c52d80dc816b011400e80210529020e1e5868680b7066c0c7808280b31654097819b031e022c09391a7020200540058207003a45cc02c86d922da02d402d80838cf64d04367405b80b621c402583cb0c89016e0cd81a3031e10fc22884530a76079c04186cf276a103202cc12f0116081c85d80ad22a219e400585950d3a066c0c786a301160054103801d217645cc36b8941023a18d436780590812016a097c0ad040e008a093c0ad040e0e2401141018116081c85d80ad22a20054005801d22e623bc080825d08161024421819d115904062f786a3031e066c34e8583128218d2056c5bb0015022e29780150016022c36593230c2e04040568769044e435c632852704ba102434c40ad802a022c01890bb14b6002c30b860d040e45cc7af8bf50ca20672045c52f001602b404581270e7e4192093c0ad0bea022a080c67f260502b62978015001647cc113910708ba0e24487408b815a022c1c490bb14b6036c0d192130a5e00548b980dd888e10140d740dba1760054103882310b502b685d8a5b002a022c1c486a30b46081c00e91730bee1b5c271811d00f5022e297820700461ac202dc843042d005604580db015a016c00a800b217614bc99180dd039e4fe414840dd835a4fe41ad408b8a5e0374056808b01b60e2402d800b220e4c8c10390bb22a200748b9868d02f2111c22190d7099609fc20e83dd07be0a54156892502a90376103808b015a42ec8a880db0712016c00a91730d1a05e4297844d0886435c34d84ca81b702b41c480150d461a7406d86d9038e1f64056808b0712002c10390bb12d24fe48a840db815a022c2fb869d040e42ec35187b30cf20054353838922e600142158527096210ac06d819d0fb22f1424a40db87be0074309920504d602d40b4802b067a0acc3ec408b8bea022c056800b040e00743a480d78c7a0902056c05b002a040202dc015040e42ec8b980d700b60e240d480db015a41d4093915101ba09fc3b5942c824f016c1c480ad0352035c00a820722e641d424a8570815b) (ReplayFast.packedGroup 6 0x163438b8fcf0f4e078a063c0a704d1006e063801b28a208f42bd80e901de197442d810301da03dc6c041038b4236c47648fb30b221042016c02d10a903de93f8db081df006c2bd85a50476514411e80c701d209d400483ff10b619742e481b7047e03b40a6899e81d315ec20280c700122904171814a818f03a406381e9022e1f6c21b891481d3006ca2885bb047a15ec063802f03d2045c3ed84351229031e2548008802f01940e681dd002e043c17e81470bd2031c0ea82590d9e06d42dd823d01d21d941fd868b1c4603bc42d823f0e1203b44e440ef821e0aec32082b701de41ac36a828f00620e2a077c02306d60eb401740e9880a0ffc0e681dd021e075436781b50b7603a42708e2324524bec3ed819d0e1103a607b810f057615ac15b85bb047a00bc01181910daa0e1c36f838a81b701ec0738df905a2378a03dc5dd1b01005e06385e9052600c40f481071f2a073412c81dd01b603dc2dd823d03aa169410a85b9005e0d3c00b854d22a20fac0a28301077e1a0c33c863b023a17e40d3807b0b9e25ca00bc06503ba07340ea8227002e0644351863e81b717a40f4810703d241ac7ca40d3881210140b140c78b4a019411c82fd0bd200a4149403f831e066c0f34035808200d201ec03f007a3612062ca49132a28dc4028a4681830454a1040bd817a1bac0dd40bd86ba0ae2057c005086a499405740b583b20012057c00503b2022a055c005086a02bc93280aa815f001421a8511000a10e405a89c9015e143a05ac0af0a1e1822057c409000902ae01485bb01170e4c01140898c321ba45ad4077833a136c4fd406f8d263f62035c5bb0005016e2dd83bc8013398402d8e5b00123764035842d1cbd01ae02d8e5b0b2e00246ec8049081e01ac7338439080a39a473283fb0a8a3974225806f00ee11a43498be114fa136c5fc406fa62a05a49ac845511fa0074015861324960472035c05b1cb6002421b8dd8801300246b7805b0812396a004ce171c7a016c72d824d00121634734842b1cbe157c22583fb1cb9002671e824d00b6396c15f8e5f08560024734405b9c7a00a411e89991c2d010e1548302805301ac30d806f0112483c0458ad91462022c035861b01124ddc021803100522b340558adf0cfe016a055c06b0112057202dc6ff15460e1c2778c11209e0bfc19f402980d6022404589af00de2b642a787ef2132016c33a8adf00160bec0148ad280b702ac057839700d6022404589af00de2b642a787ed0f0a186c232920f0dde4ddc02d861d0c02126456882c704be44aa057c345011606c41bc80ae8157022c035861b0112483c32b89af00de2b642a78043006202ac005941e81570d143f7909905f606c43a18adf07e228ac4768ad6811702240dc806a811301bc03580430112223404593e501560a645888b15162e1e1c10382fa8157010c044888d160d022e22d80428113010c1028413011602d40448add008642e4a0f408b808600c4055808b016b000c021820523d21422045c06b0062010c05593e500de186c044827715ba2b2402182050116034c165408b95b201ac30d8ad10c4211e43f687bb23220f843f8882103ee137400180430062388c04540af80162b7a045c3b5061a43a4057867115aa2b2c32b8be70352131a044c06b0006010c102806f00620a645888623161a117c2bf406f808600c41df90bf0112022c03780ab81562fea037c08900d601bc15289948157455c06885ab067d022e9f2806a811301ac037861b0112483c32885fa8113000c035806f053206dc091806f008642fc1048829215e4b6c8f4850901d1020696d926480df2b74a0f9169008501ae02f804315b628ac0378acb009e26bc56e806b15be002c17d833f050214f44fc406f80be01bc17d800b160d01be02f804315b628ac02789af0e060d44018817900d62b7c08f806f061a020456681b1016a04e456a8667025d01be02f804315b601ac56f870306a200c44fc86c70c6501ae18b805f86a2010c02f806b16ea4f7c021835100be01ac5ba90bf00de2c9c044904f21aa2ddc17d8b6f0de229249e880aa81130cfc037c04306a2017c035803100de02245bb8aa30cfe1bfc06d408986a2017c0358ea880df010c02f835100d62dd4195904f21aa000c5bb82fb070613e2035c043006201bc4fc833f00d602062008aa280d701bc01880430e0601ac4fc406f80861c0c5cd800300620e1c037833f029251443859061033d01be02180030e0600c40378149211a072c0e6892f09de0bfc4ba836d0ba20942037c0430e0600c41c3806b832e18ca02fc05f05f601ac02187030062255c19f800b018e18ca035c05f05f6002c9c4405f80d60d4402f806f166602245b78161241e0ddca058b5c80df05e46c5804300061c0c01885b504a208340ec8beb000a09042d78331017a45d414786650925017e035804300de1c0c044805f132a28ec52393d9240a28fc23082510bbe17d41938a4c80bf01bc021870300be085c128405f80d601bc044805f01020cd404589cf00861c0c018827317de2752045c08901020cd404580430e0600c4056c4b90c65022e00187508103010c040805f000600c44e98b3516e22d4c03980c508c2093c0b08397061a022c09b813916522d9c333827306ee30d45bc873b07e242644768b6a80bf010c38184c900bd01be0378a488113)) (q (ReplayFast.packedGroup 6 0x44e3a2826b0b6d044606581b6821b0b1c16d8e1481db1c0c0764097812e497a084c00b071903b62dd82172071037e93f80c980ea128c00440c59e4a3e4a061c2c11f1e3e442478f7a816710d405240a7814e20ac06180b30259030e8a8802900223e5417c810b05ce11ea059d151002204bc95482030a5618b408940a7805245440598227014d02ce01880110ede042c0f040a78016044417d9151005200c4008811b018604c4975942d02120784872821d04560df452d8c29019202cc4b2404585260b642694043814e4542013c12d002b002c8cf4011802a00440868028802b00540148045000d00560238015230200a200ac015004e0114014825d0b7600448a8942d12ca089c61484d714b601d200ac027005201142dd825d0022011c07d9151044e00a402285bb002208f402380bd0029009e022804701f60114014825d043a16ec0089151044e043c26480290b7604646148115106900460148045004e0efc12e85bb0b4a004406f859501da03141ff804b008e138c3bb814525b64a8402140c5804e011401485bb0022097411383bf008e38b403a9181096e0cb406240ed837e008a06fc02701be25ea06dc44710d61102008c00f008a00a4013825d0b4a08ec015821d0b760efc02380110dfe03b42ca882b25c644ac576827f01b6172a076c0110dfe003c0228029004e09742d2823b005616ec1df804701da435417d8051011e087c8678383027903b60238045004e003c014825d0b4a08ec01580110dfe03b40258391034e111a076c0290b760efc1c282fb00a2023c3a84011801e0114014802704ba169411d8031008e004484683b9039e03b414740db811e036a076c0290b7603b411e808f005d03b62ca896d18c9009e01485bb004e0dec097402786f600a419b8027061a08f4022804b008e00140a3839d0a06113c07680eb11f226646ac4147896e051c9c3809902bb0a7c51b8b191611056e2d781c082a70b64259414f829e010401c8e08829f1acc76f414b887e11040778530829300a46ce40a1a4da02840f3414796de07f45ba413996be2d6c34d8137963e2c6452040a7805630a4015864d014e0fca087c10f138104be053919e82334f1452440a7805600a4053810d8b76208a068c12d1d0d032628984d70a96446c9d887f1037a2c6c3bf924c814f00a412b86ff00520cdc01880a707de168c005802b241216ec13f812d2725029e37f8031105a00ac00285990dfe00a42ce8031045607e440d80a7070e071c002800b087200a419b82fb0bea01440968546814f00ac2fa802280a3274c4ca89d1139e01444e0402b805200c44328bfb005607e44bc402b8056223400580b0805700a48c680290062219419e8085014e00c401488650d8a2fec115822922ae077c2ce83a3270a03ec9a980b90056032420280fb23d20ffc00d85b90bc2043443f8501125503267168074814f021484980fb014e0344525865b006200a45fd821d10ca296c9c28a3d149a0bec18d850b01921e443ca877f0e8e0bc40de81870a2e2902068c031005221940688b28822f002c07440d18db60214018802910ca28e495c8b1b009e2c9c3778bfb045203442ce81171642098408c82fa822f00c4014886514722c6c0fa92b9022e19649c291fd18a90466018802910ca060c08bc4dd0d1e2c9208ac6f30dde2d0a087cb1b054e2c9a083c455096a042c3224103839e394a06bc029000300042584067846a48f419d400d801604b2000c0d71f0e019c7c284911d6a088c000891f01ae10340818f751d6a1b8c3d2875f0b2600346d1410384ae428c2bb400180023e2403380d71f0e10dc1fd8269003a012c09692ed271e230c08e40019d6a088c48f8eb510de3ad40338f8501ae3e1c0818f751b464d0c3d087ff05be3dac3cf88070c6e337c0838f8b0d2619549ee85e50cd619b42e185c10001041e085906b04d20012081c5030206012c0338439081210ac1fd92c70789040e75a8f8b0b1a10246d182d91ebe040c3ae82df1ed615dc083800d801a3c1a083c10b0096169412b82f303a21cdc41d91390469040e0338f851d6a035c2048da305b23d7c31b8f870f5a1f4c1fd8f7d00aa11dc25783bb1ea611cc1f38f0702161b3427284e70892324c00c82ef1f01019e08381031d6a019c7c48f8b0d26035c7c3849f1eea1b8c3cf880705be0b443c18f6b1ea6219c7984107820622b408680a50016041c0028085200e03ea083c0a5001607ba033c0d707f6019c2bb4103a5b6227a06bc1030902391475a80d7113e04b496d800b0149035e06b82df1ed64a2406fd2db0739035e2bb8f85080a3dd424b80d7020e037c11e8471049d041e2028f75092e035c2bf840501bd040e06b824f080a046206fcf7524fe3ad206bc407000608f408c40b5a2b6053c3cc40a58206001402592c7020600142028103003a0014025810f016a166495992a9025a2174944842b02da4bb441582cf25c6041c05e80a5022a066c9ae80df076a19dc12b80d6822b18148088201023a022436f8f90816b040c05a410f82060fec00241078c5a040e026826881ef04b4558800881df14bc353817481d350bc0968008816304b4a1785a7001101d603a8dbb016210247dc40b180ea36ec1fa83d10ea901d603680751ec601b415740759f8e36ec1fd8fbf00aa3b4c0198f63016203b420880750aba) (ReplayFast.packedGroup 6 0x16648db842b01160fec22a408b886a09fc932808a819716648db83df087210d4215801d04fe0a54065810b01cd041e96380e681ff112c6da40e781ce1014002815310e2012c0ec8599017202f41fd801d0856041c13f40e7800a043206cc0110105019e1e8806701c216348ed907300aa03fc0a683fb1d0103360968009019a079204fc6f7022a2d1203cc12b204a25fc271406f80f2019407380d9013e01ba073c0050bb5036604f8fda80f302040338065024a10d403c8fdb05be3bda03cc43500f2102406c408d899a2cf203cc4370852023403c86951fa9023634a8e0680f310dc046800104d21a1407380791de6272426d89d2824b1014040409f8d2e091a032c081013e049403280610321049609284051de6059c36688ae82cf0494202807505b23bca094c5a500b616f2092c4c9025a38b40d3934c813f019c04f808081ff0fec7f8409f813e101407f840902c503fe204825d013f101402584090002027c779859111624bac836817920620bb4705409f81ae000443883fb0812001c00e85bb009610142cb81290b664b6c23e809f01fe42b41e4888481ff08849088146813f00143fe9229205e1292033c081013e1024092857f01fe21c42cb8005047a08542d2873700ce0bcc42680ad076a0d0a092c09f0102059c202812508121bb2092c40501fe4aa4096938f09fe04920b3c081081215fa07fc0010812092a06ccdd30d2a371204fc0d901020004357824f0afe00140b380ff013d059e11e923d0e6d027e11e824f0afe387404f833a81b308f404080d90006000407fc24d05c635d206cc23d1c3a1024127857f21be027e1798efc813747a484886ce8103000401480811dbe095c16c8fb48103000401480311dbe05740409209051a0a440e781dd01b2026c04f8005025e257c07f82e31cf1027e76f80011f6a0b5c73c8011013e0b0c7d24081800200a42dd815d010209747da81670cde12da0b3c40b1fc9020600080290b7605748a88edf066e051c85f82e3010239e20aec085038504fe19b813c8207154c0818554805f0a14017409f82160f2c04f82d281f34b449c384b701f211940ae4125823a0d7c0258871027d044642d906d0089042626889a6819f133c26d8a0e819b048c90b40b3886e3fea057c579083a1b4a055c0e3030100f601e8e1a814b187c9684089848a005a028c4650001001625c80a5017202ac0028001001601440214005815600142158599014a4acc059843506be1dd4044932c815702e4052827f017200140c783fb0009007e1f6801e814b02e400286dd086a49944158439003a02ac05280bd080e0fe41ef80af040606b4344889902d6214435640af800a1b7405740ab8156001421a9265068502ae06b80b9000a00a420283fb0972261421a818f033a002c05540cb82d2192204cc09913a503060968125001102ae096844c81530d7405480b9015642b40028439086a002c09680b900160144716800b089a0302028c029025e4b4417d8337270e0144232814681830304097817a818300047248df506123e42055c01d0156080405490ad000a10e42cc843507be02cc41581ad036646dc0eb816701820ed40668295078e06749c940ab815242b405c8005086a02cc05580ce8153467c04bc0b9003a002c2fb85ef209e1bfc34e812d10b600c40748883011d01a620580bc807716ec0548365207100962da85af032e0d7408881090b7600a404b802500d2110444b803b0e024bcc0f9819b041a4b3201dc6ab088e00040278531123205c494e87cb00764e0c1e7936d043213642308a3e804b025c0cb835d0b7600a42da85af021210240cf823505e6032c7168024833f013c0cf8e2d217e1c042ad83410c66073450580dc833f119c0e94097832e044408485bb0052013c6c59175033e0fec2168437012e18e4a2c8e2c833f16ec00185bb0212013c0888d8b22ea16d42d7819706ba103419f83430e0640e4106829b07ed066e85f8701000607cc1a0820d18a210620cbc1110b7600a4027819711b60d4a0cbc3ff080a16d425c8197081604442dd804f003a111c22080cb09c614c448c84230842175424641978bea1aaa088d1bf0d6904262dd8343097248f207fc01523ed032e85f8342800b02e4002403b9ede00ec7b440b9817202140278007130a032c05c804f010a001c351869d0d7d032e05c8085009e001ca12889b017202140038575017309a406580bb01720e52065c269033604241c386eb032e021407f804f086610e48af91e9289a2f14065811104ea1a8442d410983360424446819b809e26140cd819f23420e420cfc19b090e013c0428595256626140ef856f01fe47a407d80bb01720e4c10283b712921b3a0cdc04f010a16540cd91e90acd066e027882b0631065e61f8268832300fc83041538966054c9ea414b85ba007e22a860f003e226a086c10d03d1007e22a801f031e00140a5410d85b204320a5c00b08aa00c422b81cf0d4e23f40eb914b03ba052c10d885a831f1664215845708aa073c3658031236e10d42ac8405001604b4067c44d0ae1007e00f8599019d007e00e8005109615ac41580ef003d061e77982df1fad060e0148f6482eb45a428e411982da04620b7c20f0785008602081a280270084009416d805619a20b2c6dd0491017e11e805e82c317ac0b24127824e3892098c60d045d))) (q (q (ReplayFast.packedGroup 6 0x16d42d78013209218543bb82a90c8604d430386330e0610840b0816d087a05dc08583aa804b016c202840b00ae13841ff808b0b6a16bc2dd8013004a41243bb82a90c0e18cc3818322804b032c0458235247a044a009c5bb002603b41a140138116182c40a8025006a51642da860b0076047404881c50ac6004c0ad403b804a16ec1918074806b00d41fd8429194100d62da85bb004a000c2dd812900ad0096045803a801f16d42d7803f0b760d0c3818025015a181c1549039284e23241d9923d067e10140308be7028a02dc8ba80350326003c04a406189c60d1c0cb403f804a0ffc2dd833f0eee138c2dd8343067e1c0c2da819f015a037415885bb06860134911403d8b7600fc1a1840b080a015c03c803d1192022201ec40500f216ec205805707fe16bc52184e10106018401e844680f316ec205840500ae16bc03c870120c241bc11b4079880a01e42dd840b00ae0ffc2d790610107101406d823880f316ec205840500ae16bc02380790d921b2c830823704724d4c04140798b76102c202805720de41848ba403f8b5e16ec20584050e0648f403c8057046a45d4030814120c200fc98d4079880a024c223809324ca0ffc00a8047119201e2049d2db0049022602385a50b7606640c680890466024c2e28082807b022435c40358882174c050816709ea0352010c035004200f2003c007035d026600380988027004c05740f9800e03e2055c0130155018e0038062803f001c00f4043800e010a060c0070181044e00381128297001c0a540a7800e029a0d2c007270d068e00384b6821f001c0874147800e051a09cc0070271056e009815a81c7004c07141a1800e0fca0cfc0130e45067600388da8337001c8174197800e0a2a0c8c0070dbd063e003847e8317001c0f84181800e19820bdc0070f9505e6003869a82ef001c16a4023800e008a0b8c00710a505b6009831e80bf001c02f416b800e09b2079c00701e505a600383cc82cf004c469415d8026229204ac0070129055e00388c482ab004c43c4153800e237a0a8c0070a09053e00391508277004c43641358026137a095c00718510496003942c822b001c5c94111800e2e2a05fc007017d042e003820a8213001c4d74101800e272207fc00713a903ee00389ce81eb001c4ca40e7800e2712070c00713a50366009858481af001c4df40cf800e271a066c00713ed031e0038a088177001c50040b9800e27aa052c00713e1021600389cc809f001c4e54049800e27ba015c0071421007600389f480270074003c013010a001c0098343010a08148f480491c461504015804f01374b440638651274901268cd919e8027029405d80850092081444693ab01f604ec103815d01360e6c364876700260e42052c1bf0093169c04280bb04ba169405c859701f6012409d91e91c4602941fd840500ea047426292110982197c04d81ff085a10dc4528489204a006a05cc0b9009e4b4405d823d005603344cc8ed50c3e1842066c02b009e00ca063cb5308be2dc205dc2690052044421340b181ee1c3c06640a584d20efc05d80b0812f106c4c5405f81ea033c084899e8083360c6e280971b8201040528dcb00be37240aa879f100e23046cf405f818e37140528dcb1abe035c3d2875f24f6372c6cf861f00bd035e04b8dc10d4a357a063c0971b8237140528dcb0862370c02082e3010e011c0d280c7101a367a063c497204a371a052c0051b5e025c6e081351b3d025e20482e305a2021c2458daa80cf38b4080404d809a16ec001802900161bec045824120de025c8ba404d80aa0594027801d0116013403383b30b76002c04583ef0df61a7c1fe8bad0a4605dc05284e3067e18cc2da83ff07ca0372052cbad01160fbc03383b30b761bec34f83fd0016148c0bb833f04c6000c2e6938a80cf0094827405580aa013c0058523086e14a41088d8b0b7616d4001806707fe029419f846a814b138c37d804f003a1ddc0a283a108ea167c2be895880cf002c2dd8003009e015429184371b161bec0b1833f0686022c91e90390266106202ac08b009e0074026c85720c900ce7dd80a51eb100ae0158085000e035a015c0d7047a0134019802b022a054414b80d7047a045405c8033010203841ff8fe713323b7402a8ee8809b00040158085005205b407d8e23040a4eac4a780930d92026c06c8970806702142028033009a35d470e80fb0872019c744404d80560b5c04284051de603ec21b81bb1c5900ce063804d01cd00ae7678591010a36dc767803301ae08f407081251e2641c4839900d00aa1d747de87a30b5a00ac07d82052112026c0ab83ff016900ae085800100560ffc1fd93d700ea03fc040412581ae08740ae4115810a035c00381151b6e04941e8810b009e000407d802b02da10141fd8dcf016a296c192806f086e484414e8b471212062a092c40507aa373a08ac081010a26646c3410b809e4b42016c08b017200b2083c23d1331039e000802901ce37942c983d1029e08f494940ff89b61b8a073c0e71bba0b8c6f240e79c120194703848b1bf60b246f240cb8b76035a04bd06110b5022e00286310bda013c00e815b0c5e14fc2dd8029008901de07f8db2805b022c36e8005080a0fec0c789fb005a01dc03a8333012e1ada045c3df086a10e404580cb24ca080c011810726921a24372838e8117) (ReplayFast.packedGroup 6 0x12600b8c09100a031a022c0470112000201ec023233d00de1a18323005200d6013805c803b00740248035159e00dc5a280f10ca202e201bc03500fe00745328a6d01ea21cc0c488771482153c3f987df101e17f42ff86470c96193c82d8626806b00f40228acf00c200d401b407f802e01fc23280e680ff0074024c049159e198c534803580e600d200ec017003a02e45de8a41159e01cc19a80358686006a00ec01d0c962d1200ecacf00462f540118a6f00fe05fc01a801d0d7a2ed203fca6f003a33045e44015802a00a4017c02710b50056011840b099201fc12e85b9002e004400a802f000214b4232811480ff067400b802307fe1c2402d9229104e216a020c5230046004490181c8805b0a7c30188168037006c016403387c21582011c529004645cc043401b8082102c00d806d00661abc06f401b9d5a0104205801f1daa022c00d4041800601b40198041047a49fc767806d006602342c5804107a61e7c403879b0f4e01fc20580751d5a187c3fb90571d9a3a8c051840304b204ec194408d8082102c0368033003e3b54001823d24fd022e30f8016808301b42058041006601d4247928b1da201b401981070005022600b810108c62d22043c6fd02e9006600b80d708ca2c42007c00f0031020e00780f88103003c4784043801e010a03ec00f023101ee007813880f3003c0d0402f801e00ba03bc00f031d01ae007817880d3003c0794063801e05a2030c00f0f55016e007809a809b003c0954047801e0492022c00f014900f60078bd0806f003c5354035801e2f4a012c00f00524b440978043034a0cdc04c8465028d005e00792d0802b003c10e815302324b44095807b044e20d40874013804e3ae41718e4c801f00dc2dd8029002e032c009801501160134264800f080a111c2818025008a02c2012c08b002a01342028447007a003c01a80370b7616d40098701004a147c270895f00b6011c5e281730905011e00b85bb0646011c3ed807c80b7009400b8037072501362dd80030b7600dc16640178b76005c06985bb068600de026919e802f469404580150196004c2dd8441088e149400b800f00d6103402d820100f200dc19f81330c4a15cc954912302f5016e35a801780b6002c00b404ba44a0892023cfa9002a022c30d8f391bfa0f5c7d84041819200ca00ac0150082011c00980cb0116003c856817b0116010400785bb005204b438340478d6a0102022c16b0cc6118404b40418082012c02392c70089012e42d80418b7600a201bc09d00c500ce01b802d01023d6401485bb00d200ca01cc2e3001100de204802d9b6e00e4020806106aa435c0258d5d010636c4016803709e236fc2c480771b69012e01c8041033608fa01cc0371b7a020c6d8802d1b7e36646c0858d007235740258009085a36d443884f1082e36e2025c11b047d00e60418db1005a36fc6c08d99006e36f401c800902fa13c417040399b0200e40418db1005a36fc2c68d990b8e01041b780371b7a101403a854509e2127c4198ab30da2200c40580eb05a21edc3f4887107f60994a338db91b6641f431b816f04a61e22020c04105be360201bc037010636c402592c700c101de3b683fb00ed00de0438009010636c40168dbf0b12357401b84291b6a36743a8861f0699021e04184371b61020e1e88d810292041c6d8407b8c36027a01ec08b0079015e2b4805680d301a40084079811648f2038c24301c90186188807a80af15e40714055811a4cfa01fc1150181008e8b9812d002245c40e780050d76022c08684a10046064442d40238d4e0d5437086dd0021007e05e8011803e0004008802301160ffc0a581708047022c00f8005007e00b40bc80ef004500fe00f80008047002c5c4401f8116001401492d1003e008c153829f233e002c17d803f08ca144c02b8119285e015202bc08b25a2002c17d851308ca0a9c0908055000a169c07b40558016001418a80d0807f002c5a08b11148e1ef4592831301d1008e07d80f503ee022c96886f5003e00c400884c90b2a008c17d81210a2644343f79099007e015c1b78055262e021202bc08b000a413c053808701ce0e9c00440558cfa16541b786a30d4e06141fe815f02ba13f42e7856301b100fe00f803b81fe192c0704023811600142ef800b0bf24b8c07f9237010a141c1b790d5014e06ac0c8401f81164b44014812502f204045ad829f16be2c3c3de81368023022c00f801101520492008c01f000a00fc011801107a200b421c8065016a38b481880f48047022c0114011807e007c7168055007600440824055800a01d421d90310152045201fc01f0116008c05482b5029d00ee0388104803f0004045809b01160004016801f108605e200fc03b01520004016808b000a03bc217882b08b2007c01f90e7270500ee0548001005a001401d80ef085e116401f93830116008c0d38392807f022c2ef92d1161e00fc30180230316175a01dc001005a022c01d403f817211945dc403b818605e200bc017148500d6205822c804b01540b2401b923e1c2200cc4c9029e068c96890ad034a13749ed80f4802f016c202840b00ae16ec2d78025006a08e400c808b046a48f4496803d0036005c27083ff0b6a004c4648131098e00ec0b687c1087a1a04427403b821608cc0ac8531032a060a01ac4050816015c27083ff0116)) (q (ReplayFast.packedGroup 5 0x6e328807a8033005c008802500a21cca008c001002e0064020801108ca023c01d4011802e00445238b25062600d401c861f0075006600b829f005d00560008b7116e6006466782fa800b00fc019804e800300dc0008005002a000403e85a7009a006c03a4015800200140008015009a193403c401b89b6011a002c03d0085000611e80210002095c12d90a1000a009c01140058002001401383ff003500862d38034802b002c00a401b8042194c018801b005603f425583d90b361e6c3b0833d05ca012a011c021006200b4011802b27da1e94029814d2575007613a801c80273e6400940418f7a004a01fd2290025006e00d8eb08077006c767403980363b52018c01b1c2500b600d8d7c80573a4c00dc027000200ac00d802d15fa224c6b6402d8fb200ae0008027003600ac016871904ce0b8c4cc8127047a11c2016c03d004900ae16c80388037247c03682d90035008e02c871927060f6200ec0130c0600a4007802308ca00b42a18011003a0fbc088401d88ca03d426e938b066a004c3018029001e0074137930f17fe1a4c01d8031005500ee0058343007d00c62818543007601a2016c02d0c9a00c201dc14302a100c623280f509ba117c32880130a8601dc02480cd001601040319321017500b6014800f0026180c011cf4909ba135c520401f88ca153c3fa802c8027004c58a4019823e0cb400440138ca22c3a007c1fb03ee03d2004c0270011000620283fb0b2e000400983df00b6015c9ac81552452006414380170046007c2048081023a031430f8da51efe3adc784858900e10006011801300620004097800e80630f442028ef3030e0b8c0328e848047008c202840902c6004c1fd85970062016c9ac80ab07be02fc13d8e2d00b900c601184050812004c17d8027016a03d45238a411c5a144c059933e8047101420483d10016008c00084ed016a01bc03290d500f1008e00b800b080a10240b1801307f6165c02d922907be4d64055801900d638b413d8603007601d404187df04a9004e20290ad0046007c1fd80310026011407f80e7271e040417d8055010a147c445805f116d01568d687950f1a1d1c1c085170ce632cc24d8424808b10149c780550062000400b8463080a0fec022806116a5011617d801708c642b4011806116aa01148fc8a3e80c3040c214845708aa073c93940558062000400b8463080a42b41fd84091672040c0bf8b45167610dc02a403180c210148568029009a0fec00b88272452008c03c807d0062007c20483d101ce2ce4231806f016a095c4b1815711fe073c81686c9098a2cf426a8437267d018600b8023054e060202ed33f000d) (q (ReplayFast.packedGroup 2 0x2c0148003271600340398051148d0036014802c8017005c000801b08ca005400c8011004a04fc005800d00cd006e716801a802b13b400b80010992005400c801b08ca04fc00582fb004a009c08f80308037000400a833700362dc200ac0170002006400a86f508ca007c020813d011e045a00ac015148d) (ReplayFast.packedGroup 1 0x1e8017000603ec37a80f5001e038426e80010052042400e8357066a033c00980048003000400180f501c2001c19b832d0012048c0804003802e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29611 : (runProg 6 (evenMask 217) (s29611,get4 s29611 0) p29611).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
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
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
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
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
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
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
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
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  intro h22 h26 h58 h76 h82 h86 h88 h90 h100 h102 h104 h106 h116 h124
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u122 := (R u58 Z2965 58)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29611 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3791,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z787 79),(R Z4884 u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u100 Z1853 100),(R Z5843 u106 106),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u63 Z2814 63),Z6973,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u100 Z180 100),(R Z4100 u76 76),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1154,(R (R Z5039 u76 76) u106 106),Z1154,Z1154⟩,⟨Z2128,Z6152,Z2128,Z2128⟩,⟨(R u127 Z3162 127),(R Z7138 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4440,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1387,Z5307,Z1387,Z1387⟩,⟨Z2347,Z6495,Z2347,Z2347⟩,⟨(R u127 Z3298 127),(R Z7307 u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z691,(R Z4714 u124 124),Z691,Z691⟩,⟨Z1516,Z5458,Z1516,Z1516⟩,⟨(R u113 Z2538 113),(R Z6752 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3578,(R (R Z7539 u88 88) u104 104),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3860,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z934,(R Z4903 u124 124),Z934,Z934⟩,⟨(R u102 Z1905 102),(R Z5869 u124 124),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2879,(R Z7051 u82 82),Z2879,Z2879⟩⟩,⟨⟨(R u65 Z238 65),(R Z4162 u106 106),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1199,(R (R (R Z5081 u22 22) u86 86) u106 106),Z1199,Z1199⟩,⟨(R u58 Z2150 58),(R Z6195 u82 82),(R u58 Z2150 58),(R u58 Z2150 58)⟩,⟨Z3217,(R Z7189 u82 82),Z3217,Z3217⟩⟩,⟨⟨Z472,Z4498,Z472,Z472⟩,⟨Z1404,(R (R Z5346 u22 22) u86 86),Z1404,Z1404⟩,⟨Z2377,Z6579,Z2377,Z2377⟩,⟨Z3365,(R Z7379 u104 104),Z3365,Z3365⟩⟩,⟨⟨Z712,(R Z4745 u76 76),Z712,Z712⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5636 u106 106) u124 124),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u116 (R u113 Z2622 113) 116),(R Z6797 u88 88),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3637,Z7583,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3982,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z972,(R (R (R (R Z4945 u22 22) u76 76) u86 86) u106 106),Z972,Z972⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z6035 u82 82),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u113 Z2956 113),(R Z7085 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z300,Z4250,Z300,Z300⟩,⟨(R u26 Z1289 26),Z5178,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2237,(R Z6220 u82 82),Z2237,Z2237⟩,⟨(R u63 Z3244 63),(R (R Z7220 u82 82) u104 104),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4628,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1445 u76 76) u124 124),(R (R Z5369 u22 22) u86 86),(R (R Z1445 u76 76) u124 124),(R (R Z1445 u76 76) u124 124)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6635 u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3451,(R Z7446 u104 104),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4786 u22 22) u86 86),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5738,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2701 49),Z6829,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3686,Z7658,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4042 u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1045 u22 22),(R (R Z4989 u76 76) u124 124),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2039,(R Z6115 u88 88),Z2039,Z2039⟩,⟨(R u127 Z3057 127),(R Z7111 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z353,(R (R Z4302 u22 22) u86 86),Z353,Z353⟩,⟨(R u58 (R u26 Z1307 26) 58),(R Z5215 u106 106),(R u58 (R u26 Z1307 26) 58),(R u58 (R u26 Z1307 26) 58)⟩,⟨(R u100 Z2273 100),(R Z6387 u88 88),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u127 Z3261 127),(R Z7251 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4666 u106 106) u124 124),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1491,(R (R (R Z5402 u22 22) u86 86) u106 106),Z1491,Z1491⟩,⟨(R u49 Z2514 49),Z6721,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3498,(R Z7506 u88 88),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z753 79),(R Z4811 u124 124),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1765,(R Z5822 u106 106),Z1765,Z1765⟩,⟨Z2755,(R (R Z6903 u82 82) u88 88),Z2755,Z2755⟩,⟨Z3739,Z7736,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3814,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z794 79),(R Z4888 u106 106),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u116 (R u100 Z1860 100) 116),(R Z5849 u106 106),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u127 Z2837 127),(R Z6994 u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z194,(R Z4112 u76 76),Z194,Z194⟩,⟨Z1174,(R Z5043 u76 76),Z1174,Z1174⟩,⟨(R Z2134 u106 106),Z6164,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3166 127),(R Z7156 u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4456,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1392,(R (R Z5314 u22 22) u86 86),Z1392,Z1392⟩,⟨Z2352,Z6539,Z2352,Z2352⟩,⟨Z3317,(R Z7315 u88 88),Z3317,Z3317⟩⟩,⟨⟨Z696,(R Z4722 u124 124),Z696,Z696⟩,⟨Z1536,Z5496,Z1536,Z1536⟩,⟨(R u58 (R u49 Z2546 49) 58),(R Z6759 u82 82),(R u58 (R u49 Z2546 49) 58),(R u58 (R u49 Z2546 49) 58)⟩,⟨Z3593,(R (R Z7548 u88 88) u104 104),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3866,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z949,(R Z4918 u76 76),Z949,Z949⟩,⟨(R u102 Z1955 102),(R Z5963 u82 82),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2883,Z7057,Z2883,Z2883⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4172,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1203 u22 22),(R (R Z5085 u22 22) u86 86),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R u58 Z2155 58),(R Z6202 u82 82),(R u58 Z2155 58),(R u58 Z2155 58)⟩,⟨(R Z3224 u122 122),(R Z7200 u82 82),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4510,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u26 Z1408 26),(R (R (R Z5350 u22 22) u86 86) u124 124),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u102 Z2388 102),Z6588,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3378,(R Z7398 u88 88),Z3378,Z3378⟩⟩,⟨⟨Z717,(R (R Z4752 u22 22) u86 86),Z717,Z717⟩,⟨Z1627,(R Z5690 u106 106),Z1627,Z1627⟩,⟨(R u113 Z2634 113),Z6806,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3644,Z7633,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3998,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z978,(R (R (R Z4949 u22 22) u76 76) u86 86),Z978,Z978⟩,⟨Z1977,Z6067,Z1977,Z1977⟩,⟨(R u58 (R u26 Z2972 26) 58),(R Z7090 u88 88),(R u58 (R u26 Z2972 26) 58),(R u58 (R u26 Z2972 26) 58)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4266 u22 22) u86 86),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u26 Z1293 26),(R (R Z5193 u22 22) u86 86),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2242,Z6276,Z2242,Z2242⟩,⟨(R u127 Z3249 127),(R Z7228 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z569,Z4638,Z569,Z569⟩,⟨Z1464,(R (R (R Z5390 u22 22) u86 86) u106 106),Z1464,Z1464⟩,⟨Z2476,Z6655,Z2476,Z2476⟩,⟨Z3458,Z7481,Z3458,Z3458⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R Z4792 u22 22) u86 86) u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5742,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2719 49),Z6835,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3691,(R Z7671 u104 104),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4058 u22 22) u76 76) u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1064,(R Z5008 u76 76),Z1064,Z1064⟩,⟨(R (R Z2052 u36 36) u38 38),Z6124,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R Z3068 u124 124),Z7116,(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨Z366,(R (R Z4310 u22 22) u86 86),Z366,Z366⟩,⟨Z1356,(R Z5261 u106 106),Z1356,Z1356⟩,⟨Z2301,Z6404,Z2301,Z2301⟩,⟨(R u63 Z3266 63),(R (R Z7258 u82 82) u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4682,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1496,(R (R Z5408 u22 22) u86 86),Z1496,Z1496⟩,⟨(R u113 Z2526 113),Z6732,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3510,(R Z7512 u88 88),Z3510,Z3510⟩⟩,⟨⟨Z758,Z4851,Z758,Z758⟩,⟨(R Z1788 u36 36),Z5828,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6932 u88 88),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3747,Z7754,Z3747,Z3747⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3826,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4893,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1892 u38 38),(R Z5855 u124 124),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z2847 127),(R Z7038 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z218,Z4132,Z218,Z218⟩,⟨(R Z1180 u88 88),(R (R Z5052 u76 76) u124 124),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u58 Z2139 58),(R (R Z6179 u82 82) u88 88),(R u58 Z2139 58),(R u58 Z2139 58)⟩,⟨(R u58 Z3190 58),Z7165,(R u58 Z3190 58),(R u58 Z3190 58)⟩⟩,⟨⟨(R u65 Z447 65),Z4470,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u26 Z1396 26),(R (R Z5323 u22 22) u86 86),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2360,Z6548,Z2360,Z2360⟩,⟨Z3324,Z7332,Z3324,Z3324⟩⟩,⟨⟨Z704,(R Z4733 u76 76),Z704,Z704⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z5504 u124 124),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u58 (R u49 Z2550 49) 58),Z6767,(R u58 (R u49 Z2550 49) 58),(R u58 (R u49 Z2550 49) 58)⟩,⟨Z3616,(R Z7557 u88 88),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3880,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z961,(R (R Z4930 u76 76) u106 106),Z961,Z961⟩,⟨(R u102 Z1959 102),(R Z6003 u104 104),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u116 Z2896 116),Z7063,(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨Z275,Z4186,Z275,Z275⟩,⟨Z1274,(R Z5141 u106 106),Z1274,Z1274⟩,⟨Z2212,(R Z6210 u82 82),Z2212,Z2212⟩,⟨(R Z3228 u122 122),(R (R Z7205 u82 82) u88 88),(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4534,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1412,(R (R Z5359 u22 22) u86 86),Z1412,Z1412⟩,⟨(R Z2397 u106 106),Z6608,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3397,(R (R Z7404 u88 88) u104 104),Z3397,Z3397⟩⟩,⟨⟨Z721,Z4771,Z721,Z721⟩,⟨Z1631,Z5729,Z1631,Z1631⟩,⟨(R u116 Z2680 116),Z6819,(R u116 Z2680 116),(R u116 Z2680 116)⟩,⟨Z3663,Z7641,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4018,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z987,(R Z4955 u76 76),Z987,Z987⟩,⟨Z2015,Z6088,Z2015,Z2015⟩,⟨(R u58 (R u26 Z2981 26) 58),Z7096,(R u58 (R u26 Z2981 26) 58),(R u58 (R u26 Z2981 26) 58)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4284 u22 22) u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u58 (R u26 Z1297 26) 58),(R (R Z5200 u22 22) u86 86),(R u58 (R u26 Z1297 26) 58),(R u58 (R u26 Z1297 26) 58)⟩,⟨Z2248,(R Z6323 u104 104),Z2248,Z2248⟩,⟨(R u127 Z3253 127),(R Z7232 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z585,Z4646,Z585,Z585⟩,⟨Z1469,(R (R Z5394 u22 22) u86 86),Z1469,Z1469⟩,⟨Z2492,Z6667,Z2492,Z2492⟩,⟨Z3464,(R Z7492 u88 88),Z3464,Z3464⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4796 u22 22) u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1712,(R Z5750 u124 124),Z1712,Z1712⟩,⟨(R u113 Z2733 113),(R Z6865 u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3703,(R Z7690 u104 104),Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z152,(R Z4074 u76 76),Z152,Z152⟩,⟨(R Z1074 u86 86),(R (R Z5029 u76 76) u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2084,Z6135,Z2084,Z2084⟩,⟨(R Z3096 u52 52),(R Z7121 u104 104),(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨Z378,(R Z4344 u106 106),Z378,Z378⟩,⟨Z1366,Z5288,Z1366,Z1366⟩,⟨Z2326,Z6430,Z2326,Z2326⟩,⟨(R u63 Z3270 63),(R (R Z7272 u82 82) u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4692,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u26 Z1501 26),(R (R (R Z5413 u22 22) u86 86) u124 124),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u113 Z2530 113),Z6737,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3536,(R Z7518 u88 88),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z762 15),Z4856,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u100 Z1799 100),(R Z5833 u124 124),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2790,(R Z6949 u88 88),Z2790,Z2790⟩,⟨Z3760,(R Z7777 u104 104),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3832,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4899 u124 124),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1897,Z5859,Z1897,Z1897⟩,⟨Z2855,(R Z7042 u82 82),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z227 65),Z4144,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1189,(R (R Z5075 u22 22) u86 86),Z1189,Z1189⟩,⟨Z2145,(R Z6188 u82 82),Z2145,Z2145⟩,⟨Z3201,(R (R Z7181 u82 82) u104 104),Z3201,Z3201⟩⟩,⟨⟨Z455,Z4490,Z455,Z455⟩,⟨Z1400,(R (R Z5340 u22 22) u86 86),Z1400,Z1400⟩,⟨(R Z2369 u38 38),Z6556,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3352,Z7348,Z3352,Z3352⟩⟩,⟨⟨Z708,(R Z4738 u76 76),Z708,Z708⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5604,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2573 113),Z6781,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3620,Z7573,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3885,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z967,(R (R (R Z4939 u22 22) u76 76) u86 86),Z967,Z967⟩,⟨(R u102 Z1969 102),Z6015,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u49 Z2932 49),Z7071,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u102 Z286 102),(R (R Z4192 u22 22) u86 86),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R Z1283 u90 90),(R Z5173 u106 106),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2219,(R Z6215 u82 82),Z2219,Z2219⟩,⟨(R u63 Z3235 63),(R (R Z7213 u82 82) u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4550,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R Z1441 u76 76) u90 90),(R (R Z5365 u22 22) u86 86),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6616,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3432,Z7423,Z3432,Z3432⟩⟩,⟨⟨(R u15 Z727 15),Z4780,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1654 u88 88),(R Z5734 u106 106),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u116 (R u100 Z2689 100) 116),Z6823,(R u116 (R u100 Z2689 100) 116),(R u116 (R u100 Z2689 100) 116)⟩,⟨Z3670,Z7647,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4026,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u116 Z1006 116),(R (R Z4964 u76 76) u124 124),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨(R Z2027 u104 104),(R Z6104 u82 82),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z3024 63),Z7107,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4294 u22 22) u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u58 (R u26 Z1303 26) 58),(R (R Z5204 u22 22) u86 86),(R u58 (R u26 Z1303 26) 58),(R u58 (R u26 Z1303 26) 58)⟩,⟨Z2255,(R Z6354 u88 88),Z2255,Z2255⟩,⟨(R u127 Z3257 127),(R (R Z7241 u82 82) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z589,(R Z4656 u106 106),Z589,Z589⟩,⟨Z1480,(R (R (R Z5398 u22 22) u86 86) u106 106),Z1480,Z1480⟩,⟨(R Z2504 u104 104),(R Z6714 u82 82),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3489,(R Z7502 u88 88),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z749 79),Z4805,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1736 u36 36),(R Z5818 u106 106),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2744 113),Z6889,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3719,(R Z7714 u104 104),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z4090 u76 76),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1132,(R Z5033 u76 76),Z1132,Z1132⟩,⟨Z2108,(R Z6144 u104 104),Z2108,Z2108⟩,⟨(R u127 Z3151 127),(R Z7130 u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z401 u104 104),Z4422,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1375,(R Z5295 u106 106),Z1375,Z1375⟩,⟨Z2342,Z6456,Z2342,Z2342⟩,⟨(R u63 Z3274 63),(R Z7279 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z671,(R Z4704 u124 124),Z671,Z671⟩,⟨(R u26 Z1507 26),(R (R (R Z5417 u22 22) u86 86) u124 124),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2534 113),Z6743,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3550,(R Z7526 u88 88),Z3550,Z3550⟩⟩,⟨⟨(R u15 Z766 15),Z4879,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u100 Z1846 100),(R Z5837 u124 124),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R Z2801 u86 86),Z6959,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3764,(R Z7819 u104 104),Z3764,Z3764⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3810,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z788 79),(R Z4885 u106 106),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u116 (R u100 Z1854 100) 116),(R Z5844 u106 106),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u63 Z2815 63),(R Z6975 u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u100 Z183 100),(R Z4106 u76 76),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1167,(R (R (R Z5040 u76 76) u106 106) u124 124),Z1167,Z1167⟩,⟨(R Z2130 u106 106),Z6155,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3163 127),(R Z7152 u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4444 u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1388,(R Z5308 u124 124),Z1388,Z1388⟩,⟨Z2348,(R Z6507 u104 104),Z2348,Z2348⟩,⟨(R u127 Z3299 127),(R Z7308 u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z692,(R Z4716 u124 124),Z692,Z692⟩,⟨(R u26 Z1519 26),(R Z5462 u124 124),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2539 113),(R Z6753 u82 82),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3579,(R Z7541 u88 88),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3861,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z940,(R (R (R Z4905 u22 22) u76 76) u86 86),Z940,Z940⟩,⟨(R u102 Z1906 102),Z5870,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z2880 u52 52),Z7053,(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4164 u106 106),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1200,(R (R Z5082 u22 22) u86 86),Z1200,Z1200⟩,⟨Z2151,(R Z6196 u82 82),Z2151,Z2151⟩,⟨Z3218,(R Z7190 u82 82),Z3218,Z3218⟩⟩,⟨⟨(R u26 Z475 26),Z4500,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u26 Z1405 26),(R (R Z5347 u22 22) u86 86),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R u102 Z2382 102),Z6580,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3372,Z7388,Z3372,Z3372⟩⟩,⟨⟨Z714,(R Z4747 u76 76),Z714,Z714⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5643,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u116 (R u113 Z2623 113) 116),(R (R Z6799 u88 88) u104 104),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3639,Z7584,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z3986 u22 22) u86 86),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z973,(R (R (R Z4946 u22 22) u76 76) u86 86),Z973,Z973⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z6036 u82 82),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u113 Z2958 113),(R Z7086 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4254 u22 22) u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u26 Z1290 26),Z5183,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2238,(R Z6227 u82 82),Z2238,Z2238⟩,⟨(R u63 Z3245 63),(R Z7222 u82 82),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4630,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R Z5370 u22 22) u86 86),(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124)⟩,⟨Z2454,(R Z6639 u104 104),Z2454,Z2454⟩,⟨Z3452,Z7448,Z3452,Z3452⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4787 u22 22) u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5739,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2705 49),Z6831,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3688,Z7662,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4046,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1046 u22 22),(R Z5004 u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2040,Z6118,Z2040,Z2040⟩,⟨(R u127 Z3061 127),Z7112,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z356,(R (R Z4304 u22 22) u86 86),Z356,Z356⟩,⟨(R u58 (R u26 Z1308 26) 58),Z5236,(R u58 (R u26 Z1308 26) 58),(R u58 (R u26 Z1308 26) 58)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),(R Z6388 u88 88),(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨(R u127 Z3262 127),(R Z7252 u82 82),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4668 u106 106) u124 124),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1492,(R (R Z5404 u22 22) u86 86),Z1492,Z1492⟩,⟨(R u49 Z2518 49),Z6726,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3500,(R Z7507 u88 88),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z754 79),Z4827,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1782,Z5824,Z1782,Z1782⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6905 u82 82),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3742,Z7743,Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3816,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z810 u76 76),Z4890,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u116 (R u100 Z1864 100) 116),(R (R Z5850 u106 106) u124 124),(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R u127 Z2840 127),(R Z7017 u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4114 u76 76) u124 124),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1176 u88 88),(R Z5044 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2135,(R Z6170 u82 82),Z2135,Z2135⟩,⟨Z3175,Z7158,Z3175,Z3175⟩⟩,⟨⟨(R u65 Z440 65),Z4458,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1393,(R (R Z5316 u22 22) u86 86),Z1393,Z1393⟩,⟨Z2354,(R Z6543 u104 104),Z2354,Z2354⟩,⟨Z3318,Z7321,Z3318,Z3318⟩⟩,⟨⟨Z697,(R Z4724 u124 124),Z697,Z697⟩,⟨Z1542,(R Z5497 u124 124),Z1542,Z1542⟩,⟨(R u49 Z2547 49),(R Z6762 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3596,(R (R Z7550 u88 88) u104 104),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3868,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z950,(R (R (R Z4921 u22 22) u76 76) u86 86),Z950,Z950⟩,⟨(R u102 Z1956 102),(R Z5964 u82 82),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R Z2884 u52 52),Z7058,(R Z2884 u52 52),(R Z2884 u52 52)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4174,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1235,(R (R (R Z5086 u22 22) u86 86) u124 124),Z1235,Z1235⟩,⟨(R u58 Z2156 58),(R Z6203 u82 82),(R u58 Z2156 58),(R u58 Z2156 58)⟩,⟨(R Z3225 u122 122),(R (R Z7202 u82 82) u88 88),(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4522,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u26 Z1409 26),(R (R Z5351 u22 22) u86 86),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u102 Z2389 102),Z6595,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3380,(R Z7399 u88 88),Z3380,Z3380⟩⟩,⟨⟨Z718,Z4757,Z718,Z718⟩,⟨Z1628,Z5726,Z1628,Z1628⟩,⟨(R u113 Z2635 113),Z6807,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3645,Z7635,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4000,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z981,(R (R (R (R Z4950 u22 22) u76 76) u86 86) u124 124),Z981,Z981⟩,⟨Z1978,(R Z6075 u104 104),Z1978,Z1978⟩,⟨(R u58 Z2977 58),(R Z7091 u88 88),(R u58 Z2977 58),(R u58 Z2977 58)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4270 u22 22) u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u26 Z1294 26),(R (R Z5195 u22 22) u86 86),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2243,Z6280,Z2243,Z2243⟩,⟨(R u127 Z3250 127),(R Z7229 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z579,Z4640,Z579,Z579⟩,⟨Z1465,(R (R Z5391 u22 22) u86 86),Z1465,Z1465⟩,⟨Z2477,Z6656,Z2477,Z2477⟩,⟨Z3460,(R Z7489 u88 88),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4793 u22 22) u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5747,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2727 113),Z6837,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3696,Z7673,Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z139,(R (R (R Z4060 u22 22) u76 76) u86 86),Z139,Z139⟩,⟨(R Z1070 u86 86),(R Z5009 u76 76),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R (R Z2053 u36 36) u38 38),Z6130,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u58 Z3074 58),Z7118,(R u58 Z3074 58),(R u58 Z3074 58)⟩⟩,⟨⟨Z369,(R (R Z4312 u22 22) u86 86),Z369,Z369⟩,⟨Z1361,Z5264,Z1361,Z1361⟩,⟨Z2313,Z6410,Z2313,Z2313⟩,⟨(R u63 Z3267 63),(R Z7260 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4686 u124 124),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1497,(R (R (R Z5410 u22 22) u86 86) u124 124),Z1497,Z1497⟩,⟨(R u113 Z2527 113),(R Z6734 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3517,(R (R Z7515 u88 88) u104 104),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z759 15),(R Z4852 u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1789 u36 36),(R Z5830 u124 124),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2781,(R Z6946 u88 88),Z2781,Z2781⟩,⟨Z3756,Z7755,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3829,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4894,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1893 u38 38),Z5856,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2849 127),(R (R Z7039 u82 82) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z221 65),Z4138,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1181,(R (R Z5054 u76 76) u124 124),Z1181,Z1181⟩,⟨Z2141,(R Z6182 u82 82),Z2141,Z2141⟩,⟨(R u58 Z3194 58),(R (R Z7174 u82 82) u88 88),(R u58 Z3194 58),(R u58 Z3194 58)⟩⟩,⟨⟨(R u65 Z449 65),Z4482,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1397 26),(R (R Z5324 u22 22) u86 86),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2361,Z6551,Z2361,Z2361⟩,⟨Z3326,(R Z7336 u104 104),Z3326,Z3326⟩⟩,⟨⟨Z705,(R Z4734 u76 76),Z705,Z705⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z5506 u124 124),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u49 Z2551 49),Z6768,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3617,(R Z7559 u88 88),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3881,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z964,(R Z4933 u76 76),Z964,Z964⟩,⟨(R u102 Z1960 102),Z6007,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R (R Z2909 u88 88) u104 104),Z7064,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u102 Z277 102),Z4188,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1277,Z5144,Z1277,Z1277⟩,⟨Z2214,(R Z6211 u82 82),Z2214,Z2214⟩,⟨(R Z3229 u122 122),(R (R Z7206 u82 82) u88 88),(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),Z4538,(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨Z1413,(R (R Z5360 u22 22) u86 86),Z1413,Z1413⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6611,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3399,(R Z7406 u88 88),Z3399,Z3399⟩⟩,⟨⟨Z722,Z4773,Z722,Z722⟩,⟨Z1644,(R Z5730 u124 124),Z1644,Z1644⟩,⟨(R u116 (R u100 Z2683 100) 116),Z6820,(R u116 (R u100 Z2683 100) 116),(R u116 (R u100 Z2683 100) 116)⟩,⟨Z3665,Z7643,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4020,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z995 u52 52),(R Z4960 u76 76),(R Z995 u52 52),(R Z995 u52 52)⟩,⟨Z2019,Z6095,Z2019,Z2019⟩,⟨(R u58 (R u26 Z2984 26) 58),Z7097,(R u58 (R u26 Z2984 26) 58),(R u58 (R u26 Z2984 26) 58)⟩⟩,⟨⟨(R u79 Z335 79),(R (R (R Z4286 u22 22) u86 86) u106 106),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u58 (R u26 Z1298 26) 58),(R (R (R Z5201 u22 22) u86 86) u106 106),(R u58 (R u26 Z1298 26) 58),(R u58 (R u26 Z1298 26) 58)⟩,⟨Z2249,Z6336,Z2249,Z2249⟩,⟨(R u127 Z3254 127),(R Z7233 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z586,(R Z4650 u106 106),Z586,Z586⟩,⟨Z1470,(R (R (R Z5395 u22 22) u86 86) u124 124),Z1470,Z1470⟩,⟨(R Z2501 u104 104),Z6675,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3465,(R (R Z7494 u88 88) u104 104),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z746 79),(R (R (R Z4797 u22 22) u86 86) u124 124),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5751,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2738 113),(R Z6867 u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3704,Z7692,Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z158,(R Z4077 u76 76),Z158,Z158⟩,⟨Z1075,(R Z5030 u76 76),Z1075,Z1075⟩,⟨Z2104,Z6136,Z2104,Z2104⟩,⟨(R u63 Z3127 63),Z7123,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z380,Z4348,Z380,Z380⟩,⟨Z1369,Z5289,Z1369,Z1369⟩,⟨Z2328,Z6432,Z2328,Z2328⟩,⟨(R u63 Z3271 63),(R (R Z7273 u82 82) u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4694,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1503,(R (R Z5414 u22 22) u86 86),Z1503,Z1503⟩,⟨(R u113 Z2531 113),Z6738,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3539,(R Z7520 u88 88),Z3539,Z3539⟩⟩,⟨⟨(R u15 Z763 15),(R Z4857 u124 124),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u100 Z1800 100),Z5834,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u102 Z2791 102),(R (R Z6952 u88 88) u104 104),(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3761,Z7787,Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3847,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z887 u22 22),Z4900,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u102 Z1899 102),(R Z5860 u124 124),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2859,(R Z7043 u82 82),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z232 65),Z4146,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1190,(R (R Z5076 u22 22) u86 86),Z1190,Z1190⟩,⟨(R u58 Z2146 58),(R Z6190 u82 82),(R u58 Z2146 58),(R u58 Z2146 58)⟩,⟨Z3211,(R Z7183 u82 82),Z3211,Z3211⟩⟩,⟨⟨Z459,Z4492,Z459,Z459⟩,⟨Z1401,(R (R Z5341 u22 22) u86 86),Z1401,Z1401⟩,⟨(R Z2370 u38 38),Z6563,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3353,(R Z7355 u104 104),Z3353,Z3353⟩⟩,⟨⟨Z709,(R Z4740 u76 76),Z709,Z709⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5606 u124 124),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2610 49),(R Z6793 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3632,Z7578,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3886,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z969,(R (R (R Z4940 u22 22) u76 76) u86 86),Z969,Z969⟩,⟨(R u102 Z1970 102),Z6016,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u113 Z2952 113),(R Z7082 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u102 Z288 102),Z4202,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R Z1285 u90 90),(R Z5174 u106 106),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2223,(R Z6216 u82 82),Z2223,Z2223⟩,⟨(R u63 Z3239 63),(R Z7215 u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4622 u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1442 u90 90) u124 124),(R (R (R Z5366 u22 22) u86 86) u106 106),(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6623,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3433,(R Z7427 u104 104),Z3433,Z3433⟩⟩,⟨⟨(R u15 Z730 15),Z4781,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1655,(R Z5735 u106 106),Z1655,Z1655⟩,⟨(R u116 (R u100 Z2692 100) 116),Z6824,(R u116 (R u100 Z2692 100) 116),(R u116 (R u100 Z2692 100) 116)⟩,⟨Z3680,Z7650,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4028,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u116 Z1016 116),(R Z4980 u76 76),(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨(R Z2028 u104 104),Z6106,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z3025 63),Z7108,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4296 u22 22) u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u58 (R u26 Z1304 26) 58),(R (R Z5205 u22 22) u86 86),(R u58 (R u26 Z1304 26) 58),(R u58 (R u26 Z1304 26) 58)⟩,⟨Z2258,(R Z6359 u88 88),Z2258,Z2258⟩,⟨(R u127 Z3258 127),(R Z7243 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z590,(R Z4658 u106 106),Z590,Z590⟩,⟨Z1481,(R (R (R Z5399 u22 22) u86 86) u106 106),Z1481,Z1481⟩,⟨(R Z2505 u104 104),Z6718,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3491,(R Z7503 u88 88),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z750 79),(R Z4806 u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1737 u38 38),(R Z5819 u106 106),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2745 113),Z6890,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3729,(R Z7716 u104 104),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),(R Z4092 u76 76),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1141,(R (R Z5034 u76 76) u124 124),Z1141,Z1141⟩,⟨Z2121,Z6146,Z2121,Z2121⟩,⟨(R u127 Z3152 127),Z7131,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4424,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1376,(R (R Z5296 u106 106) u124 124),Z1376,Z1376⟩,⟨Z2343,Z6472,Z2343,Z2343⟩,⟨(R u127 Z3292 127),(R Z7283 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z688,Z4708,Z688,Z688⟩,⟨Z1510,(R Z5441 u124 124),Z1510,Z1510⟩,⟨(R u113 Z2535 113),(R Z6748 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3572,(R Z7527 u88 88),Z3572,Z3572⟩⟩,⟨⟨(R u15 Z767 15),(R Z4881 u124 124),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u116 (R u100 Z1847 100) 116),(R Z5838 u106 106),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨Z2806,(R Z6964 u104 104),Z2806,Z2806⟩,⟨Z3765,(R Z7823 u104 104),Z3765,Z3765⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3811,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z792 79),(R Z4886 u106 106),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u116 (R u100 Z1858 100) 116),(R Z5846 u106 106),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R u63 Z2826 63),Z6977,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u100 Z186 100),(R Z4108 u76 76),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1168,(R (R Z5041 u76 76) u106 106),Z1168,Z1168⟩,⟨(R Z2131 u106 106),Z6156,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3164 127),(R Z7153 u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z429,Z4446,Z429,Z429⟩,⟨Z1389,(R Z5310 u124 124),Z1389,Z1389⟩,⟨Z2349,Z6512,Z2349,Z2349⟩,⟨(R u127 Z3300 127),(R Z7309 u88 88),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z694,Z4718,Z694,Z694⟩,⟨Z1529,(R Z5491 u106 106),Z1529,Z1529⟩,⟨(R u113 Z2540 113),(R Z6754 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3589,(R (R Z7546 u88 88) u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3863,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z941,(R Z4910 u76 76),Z941,Z941⟩,⟨Z1911,Z5959,Z1911,Z1911⟩,⟨(R Z2881 u52 52),(R Z7054 u88 88),(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩,⟨⟨Z244,Z4168,Z244,Z244⟩,⟨Z1201,(R (R Z5083 u22 22) u86 86),Z1201,Z1201⟩,⟨(R u58 Z2152 58),(R Z6199 u82 82),(R u58 Z2152 58),(R u58 Z2152 58)⟩,⟨Z3219,(R Z7191 u82 82),Z3219,Z3219⟩⟩,⟨⟨(R u26 Z478 26),Z4502,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u26 Z1406 26),(R (R Z5348 u22 22) u86 86),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u102 Z2383 102),Z6583,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3373,Z7390,Z3373,Z3373⟩⟩,⟨⟨Z715,(R Z4748 u76 76),Z715,Z715⟩,⟨Z1606,(R Z5648 u124 124),Z1606,Z1606⟩,⟨(R u116 (R u113 Z2624 113) 116),(R Z6801 u88 88),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3641,(R Z7590 u104 104),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z3988 u22 22) u86 86),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z975,(R (R (R Z4947 u22 22) u76 76) u86 86),Z975,Z975⟩,⟨(R u102 Z1975 102),Z6056,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R Z2961 u122 122),(R (R Z7088 u88 88) u104 104),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4262 u22 22) u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u26 Z1291 26),Z5186,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2240,Z6242,Z2240,Z2240⟩,⟨(R u63 Z3247 63),(R Z7225 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4634,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1447,(R (R (R Z5371 u22 22) u86 86) u124 124),Z1447,Z1447⟩,⟨Z2465,(R Z6640 u104 104),Z2465,Z2465⟩,⟨Z3454,(R Z7469 u104 104),Z3454,Z3454⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4788 u22 22) u86 86),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5740,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2706 49),(R Z6832 u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3689,(R Z7667 u104 104),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4052 u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1048 u22 22),(R (R Z5005 u76 76) u106 106),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2050,Z6120,Z2050,Z2050⟩,⟨(R u127 Z3062 127),Z7113,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z359,(R (R (R Z4306 u22 22) u86 86) u124 124),Z359,Z359⟩,⟨Z1341,(R Z5245 u124 124),Z1341,Z1341⟩,⟨Z2295,(R Z6395 u88 88),Z2295,Z2295⟩,⟨(R u127 Z3263 127),(R Z7253 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4678,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1494,(R (R Z5405 u22 22) u86 86),Z1494,Z1494⟩,⟨(R u49 Z2524 49),Z6727,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3501,(R Z7508 u88 88),Z3501,Z3501⟩⟩,⟨⟨(R u79 Z755 79),(R Z4836 u124 124),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1783,(R Z5826 u124 124),Z1783,Z1783⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R Z6910 u82 82) u104 104),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3745,(R Z7749 u104 104),Z3745,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3817,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4891,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R u100 Z1866 100) u104 104),(R Z5851 u106 106),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u127 Z2841 127),(R Z7018 u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4116 u76 76) u124 124),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1177 u88 88),(R (R Z5045 u76 76) u124 124),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2137,(R Z6172 u82 82),Z2137,Z2137⟩,⟨Z3177,Z7159,Z3177,Z3177⟩⟩,⟨⟨(R u65 Z441 65),(R Z4462 u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1394,(R (R Z5319 u22 22) u86 86),Z1394,Z1394⟩,⟨Z2355,(R Z6544 u104 104),Z2355,Z2355⟩,⟨Z3320,(R Z7325 u104 104),Z3320,Z3320⟩⟩,⟨⟨Z702,Z4726,Z702,Z702⟩,⟨(R (R Z1547 u86 86) u90 90),Z5499,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u49 Z2548 49),(R Z6765 u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3613,(R Z7552 u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z35,Z3874,Z35,Z35⟩,⟨Z951,(R Z4924 u76 76),Z951,Z951⟩,⟨(R u102 Z1957 102),(R Z5974 u88 88),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2885 u52 52),Z7060,(R Z2885 u52 52),(R Z2885 u52 52)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4176,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u26 Z1236 26),(R (R Z5087 u22 22) u86 86),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2189,(R (R Z6207 u82 82) u104 104),Z2189,Z2189⟩,⟨(R Z3226 u122 122),(R (R Z7203 u82 82) u88 88),(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),(R Z4526 u106 106),(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨(R u26 Z1410 26),(R (R Z5352 u22 22) u86 86),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2390,(R Z6603 u104 104),Z2390,Z2390⟩,⟨Z3392,(R Z7400 u88 88),Z3392,Z3392⟩⟩,⟨⟨Z719,(R Z4761 u106 106),Z719,Z719⟩,⟨Z1629,Z5727,Z1629,Z1629⟩,⟨(R u113 Z2636 113),(R Z6811 u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3649,(R Z7636 u104 104),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4002,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z982,(R (R (R Z4951 u22 22) u76 76) u86 86),Z982,Z982⟩,⟨Z2001,Z6079,Z2001,Z2001⟩,⟨(R u58 (R u26 Z2978 26) 58),(R Z7093 u88 88),(R u58 (R u26 Z2978 26) 58),(R u58 (R u26 Z2978 26) 58)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4272 u22 22) u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u58 (R u26 Z1295 26) 58),(R (R Z5196 u22 22) u86 86),(R u58 (R u26 Z1295 26) 58),(R u58 (R u26 Z1295 26) 58)⟩,⟨Z2245,Z6304,Z2245,Z2245⟩,⟨(R u127 Z3251 127),(R Z7230 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z580,(R Z4642 u124 124),Z580,Z580⟩,⟨Z1466,(R (R Z5392 u22 22) u86 86),Z1466,Z1466⟩,⟨Z2478,Z6659,Z2478,Z2478⟩,⟨Z3462,(R Z7490 u88 88),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4794 u22 22) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5748 u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2731 113),Z6842,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3697,Z7674,Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z141,(R Z4070 u76 76),Z141,Z141⟩,⟨(R Z1071 u86 86),(R (R Z5010 u76 76) u124 124),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R (R Z2056 u36 36) u38 38),Z6131,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u58 Z3083 58),Z7119,(R u58 Z3083 58),(R u58 Z3083 58)⟩⟩,⟨⟨Z372,Z4320,Z372,Z372⟩,⟨Z1362,(R Z5266 u124 124),Z1362,Z1362⟩,⟨Z2315,Z6411,Z2315,Z2315⟩,⟨(R u63 Z3268 63),(R Z7267 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4688 u124 124),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1499,(R (R Z5411 u22 22) u86 86),Z1499,Z1499⟩,⟨(R u113 Z2528 113),Z6735,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3519,(R Z7516 u88 88),Z3519,Z3519⟩⟩,⟨⟨(R u15 Z760 15),Z4853,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u100 Z1796 100),Z5831,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u102 Z2782 102),(R Z6947 u88 88),(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3758,Z7759,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3830,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4897,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1894 u38 38),Z5857,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2850 127),(R Z7040 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z225 65),Z4140,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1187,(R (R Z5057 u22 22) u86 86),Z1187,Z1187⟩,⟨(R u58 Z2142 58),(R Z6184 u82 82),(R u58 Z2142 58),(R u58 Z2142 58)⟩,⟨(R u58 Z3195 58),(R Z7175 u82 82),(R u58 Z3195 58),(R u58 Z3195 58)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4486 u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u26 Z1398 26),(R (R (R Z5325 u22 22) u86 86) u124 124),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2364,Z6552,Z2364,Z2364⟩,⟨Z3327,Z7338,Z3327,Z3327⟩⟩,⟨⟨Z706,(R (R (R Z4735 u22 22) u76 76) u86 86),Z706,Z706⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5600,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u116 (R u113 Z2568 113) 116),(R Z6772 u104 104),(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3618,Z7567,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3882,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z965,(R (R Z4935 u76 76) u124 124),Z965,Z965⟩,⟨(R u102 Z1967 102),Z6011,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2912,(R Z7068 u88 88),Z2912,Z2912⟩⟩,⟨⟨(R u102 Z282 102),(R (R Z4190 u22 22) u86 86),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1280,Z5167,Z1280,Z1280⟩,⟨Z2217,(R Z6212 u82 82),Z2217,Z2217⟩,⟨(R u63 Z3232 63),(R (R (R Z7208 u82 82) u88 88) u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z512,Z4542,Z512,Z512⟩,⟨Z1414,(R (R (R Z5361 u22 22) u86 86) u124 124),Z1414,Z1414⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6612,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3408,Z7412,Z3408,Z3408⟩⟩,⟨⟨Z723,Z4776,Z723,Z723⟩,⟨Z1645,Z5731,Z1645,Z1645⟩,⟨(R u116 (R u100 Z2685 100) 116),Z6821,(R u116 (R u100 Z2685 100) 116),(R u116 (R u100 Z2685 100) 116)⟩,⟨Z3666,(R Z7645 u104 104),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4022 u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1004,(R Z4962 u76 76),Z1004,Z1004⟩,⟨(R Z2024 u104 104),(R Z6102 u82 82),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u58 Z2986 58),(R Z7100 u104 104),(R u58 Z2986 58),(R u58 Z2986 58)⟩⟩,⟨⟨(R u79 Z340 79),(R (R (R Z4288 u22 22) u86 86) u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u58 (R u26 Z1301 26) 58),(R (R Z5202 u22 22) u86 86),(R u58 (R u26 Z1301 26) 58),(R u58 (R u26 Z1301 26) 58)⟩,⟨Z2252,Z6343,Z2252,Z2252⟩,⟨(R u127 Z3255 127),(R Z7236 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z587,(R Z4652 u106 106),Z587,Z587⟩,⟨Z1478,(R (R Z5396 u22 22) u86 86),Z1478,Z1478⟩,⟨(R Z2502 u104 104),Z6676,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3467,(R Z7496 u88 88),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4798 u22 22) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5752 u124 124),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2739 113),Z6874,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3716,(R Z7705 u104 104),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4078 u76 76),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1129,(R Z5031 u76 76),Z1129,Z1129⟩,⟨Z2105,Z6140,Z2105,Z2105⟩,⟨(R u63 Z3128 63),Z7124,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z390,Z4356,Z390,Z390⟩,⟨Z1370,(R Z5290 u124 124),Z1370,Z1370⟩,⟨Z2330,Z6436,Z2330,Z2330⟩,⟨(R u63 Z3272 63),(R (R Z7274 u82 82) u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4696,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1504,(R (R (R Z5415 u22 22) u86 86) u124 124),Z1504,Z1504⟩,⟨(R u113 Z2532 113),(R Z6741 u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3546,(R (R Z7524 u88 88) u104 104),Z3546,Z3546⟩⟩,⟨⟨(R u15 Z764 15),Z4858,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1808,(R Z5835 u124 124),Z1808,Z1808⟩,⟨(R u102 Z2793 102),(R Z6954 u88 88),(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3762,Z7808,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3854,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z917,(R Z4901 u124 124),Z917,Z917⟩,⟨(R u102 Z1900 102),(R Z5864 u124 124),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2863,(R (R Z7046 u82 82) u104 104),Z2863,Z2863⟩⟩,⟨⟨(R u65 Z233 65),Z4158,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1191,(R (R Z5077 u22 22) u86 86),Z1191,Z1191⟩,⟨Z2147,(R Z6192 u82 82),Z2147,Z2147⟩,⟨Z3212,(R Z7186 u82 82),Z3212,Z3212⟩⟩,⟨⟨Z460,Z4494,Z460,Z460⟩,⟨Z1402,(R (R Z5344 u22 22) u86 86),Z1402,Z1402⟩,⟨(R Z2373 u38 38),Z6571,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3357,Z7357,Z3357,Z3357⟩⟩,⟨⟨Z710,(R Z4743 u76 76),Z710,Z710⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5628,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2619 u52 52),(R Z6794 u88 88),(R Z2619 u52 52),(R Z2619 u52 52)⟩,⟨Z3633,(R Z7581 u104 104),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3974 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z970,(R (R (R Z4941 u22 22) u76 76) u86 86),Z970,Z970⟩,⟨(R (R u102 Z1971 102) u104 104),Z6023,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u113 Z2953 113),(R Z7083 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u102 Z291 102),Z4206,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1286 u90 90),(R Z5175 u106 106),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2229,(R Z6218 u82 82),Z2229,Z2229⟩,⟨(R u63 Z3241 63),(R Z7216 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4624 u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R Z5367 u22 22) u86 86),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6631 u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3434,Z7429,Z3434,Z3434⟩⟩,⟨⟨(R u15 Z731 15),(R Z4782 u124 124),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1656 u88 88),(R (R Z5736 u106 106) u124 124),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R (R u116 Z2695 116) u124 124),Z6825,(R (R u116 Z2695 116) u124 124),(R (R u116 Z2695 116) u124 124)⟩,⟨Z3683,(R Z7653 u104 104),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4034,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z4983 u76 76),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2029,Z6108,Z2029,Z2029⟩,⟨(R u63 Z3037 63),Z7109,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4298 u22 22) u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u26 Z1305 26),(R (R (R Z5206 u22 22) u86 86) u124 124),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2261,(R Z6363 u88 88),Z2261,Z2261⟩,⟨(R u127 Z3259 127),(R Z7246 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z591,(R Z4660 u106 106),Z591,Z591⟩,⟨Z1482,(R (R (R Z5400 u22 22) u86 86) u106 106),Z1482,Z1482⟩,⟨(R u49 Z2509 49),Z6719,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3495,(R Z7504 u88 88),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z751 79),Z4807,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 (R u100 Z1750 100) 102),(R Z5820 u106 106),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨Z2750,(R Z6894 u104 104),Z2750,Z2750⟩,⟨Z3733,Z7725,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),(R (R Z4096 u76 76) u106 106),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1142,(R Z5035 u76 76),Z1142,Z1142⟩,⟨Z2122,Z6148,Z2122,Z2122⟩,⟨(R u127 Z3153 127),Z7132,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4426,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1381,(R Z5297 u106 106),Z1381,Z1381⟩,⟨Z2344,Z6480,Z2344,Z2344⟩,⟨(R u127 Z3293 127),(R Z7285 u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z689,Z4710,Z689,Z689⟩,⟨(R u26 Z1512 26),(R Z5447 u106 106),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 Z2536 113),(R (R Z6750 u82 82) u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3574,(R (R Z7532 u88 88) u104 104),Z3574,Z3574⟩⟩,⟨⟨(R u15 Z768 15),Z4882,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u100 Z1848 100),(R Z5839 u106 106),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u63 Z2808 63),Z6971,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3773,(R Z7828 u104 104),Z3773,Z3773⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3813,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u79 Z793 79),(R (R Z4887 u106 106) u124 124),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u100 Z1859 100),(R Z5847 u106 106),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u127 Z2834 127),(R Z6985 u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z188 u76 76),(R Z4110 u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1171,(R Z5042 u76 76),Z1171,Z1171⟩,⟨(R Z2133 u106 106),Z6163,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3165 127),(R Z7154 u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4454,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1390,(R Z5312 u124 124),Z1390,Z1390⟩,⟨Z2351,Z6516,Z2351,Z2351⟩,⟨(R Z3316 u124 124),(R (R Z7313 u88 88) u104 104),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨Z695,Z4720,Z695,Z695⟩,⟨Z1530,Z5495,Z1530,Z1530⟩,⟨Z2541,(R (R Z6757 u82 82) u104 104),Z2541,Z2541⟩,⟨Z3591,(R (R Z7547 u88 88) u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3864,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z948,(R Z4917 u76 76),Z948,Z948⟩,⟨Z1923,(R Z5962 u82 82),Z1923,Z1923⟩,⟨(R Z2882 u52 52),Z7055,(R Z2882 u52 52),(R Z2882 u52 52)⟩⟩,⟨⟨Z247,Z4170,Z247,Z247⟩,⟨Z1202,(R (R Z5084 u22 22) u86 86),Z1202,Z1202⟩,⟨(R u58 Z2153 58),(R Z6200 u82 82),(R u58 Z2153 58),(R u58 Z2153 58)⟩,⟨Z3223,(R Z7197 u82 82),Z3223,Z3223⟩⟩,⟨⟨Z481,(R Z4506 u124 124),Z481,Z481⟩,⟨(R u26 Z1407 26),(R (R Z5349 u22 22) u86 86),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2384,Z6587,Z2384,Z2384⟩,⟨Z3375,Z7393,Z3375,Z3375⟩⟩,⟨⟨Z716,(R (R Z4749 u76 76) u124 124),Z716,Z716⟩,⟨Z1617,(R Z5689 u106 106),Z1617,Z1617⟩,⟨(R u113 Z2633 113),(R Z6802 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3642,(R Z7613 u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3992,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z976,(R (R (R Z4948 u22 22) u76 76) u86 86),Z976,Z976⟩,⟨(R (R u102 Z1976 102) u104 104),Z6063,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u58 Z2968 58),(R Z7089 u88 88),(R u58 Z2968 58),(R u58 Z2968 58)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4264 u22 22) u86 86),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u58 (R u26 Z1292 26) 58),Z5189,(R u58 (R u26 Z1292 26) 58),(R u58 (R u26 Z1292 26) 58)⟩,⟨Z2241,Z6246,Z2241,Z2241⟩,⟨(R u127 Z3248 127),(R Z7227 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4636,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1452,(R (R Z5372 u22 22) u86 86),Z1452,Z1452⟩,⟨Z2475,(R Z6647 u104 104),Z2475,Z2475⟩,⟨Z3456,Z7479,Z3456,Z3456⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4791 u22 22) u86 86),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5741 u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2707 49),Z6833,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3690,(R Z7668 u104 104),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4054 u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1063,(R Z5006 u76 76),Z1063,Z1063⟩,⟨(R (R Z2051 u36 36) u38 38),Z6122,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u127 Z3063 127),Z7114,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z365,(R (R (R Z4308 u22 22) u86 86) u124 124),Z365,Z365⟩,⟨Z1355,Z5260,Z1355,Z1355⟩,⟨Z2300,Z6402,Z2300,Z2300⟩,⟨(R u63 Z3265 63),(R Z7255 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4680,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1495,(R (R (R Z5406 u22 22) u86 86) u124 124),Z1495,Z1495⟩,⟨(R u113 Z2525 113),(R Z6731 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3505,(R Z7510 u88 88),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z757 79),(R Z4842 u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1787 u36 36),Z5827,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6925 u104 104),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3746,(R Z7752 u104 104),Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3823,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4892 u124 124),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1871,Z5853,Z1871,Z1871⟩,⟨(R u127 Z2846 127),(R Z7037 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4126 u22 22) u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1179 u88 88),(R Z5051 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2138,(R (R Z6178 u82 82) u88 88),Z2138,Z2138⟩,⟨(R u58 Z3184 58),Z7163,(R u58 Z3184 58),(R u58 Z3184 58)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4464 u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1395 26),(R (R (R Z5320 u22 22) u86 86) u106 106),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2358,Z6547,Z2358,Z2358⟩,⟨Z3323,Z7327,Z3323,Z3323⟩⟩,⟨⟨Z703,(R Z4732 u124 124),Z703,Z703⟩,⟨(R (R Z1548 u86 86) u90 90),Z5503,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u58 (R u49 Z2549 49) 58),Z6766,(R u58 (R u49 Z2549 49) 58),(R u58 (R u49 Z2549 49) 58)⟩,⟨Z3614,(R Z7553 u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3875,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z960,(R Z4929 u76 76),Z960,Z960⟩,⟨(R u102 Z1958 102),Z5999,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u116 Z2886 116),(R Z7061 u104 104),(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4184 u124 124),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1273,(R Z5095 u106 106),Z1273,Z1273⟩,⟨Z2191,(R (R Z6208 u82 82) u104 104),Z2191,Z2191⟩,⟨Z3227,(R (R Z7204 u82 82) u88 88),Z3227,Z3227⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),Z4530,(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨Z1411,(R (R (R Z5356 u22 22) u86 86) u106 106),Z1411,Z1411⟩,⟨(R u102 Z2394 102),(R Z6604 u104 104),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3395,(R Z7401 u88 88),Z3395,Z3395⟩⟩,⟨⟨Z720,(R (R Z4768 u22 22) u86 86),Z720,Z720⟩,⟨Z1630,Z5728,Z1630,Z1630⟩,⟨(R u116 (R u100 Z2679 100) 116),Z6818,(R u116 (R u100 Z2679 100) 116),(R u116 (R u100 Z2679 100) 116)⟩,⟨Z3661,Z7638,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z88,Z4006,Z88,Z88⟩,⟨Z984,(R Z4953 u76 76),Z984,Z984⟩,⟨Z2002,Z6083,Z2002,Z2002⟩,⟨(R u58 Z2979 58),Z7095,(R u58 Z2979 58),(R u58 Z2979 58)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4282 u22 22) u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u26 Z1296 26),(R (R Z5197 u22 22) u86 86),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2246,Z6311,Z2246,Z2246⟩,⟨(R u127 Z3252 127),(R (R Z7231 u82 82) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z581,(R Z4644 u124 124),Z581,Z581⟩,⟨Z1467,(R (R Z5393 u22 22) u86 86),Z1467,Z1467⟩,⟨Z2479,Z6660,Z2479,Z2479⟩,⟨Z3463,(R Z7491 u88 88),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4795 u22 22) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5749,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2732 113),(R Z6864 u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3701,Z7680,Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z147,(R Z4072 u76 76),Z147,Z147⟩,⟨(R Z1072 u86 86),(R Z5011 u76 76),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2083,Z6132,Z2083,Z2083⟩,⟨(R u58 Z3087 58),Z7120,(R u58 Z3087 58),(R u58 Z3087 58)⟩⟩,⟨⟨Z377,Z4340,Z377,Z377⟩,⟨Z1364,(R Z5285 u106 106),Z1364,Z1364⟩,⟨Z2318,(R Z6423 u104 104),Z2318,Z2318⟩,⟨(R u63 Z3269 63),(R Z7270 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4690,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1500,(R (R Z5412 u22 22) u86 86),Z1500,Z1500⟩,⟨(R u113 Z2529 113),Z6736,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3524,(R Z7517 u88 88),Z3524,Z3524⟩⟩,⟨⟨(R u15 Z761 15),Z4855,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u100 Z1798 100),Z5832,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u102 Z2787 102),(R Z6948 u88 88),(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3759,Z7761,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3831,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4898,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1896 u38 38),(R Z5858 u124 124),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2852 127),(R Z7041 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z226 65),Z4142,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1188,(R (R Z5073 u22 22) u86 86),Z1188,Z1188⟩,⟨(R u58 Z2144 58),(R Z6186 u82 82),(R u58 Z2144 58),(R u58 Z2144 58)⟩,⟨(R u58 Z3196 58),(R Z7176 u82 82),(R u58 Z3196 58),(R u58 Z3196 58)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4488 u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1399,(R (R Z5326 u22 22) u86 86),Z1399,Z1399⟩,⟨Z2367,Z6555,Z2367,Z2367⟩,⟨Z3351,(R Z7346 u104 104),Z3351,Z3351⟩⟩,⟨⟨Z707,(R Z4736 u76 76),Z707,Z707⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5601 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u116 (R u113 Z2570 113) 116),Z6774,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3619,(R Z7571 u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3884,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z966,(R (R (R Z4937 u22 22) u76 76) u86 86),Z966,Z966⟩,⟨(R u102 Z1968 102),Z6012,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u58 (R u49 Z2920 49) 58),Z7069,(R u58 (R u49 Z2920 49) 58),(R u58 (R u49 Z2920 49) 58)⟩⟩,⟨⟨Z284,(R (R Z4191 u22 22) u86 86),Z284,Z284⟩,⟨(R Z1282 u90 90),Z5168,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2218,(R Z6214 u82 82),Z2218,Z2218⟩,⟨(R u63 Z3234 63),(R (R Z7210 u82 82) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4546 u124 124),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1425,(R (R Z5362 u22 22) u86 86),Z1425,Z1425⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6615,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3420,(R Z7416 u104 104),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z726 15),(R Z4777 u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1653 u88 88),(R Z5732 u106 106),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u116 Z2686 116),(R Z6822 u104 104),(R u116 Z2686 116),(R u116 Z2686 116)⟩,⟨Z3668,Z7646,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4024 u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u116 Z1005 116),(R Z4963 u76 76),(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨(R Z2025 u104 104),(R Z6103 u82 82),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3018,Z7102,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4290 u22 22) u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u26 Z1302 26),(R (R Z5203 u22 22) u86 86),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2254,(R Z6350 u88 88),Z2254,Z2254⟩,⟨(R u127 Z3256 127),(R Z7238 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z588,(R Z4654 u106 106),Z588,Z588⟩,⟨Z1479,(R (R (R Z5397 u22 22) u86 86) u106 106),Z1479,Z1479⟩,⟨Z2503,Z6696,Z2503,Z2503⟩,⟨Z3488,(R Z7501 u88 88),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z748 79),Z4800,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5817 u106 106),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2743 113),(R Z6887 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3718,(R Z7713 u104 104),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4079 u76 76),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1130,(R Z5032 u76 76),Z1130,Z1130⟩,⟨Z2107,(R Z6143 u104 104),Z2107,Z2107⟩,⟨(R u63 Z3140 63),Z7126,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4364 u124 124),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1371,(R Z5294 u106 106),Z1371,Z1371⟩,⟨Z2339,Z6452,Z2339,Z2339⟩,⟨(R u63 Z3273 63),(R (R Z7276 u82 82) u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z669,Z4698,Z669,Z669⟩,⟨(R u26 Z1506 26),(R (R Z5416 u22 22) u86 86),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2533 113),Z6742,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3547,(R Z7525 u88 88),Z3547,Z3547⟩⟩,⟨⟨(R u15 Z765 15),(R Z4876 u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1817,Z5836,Z1817,Z1817⟩,⟨(R u102 Z2796 102),(R Z6955 u88 88),(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3763,(R Z7818 u104 104),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3858,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z922,Z4902,Z922,Z922⟩,⟨(R u102 Z1901 102),Z5865,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2875,(R Z7048 u82 82),Z2875,Z2875⟩⟩,⟨⟨(R u65 Z237 65),Z4160,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1192,(R (R Z5080 u22 22) u86 86),Z1192,Z1192⟩,⟨(R u58 Z2148 58),(R Z6194 u82 82),(R u58 Z2148 58),(R u58 Z2148 58)⟩,⟨Z3213,(R (R Z7188 u82 82) u88 88),Z3213,Z3213⟩⟩,⟨⟨(R u26 Z471 26),Z4496,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1403,(R (R (R Z5345 u22 22) u86 86) u106 106),Z1403,Z1403⟩,⟨(R u102 Z2376 102),(R Z6575 u104 104),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3359,(R Z7378 u104 104),Z3359,Z3359⟩⟩,⟨⟨Z711,(R (R Z4744 u76 76) u106 106),Z711,Z711⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5630 u124 124),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z6795 u88 88),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3635,Z7582,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3976 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z971,(R (R (R Z4944 u22 22) u76 76) u86 86),Z971,Z971⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z6034 u82 82),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u113 Z2955 113),(R Z7084 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4246 u124 124),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1287,(R Z5177 u106 106),Z1287,Z1287⟩,⟨Z2236,(R Z6219 u82 82),Z2236,Z2236⟩,⟨(R u63 Z3242 63),(R Z7217 u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4626,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R Z5368 u22 22) u86 86),(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6632 u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3437,Z7439,Z3437,Z3437⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4784 u22 22) u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1657 u88 88),(R Z5737 u106 106),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2700,Z6827,Z2700,Z2700⟩,⟨Z3684,Z7655,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4038,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1023,(R Z4987 u76 76),Z1023,Z1023⟩,⟨Z2038,(R Z6114 u88 88),Z2038,Z2038⟩,⟨(R u127 Z3056 127),Z7110,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z349,(R (R Z4300 u22 22) u86 86),Z349,Z349⟩,⟨(R u58 (R u26 Z1306 26) 58),(R (R Z5207 u22 22) u86 86),(R u58 (R u26 Z1306 26) 58),(R u58 (R u26 Z1306 26) 58)⟩,⟨(R Z2264 u36 36),(R (R Z6373 u88 88) u104 104),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R u127 Z3260 127),(R (R Z7250 u82 82) u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z618,(R Z4662 u106 106),Z618,Z618⟩,⟨Z1490,(R (R (R (R Z5401 u22 22) u86 86) u106 106) u124 124),Z1490,Z1490⟩,⟨(R u49 Z2510 49),Z6720,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3496,(R (R Z7505 u88 88) u104 104),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z752 79),Z4809,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u102 (R u100 Z1751 100) 102),(R (R Z5821 u106 106) u124 124),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨Z2753,Z6896,Z2753,Z2753⟩,⟨Z3735,(R Z7734 u104 104),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),(R Z4098 u76 76),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1153,(R (R Z5038 u76 76) u106 106),Z1153,Z1153⟩,⟨Z2125,Z6150,Z2125,Z2125⟩,⟨(R u127 Z3154 127),Z7133,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4438,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1382,Z5303,Z1382,Z1382⟩,⟨Z2345,Z6488,Z2345,Z2345⟩,⟨(R u127 Z3294 127),(R Z7300 u104 104),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z690,Z4712,Z690,Z690⟩,⟨(R u26 Z1513 26),(R Z5457 u106 106),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u113 Z2537 113),(R Z6751 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3575,(R Z7534 u88 88),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z786 79),(R Z4883 u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u116 (R u100 Z1852 100) 116),(R Z5840 u106 106),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R u63 Z2811 63),Z6972,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3787,Z7833,Z3787,Z3787⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29611 ok29611)
