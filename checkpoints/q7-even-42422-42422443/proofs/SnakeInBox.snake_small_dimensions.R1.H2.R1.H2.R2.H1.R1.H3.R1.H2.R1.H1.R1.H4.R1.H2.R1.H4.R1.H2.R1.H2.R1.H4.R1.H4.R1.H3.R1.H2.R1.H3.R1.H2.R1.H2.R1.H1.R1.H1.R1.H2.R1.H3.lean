import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s28696 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3318163) (lf 57349) (lf 57349)) (node (lf 129204361715851) (lf 119857237147676) (lf 129204361715851) (lf 129204361715851)) (node (lf 16175079625) (lf 11140849702) (lf 16175079625) (lf 16175079625)) (node (lf 1657395039200706664) (lf 14764703832) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 11476885643) (lf 107212853379100) (lf 11476885643) (lf 11476885643)) (node (lf 31339638579221) (lf 105564793733166) (lf 31339638579221) (lf 31339638579221)) (node (lf 53332287332425) (lf 1044942872669577284) (lf 53332287332425) (lf 53332287332425)) (node (lf 17248985273) (lf 1098993765584666706) (lf 17248985273) (lf 17248985273))) (node (node (lf 3691175955) (lf 1008913531397734458) (lf 3691175955) (lf 3691175955)) (node (lf 33539064504365) (lf 12482936890) (lf 33539064504365) (lf 33539064504365)) (node (lf 106390194929471084095537184) (lf 891787498916200456) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 2056431)) (node (node (lf 1319055) (lf 7896017190651223769104) (lf 1319055) (lf 1319055)) (node (lf 113812943986823) (lf 8265105228598277226574) (lf 113812943986823) (lf 113812943986823)) (node (lf 16175145189) (lf 93469628776486) (lf 16175145189) (lf 16175145189)) (lf 3522863))) (node (node (node (lf 1204363) (lf 3309933) (lf 1204363) (lf 1204363)) (node (lf 61026049810447) (lf 98967589650476) (lf 61026049810447) (lf 61026049810447)) (node (lf 102158438002440724053245970) (lf 13288333382) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7852679219) (lf 882798991359115306) (lf 7852679219) (lf 7852679219))) (node (node (lf 9731956875) (lf 11543273516) (lf 9731956875) (lf 9731956875)) (node (lf 134152566751380) (lf 105565196386356) (lf 134152566751380) (lf 134152566751380)) (node (lf 121510733439131) (lf 1062960569982378058) (lf 121510733439131) (lf 121510733439131)) (lf 16980599019)) (node (node (lf 12416360585) (lf 13423108168) (lf 12416360585) (lf 12416360585)) (node (lf 532543) (lf 12885590080) (lf 532543) (lf 532543)) (node (lf 1876131) (lf 13288128524) (lf 1876131) (lf 1876131)) (lf 2105597)) (node (node (lf 6509830161) (lf 6641602571436743295004) (lf 6509830161) (lf 6509830161)) (node (lf 48933166964745) (lf 882780300131205128) (lf 48933166964745) (lf 48933166964745)) (node (lf 16846250155) (lf 11409227818) (lf 16846250155) (lf 16846250155)) (lf 3473729))) (node (node (node (lf 107762072748165) (lf 3449251) (lf 107762072748165) (lf 107762072748165)) (node (lf 16174669997) (lf 9297996777246626889772) (lf 16174669997) (lf 16174669997)) (node (lf 64327672045651) (lf 15571083368) (lf 64327672045651) (lf 64327672045651)) (node (lf 68727329300533) (lf 107758045659196) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1187983) (lf 900827139937992756) (lf 1187983) (lf 1187983)) (node (lf 35737953558581) (lf 138550545711156) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332555816989) (lf 9126903816) (lf 53332555816989) (lf 53332555816989)) (lf 114852675792889672658419772)) (node (node (lf 12550627475) (lf 15033720928) (lf 12550627475) (lf 12550627475)) (node (lf 17248559289) (lf 123158724870216) (lf 17248559289) (lf 17248559289)) (node (lf 7852630117) (lf 127550328864780) (lf 7852630117) (lf 7852630117)) (lf 3293443)) (node (node (lf 1400995) (lf 7379508363183486566428) (lf 1400995) (lf 1400995)) (node (lf 1663051) (lf 6375833612) (lf 1663051) (lf 1663051)) (node (lf 132507057823917) (lf 111063023042616) (lf 132507057823917) (lf 132507057823917)) (lf 3375433))) (node (node (node (lf 1140924421) (lf 927848735286345744) (lf 1140924421) (lf 1140924421)) (node (lf 63225610002451) (lf 119858310889516) (lf 63225610002451) (lf 63225610002451)) (node (lf 48934106587207) (lf 909828286174543928) (lf 48934106587207) (lf 48934106587207)) (node (lf 7986798679) (lf 891820484265033796) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161436819) (lf 13087719478) (lf 14161436819) (lf 14161436819)) (node (lf 67623924949035) (lf 109963377180726) (lf 67623924949035) (lf 67623924949035)) (node (lf 123160135155868) (lf 127552476479496) (lf 123160135155868) (lf 123160135155868)) (lf 1056891)) (node (node (lf 87971467575444) (lf 1135024766928781398) (lf 87971467575444) (lf 87971467575444)) (node (lf 125907571875973) (lf 14362001492) (lf 125907571875973) (lf 125907571875973)) (node (lf 15638257863) (lf 7305793440084505690132) (lf 15638257863) (lf 15638257863)) (lf 3490077)) (node (node (lf 7046897673) (lf 8264979100320919928860) (lf 7046897673) (lf 7046897673)) (node (lf 12322848423038629232654) (lf 882786897200971796) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16175194347) (lf 108864805060676) (lf 16175194347) (lf 16175194347)) (lf 3293523)))) (node (node (node (node (lf 155655) (lf 3473761) (lf 155655) (lf 155655)) (node (lf 8633913991695749628042) (lf 981870486714220572) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 131956429406408) (lf 14966669354) (lf 131956429406408) (lf 131956429406408)) (node (lf 16175194345) (lf 127558113624156) (lf 16175194345) (lf 16175194345))) (node (node (lf 15944059559947) (lf 1008913529384468508) (lf 15944059559947) (lf 15944059559947)) (node (lf 64324987412501) (lf 11677630510) (lf 64324987412501) (lf 64324987412501)) (node (lf 1549287205854937160) (lf 945864779774967878) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 1153056760913526968)) (node (node (lf 1499287) (lf 900827140743299136) (lf 1499287) (lf 1499287)) (node (lf 68723570860077) (lf 138550948364346) (lf 68723570860077) (lf 68723570860077)) (node (lf 15101304993) (lf 945830694444744712) (lf 15101304993) (lf 15101304993)) (lf 2023647)) (node (node (lf 1269903) (lf 7084387473004291375120) (lf 1269903) (lf 1269903)) (node (lf 127008023109831) (lf 1080987063388209236) (lf 127008023109831) (lf 127008023109831)) (node (lf 1080992019110461640) (lf 107763280150566) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3359031))) (node (node (node (lf 1597587) (lf 3408241) (lf 1597587) (lf 1597587)) (node (lf 11745452175) (lf 9297969755648862617644) (lf 11745452175) (lf 11745452175)) (node (lf 133605092909203) (lf 14966931530) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577896691) (lf 7748515317645549535288) (lf 16577896691) (lf 16577896691))) (node (node (lf 11745222795) (lf 1008900885470511148) (lf 11745222795) (lf 11745222795)) (node (lf 93696104730989123407757334) (lf 9298023803242437673012) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003407855819) (lf 1044950569250971730) (lf 138003407855819) (lf 138003407855819)) (lf 16846315707)) (node (node (lf 101165808402580) (lf 1008916280780783688) (lf 101165808402580) (lf 101165808402580)) (node (lf 1581247) (lf 131954281152576) (lf 1581247) (lf 1581247)) (node (lf 1892515) (lf 16375513100) (lf 1892515) (lf 1892515)) (lf 2105585)) (node (node (lf 12953329821) (lf 7379472334386467536924) (lf 12953329821) (lf 12953329821)) (node (lf 57729259970569) (lf 945830694914506760) (lf 57729259970569) (lf 57729259970569)) (node (lf 68727060930667) (lf 11945869362) (lf 68727060930667) (lf 68727060930667)) (lf 3178821))) (node (node (node (lf 4765048839) (lf 3416479) (lf 4765048839) (lf 4765048839)) (node (lf 12953428113) (lf 7896071249239915102252) (lf 12953428113) (lf 12953428113)) (node (lf 64327135158293) (lf 16376127604) (lf 64327135158293) (lf 64327135158293)) (node (lf 13724904574675183108148) (lf 108857557303356) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 3422724115) (lf 107214463991860) (lf 3422724115) (lf 3422724115)) (node (lf 12416639157) (lf 981883680853753908) (lf 12416639157) (lf 12416639157)) (node (lf 68725987057749) (lf 81372987424776) (lf 68725987057749) (lf 68725987057749)) (lf 139105067245789)) (node (node (lf 14698373275) (lf 16912769148) (lf 14698373275) (lf 14698373275)) (node (lf 614467) (lf 7896134315027861192776) (lf 614467) (lf 614467)) (node (lf 16443580645) (lf 101165002326036) (lf 16443580645) (lf 16443580645)) (lf 3178765)) (node (node (lf 6912663591) (lf 7896017197248293535772) (lf 6912663591) (lf 6912663591)) (node (lf 12175328513094792527882) (lf 122608834625548) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 9298240007368016167084) (lf 127555697705016) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3260747))) (node (node (node (lf 13490004103) (lf 774708756574732316) (lf 13490004103) (lf 13490004103)) (node (lf 102816619602099) (lf 927836086876094508) (lf 102816619602099) (lf 102816619602099)) (node (lf 103367511432038939215052822) (lf 120952655151164) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2023655) (lf 8117513256112264724548) (lf 2023655) (lf 2023655))) (node (node (lf 10182981046450943836164) (lf 1008913531129298998) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 138001260109995) (lf 123157516910646) (lf 138001260109995) (lf 138001260109995)) (node (lf 138553499295900) (lf 7305739390291907379208) (lf 138553499295900) (lf 138553499295900)) (lf 1007727)) (node (node (lf 120956816408724) (lf 1135030264486920288) (lf 120956816408724) (lf 120956816408724)) (node (lf 1026930679425286276) (lf 16912449620) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16577781959) (lf 8560172037099036901396) (lf 16577781959) (lf 16577781959)) (lf 3490079)) (node (node (lf 1400875) (lf 105563585773596) (lf 1400875) (lf 1400875)) (node (lf 16040714443) (lf 909808494965243924) (lf 16040714443) (lf 16040714443)) (node (lf 16040943823) (lf 129755526299716) (lf 16040943823) (lf 16040943823)) (lf 3424599)))) (node (node (node (node (lf 1138821) (lf 3162467) (lf 1138821) (lf 1138821)) (node (lf 59926403964941) (lf 7379481350381815316524) (lf 59926403964941) (lf 59926403964941)) (node (lf 1080987069697294480) (lf 12348809272) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 17248952557) (lf 134156257230956) (lf 17248952557) (lf 17248952557))) (node (node (lf 9887652997286160605194) (lf 878300894926897196) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 64325524299797) (lf 7084387492795500675124) (lf 64325524299797) (lf 64325524299797)) (node (lf 51133398278219) (lf 1044943972181205062) (lf 51133398278219) (lf 51133398278219)) (lf 140753864818872)) (node (node (lf 12282159239) (lf 13087801408) (lf 12282159239) (lf 12282159239)) (node (lf 68723839311925) (lf 9298239979323086733370) (lf 68723839311925) (lf 68723839311925)) (node (lf 942181) (lf 945837291111350284) (lf 942181) (lf 942181)) (lf 1827007)) (node (node (lf 1564823) (lf 9298023783451228373008) (lf 1564823) (lf 1564823)) (node (lf 8486430125394151096454) (lf 9298167939321234718810) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7181262891) (lf 120957419880486) (lf 7181262891) (lf 7181262891)) (lf 3359035))) (node (node (node (lf 1409359877) (lf 3506545) (lf 1409359877) (lf 1409359877)) (node (lf 16040452239) (lf 819749695819005996) (lf 16040452239) (lf 16040452239)) (node (lf 1089988771729391762) (lf 1564760) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577880275) (lf 9002893914660080746552) (lf 16577880275) (lf 16577880275))) (node (node (lf 13892968591) (lf 13087653934) (lf 13892968591) (lf 13892968591)) (node (lf 101717107859607) (lf 8043681235024925491252) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956933029675210) (lf 122610311200856) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 9298289549712696230074)) (node (node (lf 1269787) (lf 13826023502) (lf 1269787) (lf 1269787)) (node (lf 1581121) (lf 1008911876090396736) (lf 1581121) (lf 1581121)) (node (lf 1990851) (lf 107758045659148) (lf 1990851) (lf 1990851)) (lf 17248952513)) (node (node (lf 1843361) (lf 8043555121041219354652) (lf 1843361) (lf 1843361)) (node (lf 15638012103) (lf 1062924286098661384) (lf 15638012103) (lf 15638012103)) (node (lf 13429734148749317144620) (lf 11946098738) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3293509))) (node (node (node (lf 13355786375) (lf 3383707) (lf 13355786375) (lf 13355786375)) (node (lf 105564794618000) (lf 7600959372857044434988) (lf 105564794618000) (lf 105564794618000)) (node (lf 64327403610181) (lf 93464864194602) (lf 64327403610181) (lf 64327403610181)) (node (lf 16443662517) (lf 1062964968028782652) (lf 16443662517) (lf 16443662517))) (node (node (lf 10134659219) (lf 1080962877555081268) (lf 10134659219) (lf 10134659219)) (node (lf 1515703) (lf 8855401024664405458996) (lf 1515703) (lf 1515703)) (node (lf 12839492374438441861204) (lf 101164197019656) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 141304224653533)) (node (node (lf 51129237020685) (lf 117658683621460) (lf 51129237020685) (lf 51129237020685)) (node (lf 1663171) (lf 1135017065582329928) (lf 1663171) (lf 1663171)) (node (lf 16443547845) (lf 115458653700116) (lf 16443547845) (lf 16443547845)) (lf 3408145)) (node (node (lf 819750800901554310) (lf 6863008536317934354460) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 120410416439435) (lf 6376062988) (lf 120410416439435) (lf 120410416439435)) (node (lf 1135039063399366828) (lf 13288128572) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3440975))) (node (node (node (lf 900799099506311300) (lf 819744752848519196) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 133603213631667) (lf 8265105209906579554348) (lf 133603213631667) (lf 133603213631667)) (node (lf 1108007568553951430) (lf 909834883244310596) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577880247) (lf 1062957271447437380) (lf 16577880247) (lf 16577880247))) (node (node (lf 10182981059645553156100) (lf 1135014320695902262) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 1126004372998078634) (lf 105565599039546) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 778319) (lf 990866690986704904) (lf 778319) (lf 778319)) (lf 909375)) (node (node (lf 221207) (lf 8264843985735028801552) (lf 221207) (lf 221207)) (node (lf 47834057990151) (lf 138552827412566) (lf 47834057990151) (lf 47834057990151)) (node (lf 1908841) (lf 945837291514511380) (lf 1908841) (lf 1908841)) (lf 3457321)) (node (node (lf 102816082665643) (lf 8265006121918684200988) (lf 102816082665643) (lf 102816082665643)) (node (lf 16040714383) (lf 81370236518420) (lf 16040714383) (lf 16040714383)) (node (lf 16040714415) (lf 129755660517446) (lf 16040714415) (lf 16040714415)) (lf 3342681)))) (node (node (node (node (lf 1138823) (lf 3309929) (lf 1138823) (lf 1138823)) (node (lf 15839109290) (lf 6715425585324827770924) (lf 15839109290) (lf 15839109290)) (node (lf 63228026216531) (lf 13154902084) (lf 63228026216531) (lf 63228026216531)) (node (lf 1974505) (lf 891803990382575654) (lf 1974505) (lf 1974505))) (node (node (lf 1140973575) (lf 878304193461829676) (lf 1140973575) (lf 1140973575)) (node (lf 134702322573461) (lf 7896044232040197341236) (lf 134702322573461) (lf 134702322573461)) (node (lf 104576584825608357357961242) (lf 111057050468426) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 8389615675)) (node (node (lf 12416376981) (lf 981890282822516800) (lf 12416376981) (lf 12416376981)) (node (lf 33538661785629) (lf 8043681241621995257920) (lf 33538661785629) (lf 33538661785629)) (node (lf 1892581) (lf 11408850956) (lf 1892581) (lf 1892581)) (lf 8658067521)) (node (node (lf 2214830097) (lf 9664364560) (lf 2214830097) (lf 2214830097)) (node (lf 48933166964805) (lf 12818907144) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906726059) (lf 101166478721066) (lf 15906726059) (lf 15906726059)) (lf 3350935))) (node (node (node (lf 4630683653) (lf 3277173) (lf 4630683653) (lf 4630683653)) (node (lf 131403384938639) (lf 7379535393577343860780) (lf 131403384938639) (lf 131403384938639)) (node (lf 48933972369477) (lf 14764728412) (lf 48933972369477) (lf 48933972369477)) (node (lf 16309182643) (lf 9002956965054864048184) (lf 16309182643) (lf 16309182643))) (node (node (lf 1224996691971784716) (lf 878301994975412276) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 9076653869361651925142) (lf 12080283700) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956382669815962) (lf 1044956066809110620) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 68727329366077)) (node (node (lf 10537361555) (lf 14362632278) (lf 10537361555) (lf 10537361555)) (node (lf 96718788228421268288241696) (lf 113263120072776) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1876069) (lf 1044943972181000204) (lf 1876069) (lf 1876069)) (lf 3195139)) (node (node (lf 319523) (lf 7084333436405832597532) (lf 319523) (lf 319523)) (node (lf 13490495625) (lf 778252) (lf 13490495625) (lf 13490495625)) (node (lf 139104396091627) (lf 134152364916786) (lf 139104396091627) (lf 139104396091627)) (lf 3227975))) (node (node (node (lf 13355901063) (lf 878304191582781456) (lf 13355901063) (lf 13355901063)) (node (lf 131954281660560) (lf 9298059827641410191404) (lf 131954281660560) (lf 131954281660560)) (node (lf 51132995510293) (lf 93464864423978) (lf 51132995510293) (lf 51132995510293)) (node (lf 16443547829) (lf 129749620555836) (lf 16443547829) (lf 16443547829))) (node (node (lf 12013723795) (lf 878304194132918326) (lf 12013723795) (lf 12013723795)) (node (lf 1581241) (lf 102266795671606) (lf 1581241) (lf 1581241)) (node (lf 123709890977949) (lf 111059801817096) (lf 123709890977949) (lf 123709890977949)) (lf 1153060609606975708)) (node (node (lf 85837127663781805736280084) (lf 123158389325908) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11953868501719538221060) (lf 117661569302606) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7047274535) (lf 882786895388966932) (lf 7047274535) (lf 7047274535)) (lf 3522833)) (node (node (lf 8486322024707295297670) (lf 7379535384781250838556) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1053955576127045770) (lf 14966489108) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7584211023) (lf 14764703804) (lf 7584211023) (lf 7584211023)) (lf 3162451))) (node (node (node (lf 5033271307) (lf 900827138327379996) (lf 5033271307) (lf 5033271307)) (node (lf 8929061900174174208146) (lf 7379508373079091216430) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 9076798001593970114710) (lf 107758515585092) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577896681) (lf 1044943972181147718) (lf 16577896681) (lf 16577896681))) (node (node (lf 12147990677) (lf 13087752250) (lf 12147990677) (lf 12147990677)) (node (lf 35738222026805) (lf 109963645616186) (lf 35738222026805) (lf 35738222026805)) (node (lf 1827023) (lf 882780299661443080) (lf 1827023) (lf 1827023)) (lf 2105583)) (node (node (lf 778255) (lf 8264916043329066860560) (lf 778255) (lf 778255)) (node (lf 98531217821732469624815622) (lf 138553498501216) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13282160193960349040712) (lf 1044916484390453268) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3391789)) (node (node (lf 129205167038635) (lf 9298059818845317169180) (lf 129205167038635) (lf 129205167038635)) (node (lf 13893181585) (lf 1044916484390510612) (lf 13893181585) (lf 13893181585)) (node (lf 13577380161132323242088) (lf 14093582418) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3539291))))) (node (node (node (node (node (lf 90117) (lf 3375457) (lf 90117) (lf 90117)) (node (lf 8633913991695816810658) (lf 123155772080156) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 15101141137) (lf 14966636582) (lf 15101141137) (lf 15101141137)) (node (lf 132507192107241) (lf 15570108504) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 13624369291) (lf 963877533110681628) (lf 13624369291) (lf 13624369291)) (node (lf 64325255864371) (lf 9298023799943902789678) (lf 64325255864371) (lf 64325255864371)) (node (lf 12691792317210438565960) (lf 1062957271447494724) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 16443580601) (lf 9003002015344788996178) (lf 16443580601) (lf 16443580601))) (node (node (lf 5838921751) (lf 1080966176089964602) (lf 5838921751) (lf 5838921751)) (node (lf 33539064504349) (lf 117660227125306) (lf 33539064504349) (lf 33539064504349)) (node (lf 12987084341976450695200) (lf 8707754990291166740488) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 2056415)) (node (node (lf 1564833) (lf 8264952072126085890064) (lf 1564833) (lf 1564833)) (node (lf 127008023060679) (lf 1008923970718318676) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789388489) (lf 97867675353126) (lf 132506789388489) (lf 132506789388489)) (lf 3162419))) (node (node (node (lf 1335435) (lf 3342701) (lf 1335435) (lf 1335435)) (node (lf 11142328850567594852366) (lf 810742496564248620) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 102158438020455122562727954) (lf 14966898758) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7986896947) (lf 945853783786094642) (lf 7986896947) (lf 7986896947))) (node (node (lf 9731956871) (lf 13087637548) (lf 9731956871) (lf 9731956871)) (node (lf 134152768102548) (lf 864790090139303988) (lf 134152768102548) (lf 134152768102548)) (node (lf 138003542139083) (lf 115455096979538) (lf 138003542139083) (lf 138003542139083)) (lf 16980599003)) (node (node (lf 12416458889) (lf 13423370312) (lf 12416458889) (lf 12416458889)) (node (lf 516155) (lf 117660629778496) (lf 516155) (lf 516155)) (node (lf 1925351) (lf 720908) (lf 1925351) (lf 1925351)) (lf 17249050865)) (node (node (lf 6510092321) (lf 6715389547731715719196) (lf 6510092321) (lf 6510092321)) (node (lf 57729259986953) (lf 891817738707189768) (lf 57729259986953) (lf 57729259986953)) (node (lf 15772246187) (lf 127554758180906) (lf 15772246187) (lf 15772246187)) (lf 3506497))) (node (node (node (lf 1105927) (lf 3187075) (lf 1105927) (lf 1105927)) (node (lf 12953444497) (lf 7379562415175108132908) (lf 12953444497) (lf 12953444497)) (node (lf 51132995624981) (lf 15839256684) (lf 51132995624981) (lf 51132995624981)) (node (lf 68727329169461) (lf 990899676335603772) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1187977) (lf 12080930868) (lf 1187977) (lf 1187977)) (node (lf 3825655861) (lf 927840484922605620) (lf 3825655861) (lf 3825655861)) (node (lf 68725718605909) (lf 882780298318807048) (lf 68725718605909) (lf 68725718605909)) (lf 114852675792889672658288700)) (node (node (lf 14698111123) (lf 15033983072) (lf 14698111123) (lf 14698111123)) (node (lf 1153027620231119008) (lf 131954818023496) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7315693637) (lf 134148203937804) (lf 7315693637) (lf 7315693637)) (lf 3318163)) (node (node (lf 1466531) (lf 98966515908636) (lf 1466531) (lf 1466531)) (node (lf 58829979639883) (lf 107764957872140) (lf 58829979639883) (lf 58829979639883)) (node (lf 139104396091565) (lf 115461069619256) (lf 139104396091565) (lf 139104396091565)) (lf 3162443))) (node (node (node (lf 4899086345) (lf 963877532305375248) (lf 4899086345) (lf 4899086345)) (node (lf 63225878437907) (lf 123156845821996) (lf 63225878437907) (lf 63225878437907)) (node (lf 103367511432038939215151174) (lf 107758515421244) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986798647) (lf 8707755023276515573828) (lf 7986798647) (lf 7986798647))) (node (node (lf 7748434236364146507923) (lf 963877534855512118) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94905178124558541550665754) (lf 900819986669961270) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1135030266232520860) (lf 129751499767816) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 1056879)) (node (node (lf 990879889489084564) (lf 1008926176385433690) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 125357748953282) (lf 14630469716) (lf 125357748953282) (lf 125357748953282)) (node (lf 15638257831) (lf 7748515297854340235284) (lf 15638257831) (lf 15638257831)) (lf 3522845)) (node (node (lf 162731479318536) (lf 8855274910680699322396) (lf 162731479318536) (lf 162731479318536)) (node (lf 12322920488879339945998) (lf 1004410478975811604) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16175194343) (lf 115461874925636) (lf 16175194343) (lf 16175194343)) (lf 3342675)))) (node (node (node (node (lf 155659) (lf 3490145) (lf 155659) (lf 155659)) (node (lf 1417261) (lf 1134992876326518812) (lf 1417261) (lf 1417261)) (node (lf 123159128375440) (lf 12819251250) (lf 123159128375440) (lf 123159128375440)) (node (lf 1974511) (lf 134155183489116) (lf 1974511) (lf 1974511))) (node (node (lf 15944059559941) (lf 1080953531236483100) (lf 15944059559941) (lf 15944059559941)) (node (lf 33538930286613) (lf 123156980039726) (lf 33538930286613) (lf 33538930286613)) (node (lf 1549291054346977352) (lf 108858027212870) (lf 1549291054346977352) (lf 1549291054346977352)) (lf 140753999134904)) (node (node (lf 1761431) (lf 12885426211) (lf 1761431) (lf 1761431)) (node (lf 68723570860061) (lf 1008908577555513402) (lf 68723570860061) (lf 68723570860061)) (node (lf 1153045214564941984) (lf 1044909887320686600) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 2023615)) (node (node (lf 1564827) (lf 8264979093723850162192) (lf 1564827) (lf 1564827)) (node (lf 127007486173319) (lf 1135030259721961556) (lf 127007486173319) (lf 127007486173319)) (node (lf 1925227) (lf 111061815083046) (lf 1925227) (lf 1925227)) (lf 3424567))) (node (node (node (lf 7158066364012550996100) (lf 3441009) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16040452267) (lf 7084369473998944649260) (lf 16040452267) (lf 16040452267)) (node (lf 133605361344659) (lf 14094426194) (lf 133605361344659) (lf 133605361344659)) (node (lf 16846332147) (lf 882806687940509752) (lf 16846332147) (lf 16846332147))) (node (node (lf 13892706443) (lf 1135001675037114412) (lf 13892706443) (lf 13892706443)) (node (lf 101717107957927) (lf 109963242962996) (lf 101717107957927) (lf 101717107957927)) (node (lf 120410684874907) (lf 1062964968028889170) (lf 120410684874907) (lf 120410684874907)) (lf 16846250203)) (node (node (lf 101165137297544) (lf 1080973874818842696) (lf 101165137297544) (lf 101165137297544)) (node (lf 1564859) (lf 138551351017536) (lf 1564859) (lf 1564859)) (node (lf 1990891) (lf 115454224334860) (lf 1990891) (lf 1990891)) (lf 2105569)) (node (node (lf 15100813469) (lf 94568469331996) (lf 15100813469) (lf 15100813469)) (node (lf 57730333745161) (lf 74773166751752) (lf 57730333745161) (lf 57730333745161)) (node (lf 68727060930661) (lf 107764085456946) (lf 68727060930661) (lf 68727060930661)) (lf 3195205))) (node (node (node (lf 9597689991) (lf 3506557) (lf 9597689991) (lf 9597689991)) (node (lf 16174817453) (lf 8265006130714777223212) (lf 16174817453) (lf 16174817453)) (node (lf 51133264076869) (lf 16375513183) (lf 51133264076869) (lf 51133264076869)) (node (lf 112434676543674628493180980) (lf 1044943972181000252) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 5570207763) (lf 963877534721294388) (lf 5570207763) (lf 5570207763)) (node (lf 12416639157) (lf 1008905279020630068) (lf 12416639157) (lf 12416639157)) (node (lf 53332555767837) (lf 91268592222216) (lf 53332555767837) (lf 53332555767837)) (lf 139105067180253)) (node (node (lf 8043618171440365453450) (lf 16913031292) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 680003) (lf 963880277192114248) (lf 680003) (lf 680003)) (node (lf 15638241477) (lf 9932603412) (lf 15638241477) (lf 15638241477)) (lf 3293453)) (node (node (lf 100617059360903) (lf 8043591149838238384156) (lf 100617059360903) (lf 100617059360903)) (node (lf 12175328519691862294538) (lf 111057050353676) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1080994218402152620) (lf 129754720993336) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3293515))) (node (node (node (lf 9731907717) (lf 878296495806578716) (lf 9731907717) (lf 9731907717)) (node (lf 100617462112403) (lf 963864884029325356) (lf 100617462112403) (lf 100617462112403)) (node (lf 135804116164807) (lf 129749620613180) (lf 135804116164807) (lf 135804116164807)) (node (lf 2023639) (lf 9002956971651933814852) (lf 2023639) (lf 2023639))) (node (node (lf 10182981059645553156114) (lf 1080963977066709046) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 138001260109979) (lf 1008906378532257846) (lf 138001260109979) (lf 138001260109979)) (node (lf 794719) (lf 882780298319200264) (lf 794719) (lf 794719)) (lf 1007711)) (node (node (lf 120957017759892) (lf 6641530507245635469328) (lf 120957017759892) (lf 120957017759892)) (node (lf 125357547602052) (lf 119861129461846) (lf 125357547602052) (lf 125357547602052)) (node (lf 16577781927) (lf 9002893894868871446548) (lf 16577781927) (lf 16577781927)) (lf 3522847)) (node (node (lf 32438747504683) (lf 864776895999770652) (lf 32438747504683) (lf 32438747504683)) (node (lf 13893197967) (lf 1004413777510744084) (lf 13893197967) (lf 13893197967)) (node (lf 16040943791) (lf 134153572876356) (lf 16040943791) (lf 16040943791)) (lf 3178841)))) (node (node (node (node (lf 1204357) (lf 3309923) (lf 1204357) (lf 1204357)) (node (lf 59927477723149) (lf 95669054717996) (lf 59927477723149) (lf 59927477723149)) (node (lf 131956429357200) (lf 14966784056) (lf 131956429357200) (lf 131956429357200)) (node (lf 17248952557) (lf 765703200144965670) (lf 17248952557) (lf 17248952557))) (node (node (lf 9887652997285959254020) (lf 819749701120606252) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11363716799950966136852) (lf 7379535397975390371892) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 67626206978123) (lf 1062958370959122502) (lf 67626206978123) (lf 67626206978123)) (lf 2056315)) (node (node (lf 14429642887) (lf 927847087293972544) (lf 14429642887) (lf 14429642887)) (node (lf 35738221912093) (lf 109964048269376) (lf 35738221912093) (lf 35738221912093)) (node (lf 942183) (lf 81369766199308) (lf 942183) (lf 942183)) (lf 9445859000902036996286)) (node (node (lf 1826967) (lf 109960827043856) (lf 1826967) (lf 1826967)) (node (lf 8486466154191170060422) (lf 105012487356424) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040960235) (lf 127554489745446) (lf 16040960235) (lf 16040960235)) (lf 3391803))) (node (node (node (lf 4630585349) (lf 3539313) (lf 4630585349) (lf 4630585349)) (node (lf 96218744414351) (lf 8264961094718503436332) (lf 96218744414351) (lf 96218744414351)) (node (lf 1089990970752647314) (lf 778328) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577880243) (lf 891813887195267128) (lf 16577880243) (lf 16577880243))) (node (node (lf 7600842263877932630150) (lf 927848737299611694) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 135802102669479) (lf 8265042163909842763828) (lf 135802102669479) (lf 135802102669479)) (node (lf 8191345281055680184474) (lf 127550328922200) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 2072701)) (node (node (lf 3959660571) (lf 688163) (lf 3959660571) (lf 3959660571)) (node (lf 70922862567457) (lf 1135012667535818816) (lf 70922862567457) (lf 70922862567457)) (node (lf 1990819) (lf 1044942872669356044) (lf 1990819) (lf 1990819)) (lf 17248821441)) (node (node (lf 12953329809) (lf 8264916049926136627228) (lf 12953329809) (lf 12953329809)) (node (lf 13490512009) (lf 81370235961356) (lf 13490512009) (lf 13490512009)) (node (lf 13429788193594314407980) (lf 120958225186866) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3342661))) (node (node (node (lf 11208351879) (lf 3506559) (lf 11208351879) (lf 11208351879)) (node (lf 131954281660588) (lf 900814489111822380) (lf 131954281660588) (lf 131954281660588)) (node (lf 48933972254741) (lf 882798991828877354) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104664576181) (lf 1098993765584617532) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10403094675) (lf 1080971125033140276) (lf 10403094675) (lf 10403094675)) (node (lf 12953526453) (lf 9298122882434240004148) (lf 12953526453) (lf 12953526453)) (node (lf 12839366271999406669852) (lf 9127297032) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 139104664527069)) (node (node (lf 51131384569877) (lf 117660831105108) (lf 51131384569877) (lf 51131384569877)) (node (lf 1728707) (lf 8043744296414825070664) (lf 1728707) (lf 1728707)) (node (lf 1099008067021611204) (lf 9932832788) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3440913)) (node (node (lf 1035927981531652258) (lf 7084369465202851627036) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 129206509461643) (lf 14965997580) (lf 129206509461643) (lf 129206509461643)) (node (lf 1957999) (lf 13556596796) (lf 1957999) (lf 1957999)) (lf 3457359))) (node (node (node (lf 1138699) (lf 837759151358033948) (lf 1138699) (lf 1138699)) (node (lf 6863008549520194945170) (lf 9298122878036193493036) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 999917328870719638) (lf 1004413780731969604) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577781975) (lf 1098986069003272260) (lf 16577781975) (lf 16577781975))) (node (node (lf 10537312403) (lf 864793393975787578) (lf 10537312403) (lf 10537312403)) (node (lf 1126004372998078618) (lf 864793388674187322) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1843423) (lf 1044909887320457224) (lf 1843423) (lf 1843423)) (lf 115457138689183988937637950)) (node (node (lf 221199) (lf 8855139796094808195088) (lf 221199) (lf 221199)) (node (lf 98531217821735768226848834) (lf 123159932829786) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7584161895) (lf 8117513229723985657876) (lf 7584161895) (lf 7584161895)) (lf 3162411)) (node (node (lf 96218878664843) (lf 9298023790048298139676) (lf 96218878664843) (lf 96218878664843)) (node (lf 8781650092016033906830) (lf 122605479329812) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8855513644349823500462) (lf 134153707094086) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3359067)))) (node (node (node (node (lf 1204359) (lf 3178861) (lf 1204359) (lf 1204359)) (node (lf 1433647) (lf 6862999537914772619308) (lf 1433647) (lf 1433647)) (node (lf 50033618214931) (lf 13154115652) (lf 50033618214931) (lf 50033618214931)) (node (lf 2105585) (lf 945847186716327974) (lf 2105585) (lf 2105585))) (node (node (lf 3154255887) (lf 864785697394393132) (lf 3154255887) (lf 3154255887)) (node (lf 134702591025301) (lf 8264979113515059462196) (lf 134702591025301) (lf 134702591025301)) (node (lf 104576584825608357357895706) (lf 990902975072010314) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 8255266907)) (node (node (lf 12416376969) (lf 1008911880586788928) (lf 12416376969) (lf 12416376969)) (node (lf 68723570810925) (lf 8265042170506912530496) (lf 68723570810925) (lf 68723570810925)) (node (lf 1925349) (lf 12348489740) (lf 1925349) (lf 1925349)) (lf 8657969249)) (node (node (lf 4362346525) (lf 123154966773776) (lf 4362346525) (lf 4362346525)) (node (lf 57729259987013) (lf 9127583752) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040943819) (lf 11408998442) (lf 16040943819) (lf 16040943819)) (lf 3375425))) (node (node (node (lf 10000343173) (lf 3309941) (lf 10000343173) (lf 10000343173)) (node (lf 8781505959233624260750) (lf 102266124582956) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327403610195) (lf 14967079004) (lf 64327403610195) (lf 64327403610195)) (node (lf 9224480056519836713138) (lf 1044936275599753272) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1224996691971784712) (lf 837768497676632116) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 9076653869361651826838) (lf 119858847760436) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810525) (lf 1062970465587028060) (lf 1810525) (lf 1810525)) (lf 68727329235005)) (node (node (lf 10537361547) (lf 14362894422) (lf 10537361547) (lf 10537361547)) (node (lf 11806492703664705601568) (lf 13422461000) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7315726437) (lf 115454627168268) (lf 7315726437) (lf 7315726437)) (lf 3219847)) (node (node (lf 352291) (lf 95667980976156) (lf 352291) (lf 352291)) (node (lf 128106595131529) (lf 1826828) (lf 128106595131529) (lf 128106595131529)) (node (lf 132507057873069) (lf 12348522552) (lf 132507057873069) (lf 132507057873069)) (lf 3260743))) (node (node (node (lf 13356032135) (lf 864780748316999696) (lf 13356032135) (lf 13356032135)) (node (lf 131954281644176) (lf 113261241024556) (lf 131954281644176) (lf 131954281644176)) (node (lf 64327672045589) (lf 1044928579018416170) (lf 64327672045589) (lf 64327672045589)) (node (lf 139104664461493) (lf 134148203937852) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14161207443) (lf 864791194952532022) (lf 14161207443) (lf 14161207443)) (node (lf 1531963) (lf 7379562420672666271798) (lf 1531963) (lf 1531963)) (node (lf 139103053766813) (lf 115457848393736) (lf 139103053766813) (lf 139103053766813)) (lf 1153060609606910172)) (node (node (lf 85837127663781805736280076) (lf 981902379597906006) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11953940559313576148996) (lf 119860592590926) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 6912794663) (lf 945837291111677972) (lf 6912794663) (lf 6912794663)) (lf 3293461)) (node (node (lf 3825524745) (lf 102265050841116) (lf 3825524745) (lf 3825524745)) (node (lf 1053962173196812426) (lf 765693306889125908) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7584210991) (lf 15570108476) (lf 7584210991) (lf 7584210991)) (lf 3195219))) (node (node (node (lf 5033517067) (lf 10940022812) (lf 5033517067) (lf 5033517067)) (node (lf 8929061901273685835922) (lf 98967723868206) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53332287348821) (lf 122608700555332) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577896633) (lf 1062958370959065158) (lf 16577896633) (lf 16577896633))) (node (node (lf 12147925125) (lf 107214866645050) (lf 12147925125) (lf 12147925125)) (node (lf 35738222026797) (lf 900822185693216826) (lf 35738222026797) (lf 35738222026797)) (node (lf 1843297) (lf 8707745983091911983112) (lf 1843297) (lf 1843297)) (lf 2105567)) (node (node (lf 86441664369572614215221262) (lf 7084360451406527102992) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 98531217821735768159698950) (lf 138554572243056) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175145191) (lf 1062930883168370708) (lf 16175145191) (lf 16175145191)) (lf 3359023)) (node (node (lf 129204227498123) (lf 113260167282716) (lf 129204227498123) (lf 129204227498123)) (node (lf 16175079631) (lf 1062930883168428052) (lf 16175079631) (lf 16175079631)) (node (lf 1657386792662171752) (lf 120960372670546) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3178845))))) (node (node (node (node (node (lf 155653) (lf 3408225) (lf 155653) (lf 155653)) (node (lf 8633859947400709554314) (lf 131951865233436) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16174882961) (lf 12819185706) (lf 16174882961) (lf 16174882961)) (node (lf 16175194349) (lf 15838576728) (lf 16175194349) (lf 16175194349))) (node (node (lf 13624500363) (lf 981874339434151964) (lf 13624500363) (lf 13624500363)) (node (lf 33538661834773) (lf 109962840309806) (lf 33538661834773) (lf 33538661834773)) (node (lf 12691792317210438565960) (lf 1099000917779185732) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 17248886969) (lf 1044956066809086040) (lf 17248886969) (lf 17248886969))) (node (node (lf 1237139) (lf 1135009371618508858) (lf 1237139) (lf 1237139)) (node (lf 68723570860085) (lf 123157785346106) (lf 68723570860085) (lf 68723570860085)) (node (lf 12987084341976450662432) (lf 9002902895471056437256) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 2056383)) (node (node (lf 1826977) (lf 9297969740255699828752) (lf 1826977) (lf 1826977)) (node (lf 118210990497927) (lf 1008926169741606996) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638241481) (lf 101166210285606) (lf 15638241481) (lf 15638241481)) (lf 3326259))) (node (node (node (lf 1597579) (lf 3285391) (lf 1597579) (lf 1597579)) (node (lf 11142328850567594819598) (lf 7896017206044386557996) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 133605361377491) (lf 13557555274) (lf 133605361377491) (lf 133605361377491)) (node (lf 8255332403) (lf 990893079265771576) (lf 8255332403) (lf 8255332403))) (node (node (lf 11745239183) (lf 927836092177694764) (lf 11745239183) (lf 11745239183)) (node (lf 1499191) (lf 7896071253637961613364) (lf 1499191) (lf 1499191)) (node (lf 121510733373595) (lf 122609640079442) (lf 121510733373595) (lf 121510733373595)) (lf 16980598971)) (node (node (lf 828750302433935496) (lf 109964249694280) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 516151) (lf 119859653066816) (lf 516151) (lf 516151)) (node (lf 1990887) (lf 15570108428) (lf 1990887) (lf 1990887)) (lf 17249050849)) (node (node (lf 1319069) (lf 6862963500321660567580) (lf 1319069) (lf 1319069)) (node (lf 57730333745221) (lf 891787499385962504) (lf 57730333745221) (lf 57730333745221)) (node (lf 9224444023324234301610) (lf 129753781469226) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3522881))) (node (node (node (lf 2617319431) (lf 3219847) (lf 2617319431) (lf 2617319431)) (node (lf 16174817455) (lf 105564659515436) (lf 16174817455) (lf 16174817455)) (node (lf 64327135158341) (lf 15838576735) (lf 64327135158341) (lf 64327135158341)) (node (lf 13724936101522781798484) (lf 1044942872669356092) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1319057) (lf 12080144436) (lf 1319057) (lf 1319057)) (node (lf 4362543159) (lf 7896134304032744914996) (lf 4362543159) (lf 4362543159)) (node (lf 51133398294557) (lf 74772696367112) (lf 51133398294557) (lf 51133398294557)) (lf 114852675792889672121417788)) (node (node (lf 12550627467) (lf 16107462768) (lf 12550627467) (lf 12550627467)) (node (lf 565315) (lf 138551887888456) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 91269397528596) (lf 7852564549) (lf 7852564549)) (lf 3326211)) (node (node (lf 1368103) (lf 7600869292068403839004) (lf 1368103) (lf 1368103)) (node (lf 12175328519692063694914) (lf 107758515421196) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 139104127590573) (lf 12348751928) (lf 139104127590573) (lf 139104127590573)) (lf 3195211))) (node (node (node (lf 9740205138888510980100) (lf 1008913528579162128) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 92487031301390908245950482) (lf 131952938975276) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 103366625961301253300994070) (lf 111057050353724) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986667575) (lf 8560199085085080240196) (lf 7986667575) (lf 7986667575))) (node (node (lf 1220629) (lf 981884785264377910) (lf 1220629) (lf 1220629)) (node (lf 94905178124558541550600218) (lf 8265042165009354391606) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1135030266232520860) (lf 134149546344456) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 1056863)) (node (node (lf 990879889489084564) (lf 1080987066810892384) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 109964384813188) (lf 15033172052) (lf 109964384813188) (lf 109964384813188)) (node (lf 16040911047) (lf 882786896731209748) (lf 16040911047) (lf 16040911047)) (lf 3359007)) (node (node (lf 1333122668064718856) (lf 9297996768450533867548) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 12322920488879339913230) (lf 891794096455729172) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16175194319) (lf 13154058308) (lf 16175194319) (lf 16175194319)) (lf 3359063)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 33538124898317) (lf 9298167905236374257692) (lf 33538124898317) (lf 33538124898317)) (node (lf 131955221397648) (lf 14966734898) (lf 131955221397648) (lf 131955221397648)) (node (lf 16175177961) (lf 129757942218856) (lf 16175177961) (lf 16175177961))) (node (node (lf 24740957921293) (lf 1134996726765027356) (lf 24740957921293) (lf 24740957921293)) (node (lf 64325524332597) (lf 100067638165556) (lf 64325524332597) (lf 64325524332597)) (node (lf 1549291054346960968) (lf 990900776048754758) (lf 1549291054346960968) (lf 1549291054346960968)) (lf 135256306679992)) (node (node (lf 12282159251) (lf 12886237248) (lf 12282159251) (lf 12282159251)) (node (lf 35738221977645) (lf 1135009369000935482) (lf 35738221977645) (lf 35738221977645)) (node (lf 843877) (lf 1062924286098604040) (lf 843877) (lf 843877)) (lf 1958111)) (node (node (lf 1826971) (lf 105562780467216) (lf 1826971) (lf 1826971)) (node (lf 8486466157489772093634) (lf 1135039055815114836) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7315742795) (lf 115459861659686) (lf 7315742795) (lf 7315742795)) (lf 3473719))) (node (node (node (lf 1089541) (lf 3457393) (lf 1089541) (lf 1089541)) (node (lf 11745419407) (lf 7379517379178834346028) (lf 11745419407) (lf 11745419407)) (node (lf 1089990970954113218) (lf 14093639762) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16443662547) (lf 8117450199120411656248) (lf 16443662547) (lf 16443662547))) (node (node (lf 11745222791) (lf 1135014320024813612) (lf 11745222791) (lf 11745222791)) (node (lf 101717107957911) (lf 900818887158333492) (lf 101717107957911) (lf 101717107957911)) (node (lf 138003407855771) (lf 1099000918718709842) (lf 138003407855771) (lf 138003407855771)) (lf 16846250171)) (node (node (lf 101165808402568) (lf 1135017070347386952) (lf 101165808402568) (lf 101165808402568)) (node (lf 1564855) (lf 963875879145603136) (lf 1564855) (lf 1564855)) (node (lf 1925315) (lf 5906071564) (lf 1925315) (lf 1925315)) (lf 2105537)) (node (node (lf 1319057) (lf 774704903452196892) (lf 1319057) (lf 1319057)) (node (lf 12101532535098123534344) (lf 1044940126038065160) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 68727060930605) (lf 108863597101106) (lf 68727060930605) (lf 68727060930605)) (lf 3227973))) (node (node (node (lf 10134560903) (lf 3539325) (lf 10134560903) (lf 10134560903)) (node (lf 16174653585) (lf 9298023798844391161900) (lf 16174653585) (lf 16174653585)) (node (lf 64327672078421) (lf 16376389748) (lf 64327672078421) (lf 64327672078421)) (node (lf 13724936101521842143284) (lf 115454627168316) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 5570256915) (lf 1008905283517022260) (lf 5570256915) (lf 5570256915)) (node (lf 12953526455) (lf 1080962874132299828) (lf 12953526455) (lf 12953526455)) (node (lf 68725987057693) (lf 93467615510536) (lf 68725987057693) (lf 68725987057693)) (lf 141304224719085)) (node (node (lf 1286173) (lf 963883583041880142) (lf 1286173) (lf 1286173)) (node (lf 1614019) (lf 981894675970031688) (lf 1614019) (lf 1614019)) (node (lf 16443613413) (lf 107762072190996) (lf 16443613413) (lf 16443613413)) (lf 3326221)) (node (node (lf 127005875364007) (lf 8264952078723155656732) (lf 127005875364007) (lf 127005875364007)) (node (lf 99740291233317385788735498) (lf 115455096930316) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1135039063399415980) (lf 134152767569976) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3342667))) (node (node (node (lf 13490004101) (lf 810737553593761820) (lf 13490004101) (lf 13490004101)) (node (lf 133602945179827) (lf 1008900880974118956) (lf 133602945179827) (lf 133602945179827)) (node (lf 135804116164759) (lf 891820484734795844) (lf 135804116164759) (lf 135804116164759)) (node (lf 2023607) (lf 990899676335767620) (lf 2023607) (lf 2023607))) (node (node (lf 10182981059645083369476) (lf 1080971125167358006) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 138001260044443) (lf 1135007169977679926) (lf 138001260044443) (lf 138001260044443)) (node (lf 778331) (lf 891787497708158984) (lf 778331) (lf 778331)) (lf 974959)) (node (node (lf 270351) (lf 7084252365015470014480) (lf 270351) (lf 270351)) (node (lf 1630279) (lf 123159664394326) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 891794095985967124) (lf 15503777959) (lf 15503777959)) (lf 3375401)) (node (node (lf 90068884478223274941366282) (lf 7896071240443822080028) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040714439) (lf 945837291984273428) (lf 16040714439) (lf 16040714439)) (node (lf 16040911055) (lf 13288276038) (lf 16040911055) (lf 16040911055)) (lf 3211609)))) (node (node (node (node (lf 1335429) (lf 3342691) (lf 1335429) (lf 1335429)) (node (lf 1351112876580225036) (lf 783720898799976492) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 1728595) (lf 778300) (lf 1728595) (lf 1728595)) (node (lf 1974509) (lf 801731997163995174) (lf 1974509) (lf 1974509))) (node (node (lf 9887652997286160605188) (lf 878301994438541356) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 101716973740181) (lf 102266661453876) (lf 101716973740181) (lf 101716973740181)) (node (lf 51133398212635) (lf 945866978798223434) (lf 51133398212635) (lf 51133398212635)) (lf 8389615731)) (node (node (lf 14429905047) (lf 105564055699520) (lf 14429905047) (lf 14429905047)) (node (lf 68723839311917) (lf 900825484228100160) (lf 68723839311917) (lf 68723839311917)) (node (lf 942187) (lf 1062930883167813644) (lf 942187) (lf 942187)) (lf 8658067569)) (node (node (lf 1564815) (lf 900799095949033488) (lf 1564815) (lf 1564815)) (node (lf 8486466157489704943750) (lf 74773166129160) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846266603) (lf 129753513033766) (lf 16846266603) (lf 16846266603)) (lf 3440955))) (node (node (node (lf 1409392645) (lf 3178869) (lf 1409392645) (lf 1409392645)) (node (lf 131403384971431) (lf 9297978762848117375020) (lf 131403384971431) (lf 131403384971431)) (node (lf 8929206034056095482002) (lf 1826904) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846315731) (lf 8560181064089500958776) (lf 16846315731) (lf 16846315731))) (node (node (lf 1187857) (lf 1008913530592428078) (lf 1187857) (lf 1187857)) (node (lf 7010591510958326464662) (lf 9298059832039456702516) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029675162) (lf 129749620613208) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 68727732084845)) (node (node (lf 6107144219) (lf 1335380) (lf 6107144219) (lf 6107144219)) (node (lf 11806208975238779568160) (lf 8265123235300205346880) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1597603) (lf 1062957271447273484) (lf 1597603) (lf 1597603)) (lf 3162371)) (node (node (lf 15100813457) (lf 9297933718055750565916) (lf 15100813457) (lf 15100813457)) (node (lf 128106595147913) (lf 122605478772748) (lf 128106595147913) (lf 128106595147913)) (node (lf 13429788191944845590572) (lf 127555295051826) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3162439))) (node (node (node (lf 13355835527) (lf 734172510832263184) (lf 13355835527) (lf 13355835527)) (node (lf 131953073684624) (lf 7896107278036934131756) (lf 131953073684624) (lf 131953073684624)) (node (lf 64327403610133) (lf 891806191083634730) (lf 64327403610133) (lf 64327403610133)) (node (lf 16980549861) (lf 120952453791804) (lf 16980549861) (lf 16980549861))) (node (node (lf 12013707411) (lf 1135014320561684532) (lf 12013707411) (lf 12013707411)) (node (lf 12953526453) (lf 8265123228703135580212) (lf 12953526453) (lf 12953526453)) (node (lf 105181121531399715726983196) (lf 107761266884616) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (lf 9445872513900345131228)) (node (node (lf 51131384569869) (lf 119857706909780) (lf 51131384569869) (lf 51131384569869)) (node (lf 1613893) (lf 8265105225299742343240) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 127553281785876) (lf 1892455) (lf 1892455)) (lf 3457297)) (node (node (lf 1035923583015338118) (lf 100066027552796) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1053962173398212802) (lf 127550328922124) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7584211051) (lf 14093533244) (lf 7584211051) (lf 7584211051)) (lf 3490127))) (node (node (node (lf 1812045835) (lf 878304192388087836) (lf 1812045835) (lf 1812045835)) (node (lf 8929061901273753084066) (lf 9298140892434703007788) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1108007568553951382) (lf 945863680263340100) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577781943) (lf 9003002007648207601732) (lf 16577781943) (lf 16577781943))) (node (node (lf 12147925139) (lf 900827140340645946) (lf 12147925139) (lf 12147925139)) (node (lf 1126004372998013082) (lf 8265006138411358617658) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1827035) (lf 7305793433487435923464) (lf 1827035) (lf 1827035)) (lf 2105595)) (node (node (lf 778267) (lf 6641602564839673528336) (lf 778267) (lf 778267)) (node (lf 98530627489893313900199942) (lf 138553095848026) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7584161893) (lf 9002956945263654748180) (lf 7584161893) (lf 7584161893)) (lf 3309867)) (node (node (lf 129204361732267) (lf 109961632350236) (lf 129204361732267) (lf 129204361732267)) (node (lf 15101190345) (lf 990873288258060308) (lf 15101190345) (lf 15101190345)) (node (lf 1974385) (lf 13556711498) (lf 1974385) (lf 1974385)) (lf 3391835)))) (node (node (node (node (lf 1335431) (lf 3244397) (lf 1335431) (lf 1335431)) (node (lf 25841409253391) (lf 7084360466799689891884) (lf 25841409253391) (lf 25841409253391)) (node (lf 102158438020456222141603906) (lf 14966882372) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1990771) (lf 91265371176998) (lf 1990771) (lf 1990771))) (node (node (lf 5301739535) (lf 11543085091) (lf 5301739535) (lf 5301739535)) (node (lf 101167217918100) (lf 9297996781644673400884) (lf 101167217918100) (lf 101167217918100)) (node (lf 121510733439179) (lf 1004423676739420234) (lf 121510733439179) (lf 121510733439179)) (lf 8255135803)) (node (node (lf 10805747849) (lf 1080969474624847936) (lf 10805747849) (lf 10805747849)) (node (lf 68723570810909) (lf 9298059838636526469184) (lf 68723570810909) (lf 68723570810909)) (node (lf 1990885) (lf 491532) (lf 1990885) (lf 1990885)) (lf 8657969217)) (node (node (lf 6509830173) (lf 8265105194513416765456) (lf 6509830173) (lf 6509830173)) (node (lf 40136939708425) (lf 14966390792) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943787) (lf 107763548586026) (lf 16040943787) (lf 16040943787)) (lf 3408193))) (node (node (node (lf 13221568645) (lf 3342709) (lf 13221568645) (lf 13221568645)) (node (lf 12953444525) (lf 837764094328520748) (lf 12953444525) (lf 12953444525)) (node (lf 48933972369429) (lf 15570821224) (lf 48933972369429) (lf 48933972369429)) (node (lf 2007157) (lf 891820483057057852) (lf 2007157) (lf 2007157))) (node (node (lf 1224996691971768328) (lf 878304193998700596) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 9076653868811560468630) (lf 123157382692916) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555817045) (lf 1099000919389798492) (lf 53332555817045) (lf 53332555817045)) (lf 68726792364093)) (node (node (lf 12550643867) (lf 14631067738) (lf 12550643867) (lf 12550643867)) (node (lf 11806492703664705568800) (lf 117661166649416) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7852597349) (lf 1098993765584617484) (lf 7852597349) (lf 7852597349)) (lf 3227907)) (node (node (lf 417827) (lf 6862999529118679597084) (lf 417827) (lf 417827)) (node (lf 15638012041) (lf 122606686879756) (lf 15638012041) (lf 15638012041)) (node (lf 139104127639725) (lf 107764488110136) (lf 139104127639725) (lf 139104127639725)) (lf 3293511))) (node (node (node (lf 7305658333200028598407) (lf 10939924496) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1466419) (lf 11543412780) (lf 1466419) (lf 1466419)) (node (lf 64327135043605) (lf 122607492595762) (lf 64327135043605) (lf 64327135043605)) (node (lf 1135041812513980596) (lf 1044956066809086012) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 12013756563) (lf 900827140072210486) (lf 12013756563) (lf 12013756563)) (node (lf 67624059232307) (lf 105565330604086) (lf 67624059232307) (lf 67624059232307)) (node (lf 139103322218653) (lf 9127526408) (lf 139103322218653) (lf 139103322218653)) (lf 1139548161054703836)) (node (node (lf 121506572230805) (lf 1008923975214694486) (lf 121506572230805) (lf 121506572230805)) (node (lf 97926681115941660810297348) (lf 123159127523406) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040927463) (lf 81369766526996) (lf 16040927463) (lf 16040927463)) (lf 3326229)) (node (node (lf 7046897703) (lf 837755298235498524) (lf 7046897703) (lf 7046897703)) (node (lf 8634058124478159274122) (lf 1004396185324437524) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449927727) (lf 15838576700) (lf 7449927727) (lf 7449927727)) (lf 3227987))) (node (node (node (lf 11476787339) (lf 13087506460) (lf 11476787339) (lf 11476787339)) (node (lf 1482805) (lf 810743596075876398) (lf 1482805) (lf 1482805)) (node (lf 48934106603593) (lf 990899676537126980) (lf 48934106603593) (lf 48934106603593)) (node (lf 16577798329) (lf 990907372917162066) (lf 16577798329) (lf 16577798329))) (node (node (lf 810733704834072708) (lf 963877535123947578) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 35738222026781) (lf 9298059835337991585850) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332555800609) (lf 7453376393276635529224) (lf 53332555800609) (lf 53332555800609)) (lf 2105535)) (node (node (lf 1319067) (lf 98965710602256) (lf 1319067) (lf 1319067)) (node (lf 118211393167559) (lf 1008919572671791182) (lf 118211393167559) (lf 118211393167559)) (node (lf 132506789404873) (lf 1098959680724205588) (lf 132506789404873) (lf 132506789404873)) (lf 3440943)) (node (node (lf 102816082649227) (lf 10469670940) (lf 102816082649227) (lf 102816082649227)) (node (lf 15101190289) (lf 1099000914557960212) (lf 15101190289) (lf 15101190289)) (node (lf 1657395039200723052) (lf 127557442535506) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3244381))))) (node (node (node (node (node (lf 90119) (lf 3440993) (lf 90119) (lf 90119)) (node (lf 8633913990596238000266) (lf 138548935098396) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 16175079569) (lf 11409285162) (lf 16175079569) (lf 16175079569)) (node (lf 16175194349) (lf 16375513176) (lf 16175194349) (lf 16175194349))) (node (node (lf 909820593553129611) (lf 1008895937198424092) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 64325524299827) (lf 8265042160611307880494) (lf 64325524299827) (lf 64325524299827)) (node (lf 1549291054346977364) (lf 909835982755938374) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 140753999134952) (lf 1098999263142838360) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 1237127) (lf 1135014320964337722) (lf 1237127) (lf 1237127)) (node (lf 33539064438813) (lf 131953878499386) (lf 33539064438813) (lf 33539064438813)) (node (lf 17248821469) (lf 8560199052099731406856) (lf 17248821469) (lf 17248821469)) (lf 2023663)) (node (node (lf 1269911) (lf 8264961079325340647440) (lf 1269911) (lf 1269911)) (node (lf 127007083520135) (lf 1080983764853276756) (lf 127007083520135) (lf 127007083520135)) (node (lf 16175145161) (lf 11140562982) (lf 16175145161) (lf 16175145161)) (lf 3424565))) (node (node (node (lf 1335443) (lf 3375473) (lf 1335443) (lf 1335443)) (node (lf 11745452199) (lf 8264952087519248678956) (lf 11745452199) (lf 11745452199)) (node (lf 120410953375891) (lf 13556768842) (lf 120410953375891) (lf 120410953375891)) (node (lf 7718199347) (lf 7305793459875714990136) (lf 7718199347) (lf 7718199347))) (node (node (lf 13892722831) (lf 107213927120940) (lf 13892722831) (lf 13892722831)) (node (lf 93696104730989123407855638) (lf 8265006135112823734324) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003542139035) (lf 1004423677276291154) (lf 138003542139035) (lf 138003542139035)) (lf 16846315739)) (node (node (lf 87970997764232) (lf 981894683016511560) (lf 87970997764232) (lf 87970997764232)) (node (lf 516143) (lf 123158187999296) (lf 516143) (lf 516143)) (node (lf 1892547) (lf 15838576652) (lf 1892547) (lf 1892547)) (lf 17249050817)) (node (node (lf 10805813393) (lf 7084324429206577840156) (lf 10805813393) (lf 10805813393)) (node (lf 48933166948361) (lf 909801897895477256) (lf 48933166948361) (lf 48933166948361)) (node (lf 1941613) (lf 101167015591986) (lf 1941613) (lf 1941613)) (lf 3547567))) (node (node (node (lf 4764803079) (lf 3391869) (lf 4764803079) (lf 4764803079)) (node (lf 16174669969) (lf 864785692092792876) (lf 16174669969) (lf 16174669969)) (node (lf 46734814781461) (lf 15839518828) (lf 46734814781461) (lf 46734814781461)) (node (lf 13724936101522781667380) (lf 1098986069003108412) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 1204243) (lf 13087703092) (lf 1204243) (lf 1204243)) (node (lf 4362543157) (lf 963869282075836468) (lf 4362543157) (lf 4362543157)) (node (lf 68725718605853) (lf 1044909887320064008) (lf 68725718605853) (lf 68725718605853)) (lf 139105067245805)) (node (node (lf 14698111115) (lf 16107724912) (lf 14698111115) (lf 14698111115)) (node (lf 581699) (lf 927851480038883400) (lf 581699) (lf 581699)) (node (lf 15906709733) (lf 97866467393556) (lf 15906709733) (lf 15906709733)) (lf 3211529)) (node (node (lf 3691372583) (lf 810733700471226396) (lf 3691372583) (lf 3691372583)) (node (lf 12175256455500754599946) (lf 108858027065356) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1135039063399416036) (lf 120958627840056) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3244363))) (node (node (node (lf 9731907719) (lf 1080971122617221136) (lf 9731907719) (lf 9731907719)) (node (lf 92487031319405306755432466) (lf 138550008840236) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 103367511432038939215151126) (lf 6376063036) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023667) (lf 945863679793578052) (lf 2023667) (lf 2023667))) (node (node (lf 46732801187861) (lf 1008906383028650038) (lf 46732801187861) (lf 46732801187861)) (node (lf 102816351084699) (lf 12214501430) (lf 102816351084699) (lf 102816351084699)) (node (lf 138553297944732) (lf 7231952413996934955016) (lf 138553297944732) (lf 138553297944732)) (lf 1007735)) (node (node (lf 120957017759898) (lf 1080987068958376032) (lf 120957017759898) (lf 120957017759898)) (node (lf 1026930679425286276) (lf 16107044948) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040911015) (lf 8117450179329202356244) (lf 16040911015) (lf 16040911015)) (lf 3473695)) (node (node (lf 162734700691464) (lf 7379562406379015110684) (lf 162734700691464) (lf 162734700691464)) (node (lf 13893198023) (lf 1004411578487455764) (lf 13893198023) (lf 13893198023)) (node (lf 16175194287) (lf 127556503011396) (lf 16175194287) (lf 16175194287)) (lf 3408215)))) (node (node (node (node (lf 1106053) (lf 3539297) (lf 1106053) (lf 1106053)) (node (lf 59927477723179) (lf 9298239962830412316700) (lf 59927477723179) (lf 59927477723179)) (node (lf 131956429406352) (lf 12819300408) (lf 131956429406352) (lf 131956429406352)) (node (lf 16175177961) (lf 134155988795496) (lf 16175177961) (lf 16175177961))) (node (node (lf 9887652990688889487364) (lf 810742501865848876) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 64325255864341) (lf 819754093865517108) (lf 64325255864341) (lf 64325255864341)) (node (lf 1794139) (lf 1004423676470984774) (lf 1794139) (lf 1794139)) (lf 140753999036600)) (node (node (lf 14429642899) (lf 12885450816) (lf 14429642899) (lf 14429642899)) (node (lf 35738221977629) (lf 9298167921729048674362) (lf 35738221977629) (lf 35738221977629)) (node (lf 876645) (lf 9932275724) (lf 876645) (lf 876645)) (lf 1958079)) (node (node (lf 1237135) (lf 8265006115321614434320) (lf 1237135) (lf 1237135)) (node (lf 7896134315035445444742) (lf 8265123247394833252438) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7315742763) (lf 11140792358) (lf 7315742763) (lf 7315742763)) (lf 3506487))) (node (node (node (lf 872488965) (lf 3482023) (lf 872488965) (lf 872488965)) (node (lf 16040452263) (lf 100067101294636) (lf 16040452263) (lf 16040452263)) (node (lf 981902380672499858) (lf 14966997074) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16443662515) (lf 8560172056890246201400) (lf 16443662515) (lf 16443662515))) (node (node (lf 13892706439) (lf 11678277678) (lf 13892706439) (lf 13892706439)) (node (lf 135802102669491) (lf 7896107282434980642868) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003407790235) (lf 120952655151192) (lf 138003407790235) (lf 138003407790235)) (lf 16846119099)) (node (node (lf 101165808386184) (lf 13825761358) (lf 101165808386184) (lf 101165808386184)) (node (lf 1564847) (lf 981890277923520576) (lf 1564847) (lf 1564847)) (node (lf 1925283) (lf 891820483057057804) (lf 1925283) (lf 1925283)) (lf 17248952545)) (node (node (lf 1581217) (lf 7895981168451274506268) (lf 1581217) (lf 1581217)) (node (lf 13490512069) (lf 1044909887320743944) (lf 13490512069) (lf 13490512069)) (node (lf 13429788193594314408036) (lf 111062620389426) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3260741))) (node (node (node (lf 11208302727) (lf 3359103) (lf 11208302727) (lf 11208302727)) (node (lf 16174817425) (lf 109962706092076) (lf 16174817425) (lf 16174817425)) (node (lf 51133264076821) (lf 91265841168422) (lf 51133264076821) (lf 51133264076821)) (node (lf 16980549875) (lf 990907372917112892) (lf 16980549875) (lf 16980549875))) (node (node (lf 5570453523) (lf 1008913530995081268) (lf 5570453523) (lf 5570453523)) (node (lf 12953526455) (lf 1135006070466052148) (lf 12953526455) (lf 12953526455)) (node (lf 68725718556701) (lf 97865662087176) (lf 68725718556701) (lf 68725718556701)) (lf 141304224719069)) (node (node (lf 33537050976269) (lf 1008919579315667022) (lf 33537050976269) (lf 33537050976269)) (node (lf 1630403) (lf 1008916274136907848) (lf 1630403) (lf 1630403)) (node (lf 15906676933) (lf 108861583835156) (lf 15906676933) (lf 15906676933)) (lf 3375377)) (node (node (lf 127005338427527) (lf 9297969746852769595420) (lf 127005338427527) (lf 127005338427527)) (node (lf 129207314800843) (lf 122609640030220) (lf 129207314800843) (lf 129207314800843)) (node (lf 1135037413930598572) (lf 13153894460) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3359055))) (node (node (node (lf 13490069641) (lf 878300893853155356) (lf 13490069641) (lf 13490069641)) (node (lf 102816619585683) (lf 1135001672419541036) (lf 102816619585683) (lf 102816619585683)) (node (lf 135804116066455) (lf 1004411581708681284) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880279) (lf 1044942872669519940) (lf 16577880279) (lf 16577880279))) (node (node (lf 83418980840616371454885892) (lf 1135007172595253302) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 855786745484361882) (lf 7379562422871689527354) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 778327) (lf 74772696760328) (lf 778327) (lf 778327)) (lf 909407)) (node (node (lf 778273) (lf 85771570872336) (lf 778273) (lf 778273)) (node (lf 47834058006599) (lf 131955757547606) (lf 47834058006599) (lf 47834058006599)) (node (lf 9076870068535266164902) (lf 8560181044298291658772) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3424553)) (node (node (lf 90068884532266470469812234) (lf 8043645193033766928412) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 13893165199) (lf 1004418175557320724) (lf 13893165199) (lf 13893165199)) (node (lf 16040911023) (lf 127556637229126) (lf 16040911023) (lf 16040911023)) (lf 3277145)))) (node (node (node (node (lf 1597573) (lf 3178857) (lf 1597573) (lf 1597573)) (node (lf 15906218155) (lf 8264925065921484406828) (lf 15906218155) (lf 15906218155)) (node (lf 50033618231379) (lf 1826876) (lf 50033618231379) (lf 50033618231379)) (node (lf 17248952553) (lf 828753594928267302) (lf 17248952553) (lf 17248952553))) (node (node (lf 1171471) (lf 837764099630121004) (lf 1171471) (lf 1171471)) (node (lf 134702591025331) (lf 837768492375031860) (lf 134702591025331) (lf 134702591025331)) (node (lf 104576584825608357357961290) (lf 1004418179181199434) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 8389615707)) (node (node (lf 10134659209) (lf 963875884313002048) (lf 10134659209) (lf 10134659209)) (node (lf 68723839311901) (lf 7896107289032050409536) (lf 68723839311901) (lf 68723839311901)) (node (lf 106994141370981130044981282) (lf 11140382732) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 8658067553)) (node (node (lf 8191210140627507527822) (lf 8265042144118633463824) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1646665) (lf 1004384089891045384) (lf 1646665) (lf 1646665)) (node (lf 15906726091) (lf 134151559610406) (lf 15906726091) (lf 15906726091)) (lf 3506491))) (node (node (node (lf 4630618117) (lf 3195253) (lf 4630618117) (lf 4630618117)) (node (lf 131403384971407) (lf 7084387488397454164012) (lf 131403384971407) (lf 131403384971407)) (node (lf 51133264076883) (lf 14765514844) (lf 51133264076883) (lf 51133264076883)) (node (lf 16846315699) (lf 8117513249515194957880) (lf 16846315699) (lf 16846315699))) (node (node (lf 1224988445433233416) (lf 819754099167117364) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 9076653869361651925158) (lf 113261777895476) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029609626) (lf 134155384815704) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 68727329366109)) (node (node (lf 6107389979) (lf 1597524) (lf 6107389979) (lf 6107389979)) (node (lf 11806492703664705601592) (lf 9298167925027583557696) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 8929278100447367282850) (lf 108857557303308) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3187075)) (node (node (lf 15101075617) (lf 6641611578635998052380) (lf 15101075617) (lf 15101075617)) (node (lf 15638012101) (lf 1564684) (lf 15638012101) (lf 15638012101)) (node (lf 13429788193594314358828) (lf 129754318340146) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3211591))) (node (node (node (lf 11208417415) (lf 878301992559493136) (lf 11208417415) (lf 11208417415)) (node (lf 1080969475363537040) (lf 8265042159511796252716) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 64327672045637) (lf 909820589593149482) (lf 64327672045637) (lf 64327672045637)) (node (lf 16980549813) (lf 127550328864828) (lf 16980549813) (lf 16980549813))) (node (node (lf 14161191059) (lf 837769597188259894) (lf 14161191059) (lf 14161191059)) (node (lf 1515701) (lf 9298167918430513791028) (lf 1515701) (lf 1515701)) (node (lf 139103322218715) (lf 108860778528776) (lf 139103322218715) (lf 139103322218715)) (lf 1153060609606975724)) (node (node (lf 85837127537679366701088780) (lf 123156241842260) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 55531042054213) (lf 13825114190) (lf 55531042054213) (lf 55531042054213)) (node (lf 7047274567) (lf 134150351650836) (lf 7047274567) (lf 7047274567)) (lf 3490065)) (node (node (lf 1035927981061849222) (lf 7084387479601361141788) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 981897982089117834) (lf 9932890132) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7584211047) (lf 720956) (lf 7584211047) (lf 7584211047)) (lf 3539279))) (node (node (node (lf 2885787659) (lf 864780749122306076) (lf 2885787659) (lf 2885787659)) (node (lf 8929043885775664726162) (lf 9298167914032467279916) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1108007568553853078) (lf 1004418178778546244) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16577650871) (lf 945864779305205830) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537312389) (lf 12483584058) (lf 10537312389) (lf 10537312389)) (node (lf 9224227823600260169882) (lf 9298023806540972556346) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827031) (lf 7453367386077380771848) (lf 1827031) (lf 1827031)) (lf 2105591)) (node (node (lf 188431) (lf 94567664025616) (lf 188431) (lf 188431)) (node (lf 98531217785703672605851654) (lf 131956428636256) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584161865) (lf 990873288056700948) (lf 7584161865) (lf 7584161865)) (lf 3326251)) (node (node (lf 102815948431499) (lf 8265042150715703230492) (lf 102815948431499) (lf 102815948431499)) (node (lf 16174932169) (lf 1004423673115541524) (lf 16174932169) (lf 16174932169)) (node (lf 70926084186217) (lf 134153975529546) (lf 70926084186217) (lf 70926084186217)) (lf 3490139)))) (node (node (node (node (lf 1597575) (lf 3260781) (lf 1597575) (lf 1597575)) (node (lf 61026049810471) (lf 7379508371979579588652) (lf 61026049810471) (lf 61026049810471)) (node (lf 102157552558725185994768402) (lf 13289119814) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7852679251) (lf 990883183661121574) (lf 7852679251) (lf 7852679251))) (node (node (lf 5301985295) (lf 11544059948) (lf 5301985295) (lf 5301985295)) (node (lf 134152768102578) (lf 7379562419573154644020) (lf 134152768102578) (lf 134152768102578)) (node (lf 138003542139091) (lf 1044946171204460618) (lf 138003542139091) (lf 138003542139091)) (lf 16980599027)) (node (node (lf 12416458901) (lf 1135012670153392192) (lf 12416458901) (lf 12416458901)) (node (lf 68723570745373) (lf 113262583201856) (lf 68723570745373) (lf 68723570745373)) (node (lf 1876163) (lf 13153894412) (lf 1876163) (lf 1876163)) (lf 8657838145)) (node (node (lf 4362346513) (lf 9298167898639304491024) (lf 4362346513) (lf 4362346513)) (node (lf 57730333745223) (lf 882810539452432392) (lf 57730333745223) (lf 57730333745223)) (node (lf 16846250187) (lf 108863060230186) (lf 16846250187) (lf 16846250187)) (lf 3440961))) (node (node (node (lf 13221666949) (lf 3252619) (lf 13221666949) (lf 13221666949)) (node (lf 11745468561) (lf 8264979109117012951084) (lf 11745468561) (lf 11745468561)) (node (lf 51132995625029) (lf 15570108511) (lf 51132995625029) (lf 51132995625029)) (node (lf 68727329415221) (lf 945863679390810172) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 9731956873) (lf 864790095440904244) (lf 9731956873) (lf 9731956873)) (node (lf 1515577) (lf 131953475846196) (lf 1515577) (lf 1515577)) (node (lf 68725987057755) (lf 1062977062656868447) (lf 68725987057755) (lf 68725987057755)) (lf 114852675792889672658419804)) (node (node (lf 14698127515) (lf 14631329882) (lf 14698127515) (lf 14698127515)) (node (lf 12953526433) (lf 119860189937736) (lf 12953526433) (lf 12953526433)) (node (lf 7047258181) (lf 120952453791756) (lf 7047258181) (lf 7047258181)) (lf 3285391)) (node (node (lf 1368227) (lf 7084360458003596869660) (lf 1368227) (lf 1368227)) (node (lf 1044945627757707400) (lf 93464864047116) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 139104396091621) (lf 108863999754296) (lf 139104396091621) (lf 139104396091621)) (lf 3342663))) (node (node (node (lf 1122313) (lf 13087408144) (lf 1122313) (lf 1122313)) (node (lf 32439284441139) (lf 117659287601196) (lf 32439284441139) (lf 32439284441139)) (node (lf 1761367) (lf 882806688410271800) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 1098999263142838332) (lf 2023543) (lf 2023543))) (node (node (lf 14161240211) (lf 12215148598) (lf 14161240211) (lf 14161240211)) (node (lf 67624059232299) (lf 864791189650931766) (lf 67624059232299) (lf 67624059232299)) (node (lf 138553499295962) (lf 120955406614536) (lf 138553499295962) (lf 138553499295962)) (lf 1153060609204256988)) (node (node (lf 121506840682645) (lf 1008923977362178134) (lf 121506840682645) (lf 121506840682645)) (node (lf 11953940565910645915652) (lf 138552290541646) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577798375) (lf 1098959680723976212) (lf 16577798375) (lf 16577798375)) (lf 3391773)) (node (node (lf 7046750217) (lf 7896044218846057807900) (lf 7046750217) (lf 7046750217)) (node (lf 1695823) (lf 122605479100436) (lf 1695823) (lf 1695823)) (node (lf 7449731119) (lf 16375513148) (lf 7449731119) (lf 7449731119)) (lf 3277139))) (node (node (node (lf 13624270987) (lf 89620667334684) (lf 13624270987) (lf 13624270987)) (node (lf 33538930286643) (lf 7379562416274619760686) (lf 33538930286643) (lf 33538930286643)) (node (lf 53332287348809) (lf 1004423676336767044) (lf 53332287348809) (lf 53332287348809)) (node (lf 17248985321) (lf 1044950569250914386) (lf 17248985321) (lf 17248985321))) (node (node (lf 1237015) (lf 1008908582051905594) (lf 1237015) (lf 1237015)) (node (lf 68723839311931) (lf 113262180548666) (lf 68723839311931) (lf 68723839311931)) (node (lf 12986944728738600517664) (lf 7748524298456525225992) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 2056439)) (node (node (lf 1319063) (lf 810727103401459728) (lf 1319063) (lf 1319063)) (node (lf 127007486189767) (lf 8043744299713359953998) (lf 127007486189767) (lf 127007486189767)) (node (lf 15638257865) (lf 9003001981259928535060) (lf 15638257865) (lf 15638257865)) (lf 3506479)) (node (node (lf 129205167055019) (lf 117658213859356) (lf 129205167055019) (lf 129205167055019)) (node (lf 16174932113) (lf 12819152934) (lf 16174932113) (lf 16174932113)) (node (lf 1657395039200723048) (lf 134154512400466) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3277149))))))
set_option maxRecDepth 524288 in
private def p28696 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9d213cc1c304f108260e08208872b0d3c1ca4391869e0e421c6c34f07190e3e1a7838e87b30d441ec43db86a20f6a219c353086511c627b847088e713dc239450b89e6142a25cc4f5097112d627a84b4896713d425944b789ea12da7dec34f1f813e5e1688fbc9f070d4c7c14f6b83823daa29ac5351f2d3b5627b8ed482d7070c0b54edf865a3b7a7ecc03f1d693f5e75381d70ac60efa7eac03906b91dbe420876e8f1721043c54fd3827a05827e8c64906ba3f3e3d8883a9f9b03247a84fcb80a602a40ea4fc9836204b27e3c5b90b7e14da7e2c1471d993f0e027805b077d08e63898239032d3f0602d856d072902a605680a900550d761a2835c9f7f149c00f81d49f7b0cb4336810905713eee275871f0a013ee67dc843b08aa11446b14fb785fa3eda7dccfb9089211146b24fb99ae21174733443186a610c27dbc4cb1f353e7e0858f9e9f6b066c17e8fb3826605627d8c19d101e05643b1c7a70ec53e6e0d18f9a9f5f04dc34e841709313eb635282f08a0b13ac2824369807a0da27d5c5e30bc214da7d4c32d02120ad27d3c4eb033a132c2804fa59ad639cc21e8e6a9ea30d1401c80ed1ea20d72218c63908613e8e09d81609f431c8c2e186d69f3f13dc339838308ed3e760d88128886303842184f9b89d61c7c2808f0306753e661a885a30a6d3e5e293801f03ad3e5627981b10e4a142a179c32b05e53e4e0be818702493e460d8850a9f1f163c03b851703da20543bbc7990eed3e360d2818702c93e2e06b84329f133e047c24f879f0e10fc21b8de49f0f37e42258de29f0b013c0eb4f8389ea13dc2164f818ad6159c3894f7f83e20bc2132c1bd04c93df60d281249ef70d4c06b84309ef31a941794ef58e463bd21a1c72706853dde1a984309d2f1c2c3848e969eeb042415d4f73837e158c0e94ec7865206bc1a1477b9d8e1dea7b8c09b04490bd619582f49edf0cac35282f49edb04f40b34f6b8b4602141034f6989ba104a7b3c5ef0bd614da7b2c46109110d661a283589cf30efc1f683949cdf264c4fa808d149d398673c8e6f074639827abc2111ead39e61d4839d1cf13d8e37f86f50d1d3d8608584749ebf0cac315862f05ed3af61a485911d7a07ba7aec0371eb13d6e0be8187024d07be0dd807b03dd3d662a1835e9eaf150c2c78345037601dc01b81ef0ee60d7a3d8c8010f613d560be818702591d6e400875a8c2f185c30487129ea7070c08380d903ae149413b4f518f661d763cc875c9e9f148c29286b09e9b146c28e86b09d4f15b47534f4b81ce05627a4c7050e02073c11d4f4786521ccc0db83429e8b1c9c36d4f43908e212441443398e320ce27a0c4eb0e36140a79fc5410d7216d279ecf110e421c4a79dc34f09f213dc1ca4f398cfa1a143894f37847601fc05883d89e6b01ec0f6478390861e0a799ca630b5a2de2798cdbd03b63622797cde90a8237aa097c5370c9e171a095c12b02fe04ba796c0e108690a9e19282a69e5700cc1ad80650e8f1d1c3d54eff86423bfa794c03306b53c9e1a7805501620e52792c13f02760f5a791c79b1e4321443bd415789d6140c0ab8f1f900a3c76424875e9e3706bc78cc10b02593c5e38d84eb0bb20f9478ac5ff1e273b1c3e74f118d421a7c29b41d5837e0752753c1bf1d4d3c3e19483429e1b05cc05c4f0b8bb617fa784c5db038e0892783c5470b2e172a782c4eb03463bfc2818f038f46202e406880a9e030c941628eff83460cf277ec325038e176c112817705513bee08481af059a04b277cc69d026e0b8a77bc32b0d5a3bd62f087129de713d419586af0e250d9e01f836682d718e4070827682d305a40be816a9de3156c02483789ddf06b40964747908a1d1a348c6a50e251a3634886f70d193bb639186d49dd71adc2da4ee98e6e1ea2773c58d0b613b960d281289dc70d6c2da8ee18f5a207641f881c9db71ae432547739db61dca76fc677022a0ae276ec0c300e11f0e3e18edb90861ea276cc019002201c276bc11d022e065a077c449019603ba76ac677022a11d2769c7c310861d22768c6790cfe1c4a766c6a3096916de1a88ecc8b6716dc28785b29d9f047c08c81969d9b168c04283d89d9714dc2f9862b0e25034606980d1032d1b7e27c85f107e50d961a683648dbb1b7437a86de9d3f070c14c8e9e8f7b20043de4ec98de617fc4278ec790a2209a3dac8430f851cde39b87b49d8b210c3b9436b8a9e0daa761c73b0f891f7e08581968e7f1cfc3ef47b78aae0dda39dc73b0f6d3b061a683689d7f0d341b54ebd87921d0c3ba4ebb8b6a3ae63e1884310353ade2a5834d076e0d9a75ac34d0aa20daa759c6190b111f2e06a80fc8e871d0c3e54eb181ae03f2757c0bd1d5b20243aac82f0ea917460878113005517362e8851b0b990436088810d00553aae083810500553aa604d80ba9d4f016c0eb433b86420cea752c07d04520822751c29501aa09da750c30115e53a7e06a862f04ed3a760bf818702cd3a6e0d2810902593a6637e86fb1d2f05740af81969d2706040c481669d230e6c1d483a51a010a0e7488e930506377a748ce91051a09fc6dc4e9586a6394c49b893f082e24ea141c2831b513a4e6dd8e919b9a0a1c6d34e8f80a6015c0cb4e8d8872112c6b94e8b868a114c1ac403180623a2c0178d0e9d173324018c031006a3302744c1a30671) (ReplayFast.packedGroup 6 0x56a3cbc7610f2d1d7e266875ea0f304d424c50778e9a1eca83ac7410ee941ce38286daa0e31ab40fc82f4a08f0cac823404d80760134015506f9cb6357422e8e40a0db00f41b2506b8ad20e4a834c1090251419e3fa8804a0cb3ff477f50638ec21e8a830c09d0171417e0f88f6ea06704cc819477b8bb63c243bd85fca0bb04e409d802aa0670c2c819505b8c5a3dea82cc8270bf93dd62bb80631ee9415e09e8f6ea0ab0db42b8805f077d414e1b683e4a0a31bdc37f86daa09f082410c504da06a3f02825c66f0e2541262ef83e2a08f1aa417990458c661c4a821c5df044541063d1880b0a0940fe01b8092a07b1ab417a503b8d46135c36d50398136176c7bf500f862e403a132c30b04c940de26687170a0540d640488250eaa200c790809b0bb63c2c42181df01753ca618b8f28a0671a6417247df89ee1f7a818c719205f0cec362902d902a1e72815c0f701e600aa814c1a31f1d3fae7f585fca04f3ab428250259e421d3a811c1f50b49043608682baa043027c1f24f29833613347c74f1f8d5e12e2331c19d011a3f0478f880902e61d5405c45c18b8214da2eec665020611a2132c69902660c8c2668717033a13ac40188050f223c7440a82e505c605640ad86c50d863ca403b858f0c4203242d8881b1d8a1e0c28b81ed04ca198c2ee8810a03f042415c4ff98bb23fe280ec33b1ffa02e23b1c7631099406e0c0818f024d40662b19017809e075280ac56303a9404e2a78362a0233ff419d500f8e320cea806c5d907c5402e03180baa01315b41c95007826a131c802c69709353c7e0ce8f1e8fe31d743f8500382921abc25b46018e0e11da2fdc6010dc617ea800c19b1fff1c7419d4ffd8eae1e8a7fdc71f06753c7e7e08f1f02b53e3e38f8f8e9ff302741f14ff78bb23fac2ff4ff5904a17fa7f9c6a3096d3fc62ec8fef86de0f927f6c7a510653fae7f085049fd301340384fe7826a1a5c20b84989fcb15dc2ec85fe9fc7140c7f0c80b10613f7e3e7874e9faf177c1124fd18ac63e127bac0bb1eea17fa7e5c73f0f5d3ebe0c7812c9f4b3f0475680ba9f1f0cec3d8c7a31016140a3b4c7b10ed11dde3bb876a809b012c02681969e1b3c340ad4eaf9d5e3f027c4c17b0de53dfe05c85fd1eeb1d644194f718a8a3f427acc37d08ed3d4e04e80ba9e6f07a41724f3581c218e413c4f2b801e006c07e4f298d8615043624239865e08e2782c1bb1f1d04be2a6812e9dc70d147714f01837e3f5a77ac32d1ee93bae0df8f8882af06740ab4ebd868a3caa745c3511e6d3a260df8fca90a73ee47d248518a823baa427c3211e0921262768fae908f1a8477a484580f63af2421c3271ee121061978f7e907f04247a9433986420ce241cc3451eb120be1a28f28905b164479a47b7868e1eda406c71f1e010cf6190833c84470c9c11141ed837607b21e6c349079920060cf8ea88a0713ac2814373868e0dca1bcc34706f10aa619282a8844b0c9c11243c986920f22133c1bd04cd1fde1908e88866f0c8419b433586420cd21adc34506b51e9e01c8e8a86bf0d141af4421869610821bac34706e90dde1a3837686f70d1c1bd441d8696107220fc34b083d126e276849a87c713c41f1449789da125a3b2c7a70ec91e963d387a48f031e9c3c047598f4e1d620bdc80d02f51d8640687608fab20343ea4799901a1fda3abc80d0ead00363cc800c8e9b1e643a647858f321e123a0c8010e811d2e400874a8fc320043f04825905e20b23e9c82f0fa51dc641787708f0f21043c347e990821fa240ac849108d1fd642487f48f2721243c9477990921de2408c85110211d1642887448fe721443f947e590a21f923e7c8510f9d1e4642887908f1321443c44813904a20e23ffc8250ffd1fbe41287ee8ffb20fc3fe47c7907e1f1a3f6c8450fd9145e42185168e6b210c39a47d990861f62379c8530de5204642786f28a2f204428b476b902a145a3b4c8130a2d05ee3b4817a8ecf1d9c0bd47658ed605ea3a2c76502f500363a2800c8e831d04006473d8e7a003239cc73900191cd639a800c8ebf06742758503100a21243af813302b2211c34c86c3100621443c8828905c53f7601f8ebe85c70c8c17142e586460b9224cc4ed0931118e277846288cf13bc233446589de1192234c4ef08d10f8627883e087cb13c41f243c786920f1a1e5c34907950f161a483c488470d2c211450189d6140227fc4eb09fd3a362298e8c86d70d341b54fc589ea3f127ddc1a31f753eb61958fac86d30d341b44ecd89ea3b321a1c32906853e462798f909f0b06fc7c24f6189ee3d827ccc1c11f313de61958f789f170d4c7c54fdb85a63b1a7e0c1a11e813bfe38f8efe83df16440f74f49815a3d22792c3511e493cb631c8f2c9df30c8c77c4ef1868e3bc21b3c34d06cd08ee197823a87e713e41f9420583820812101c1c1040512c627a84b086c70d341b143dd86a20f721ebc35107ad0f561a883d49d47070c75142b7865a0ada15dc32d05750af619682bc885b0d4c21642f786560bda178c32b05e10bbe19582ee83af06fc0eb41d3837e074a0ecc1bf03b1081e0e082069d4b07047524273838609ca13bc1c304ed10d61a98434885f0d4c21741d1837e07421c9c34f072511e627b847888ef13dc23b447589ee11d215ac32d05690ae619682b884f7070c13d42758386)) (q (ReplayFast.packedGroup 6 0xe3a530ca6714c612fc53050ef8e4a1374856502f80de096a804c6af02920bd2286c50d06b93b6e38c8697205d37de02d90089b7f1ca434746918e461a425e1c079178533266678289199136de2b0839081df03bc6db4d29882a12ec6944db7807a00fc6644daf8d4612c2694c4b109222d8a41ec5990b9520ee20084e88fc718542e547e18b2e0f62077c0ef089203b41b18415075e1f848948b608fc300f41d78cd708c233721b0c5a307b503be01e8ce481db00f401f85510a9e0d842a580ed01de10f4066c4491c0d023e03c808e80eb0d2c06680750e691d6e26f813f09d114e626f84e9084304fc25c43bb834a0582077cd570876354a076d12d01da332459d83ab1aa503b629c802d001e03b41dd8ce3198203bc66943bb8a7220f43ad861f019614e428c87e10776146421087dd0f8e1f8a1bbc5570746011c1bb47e38a322cec1d18dad072244941ef8daf079301e42c683c88843108422f83931a5236b23f0c61f019636dc1ddc289077620ec3f143bb81960eea3adc51903c2077c3ad8dcb226636523adc1df03c2187c06585390a3203bc3ad8d291b0e0aac0ea8dbf0436089c1c991251b32117c6e081bb042220b421087e10ee91d6e28c81d71b0d03be1488edb029e20ec3ad80ee8fc743bc3f1861f0196108422f83931bda34a61d18b3a907b34a46938df7107944ce15581d6907b20f476d8d1c9bef34a406591309a530a4468e40ed9a523844672851d0a3200b4009800f01960d2c59d8933074637cc1c8839307ce0f7c22f8df700f216341e487cd0f921d74006873f008a10846cb80ed0c4e36e413e8277055637341458ddea25b147428c802d0026003c6aa912d1c051f8e3f191318eba03b2896c415225a0e4c22f8ed51c1e032c30f84210fc61d74076827d051209dc6da512d9bde44b4897c3a119c144b6230841522572d2c894c10b08e5449e32d86d6a14b19dc85251258a3614641f38391224700641ec4ebb80f2163475d83c8a24307dc0a282eea23f18b488ec49d1f15446e38f8502a233033c3138422a22f1b4c88ac54d0cb9444e35985b48f0b0bfc50e476b84ce1e143b55111862e2902883c30b15e541d683a882c9db7112430f8edaa20b09342c44fcd865e0ca412c48518b1e21425e1c49107952e7e03c83c897272e4c0198bc297272e7c01b8b92986f3b0c1e44bff8c5a3dda0eccbff220a0762615c52b04111d1e3a3835c8ee71dcc1ad4bc3805e2f0a0ecd10703b2307e61e853f1831076688381d917fd302e29185c6980b033c39a42618a56171a0ecc26103b12b660a684e884c330f416b8c0f219607845cc41d984c2433460c81910306432c0ec812686f311747e641d98a9a076460f90cb1732011c0198c3d0736155c0c8870b08ee30c456c86d3186e112c1ae87a90e6e0de4230905b18552b66196832f15b21972131c32b065a0cbc60281d084c30cac196832f04c2302c1318c05803609ec56cc52503a5098e196832f03a1098661e826121962e62130c1d906560cb419781d103a6306460f8c4300860064291855500660ea41048c0504c230941ec83df0f6e1cdc3d4882e84c3163c1a281bd06560cb403d835b0f52145c39a826304c22b62887c32b065e44362d180850411441e5ff832d065e441c28c81d2a217004c75f51098a460f62883d10717fd144e1bc851308411ce639d8738a20f0cb41978ebf001e07420ecc32d065e15b402d81d8a20b0cb41978f72a207161c3435063a0c60562880c619081143fe07c84e0a1fb0f9c2db50fb8aae0dca87cc3a506b543de0288392a1eb01e404950f385fa0c5c58650f18c1e1732877c4550c9143b61db8362a1d7152c1b150e981c218e413d50e78b2e171a872c2fd1539438e03b8092a1c326fc4de82ff139d437e1d18557008e0de286ec56107250eee3ad80ec86d30eec1b450db8aa2436601e8ebea1af152c7ee50d5858a2a8a1b4c54b06d1434e30c8258a1a318b47c550cf8322060c09350cd8dfa1c2c34350cb865a0cbc864c04f03a1431e1888338a18b0c8c34c8810a187430c54f82ff1525430e182831115dd1e2617f81030cca097c16082a706721e243cd501d833e4072860c42908f1411631b9044a17f06c4085850b0dee11da83dc57120f60efa824c09f209142f60858126a17705cc05d50b98e8e0d6225ac1490d5e12d285bc72b0d1542d605080a3005542ce39590aca16304ec09c806b00ce00aa7fecffd067942be099869905c542b60d5850aa1571c7c854506183424182854c1a10a09429e332810305511e563c587949e6717642fe4a759e662dda0a9c15302aa344a4d8c9b114ea13044da49b1897e13344d850a5822a11e2851c13902c1428606f80db032d427e1f98408a13b059c7b6813b040d426e1dc906ca1330cac09e8196a12f04f417a4fcf9f9e1912841c10321053fee13e908b050504de0d181eb05f61a7409b8ffb05ca1e4e3c9879ca12b068c7fd5093827a3de282cc81120b13c360cc87570ec23c32848cead0171423e0f882f4a11b42340a18272a11b05ac8468274a06f067481b46c58d2e1b123cbc79702b1423631b84b48fa71f4c4044ef984be3be2845c0d504e5422608a8476a10f042c23b508586a60d4425950838cca0a9a840c715033216b47bfc08d1efd41fe08186651f1141f60a18196a0f7017c05d415b8ec6) (ReplayFast.packedGroup 6 0xaea362d0a10865056e09a815b0d8933ee7318d0d1a060e6467d4e639cf6398c1d08e709cf70e741d38e7a9be71c0437c91268ebf1c5c3af4dad80ae075a6a7cdf31a9e0a246d651898b5a2d128c2c14905ed3a4602d81d49a17015c8c24cc99992339267ccd0b1d2233e26a2cd450512360a8c3cee11071461615881d6a2ff45fc8c28cd50732335a8c2c3a1074e37828bcc1a322f1460e3cf91818f16429a8bfccdd1bca0e746f647c18fca1f028bec36f08d145ee06a8276a2f31c7c82087f6812b00841ec4091812a000c0485177876a01446db4a41a2ee0c4417c8a40a2ef28dc1828a4c834f069c0b0517580a20e428b6c01904093c161088f049dc7150c771514b8cde45b287cc19f2295432e01b90f88ebf0c143af4eeba1963baa745c32f1d1545c62289170a2b715748ad4c978a7e325a348c32b0d2145ce01b835e9f1f06847c74fe7898a3f9a784c3271e1107b610881eca18319bc86050af861642ba807c19b201d3f6e0d88f189ebb0d147ae482d837620b23fbc71f0fed1c9e3938fda83db01dc2c781eca2e315141d3835ca2df12741ed516d8a6614c42e8802b070a11da8b5c0d101f9422633b9088a2cb15742af8712a2c707c480447d38a061f4c1f2515f80b20e3a8adc5930a8e14da8acc5650721044e387870709ee044c23b915780aa065a8a8cd53050a36c28a5c3351e46210a747cf811d1e075a89cd04504f144de27c80a7032d446620b84c51ae5442e17c82fd1399435617c82fd139141f62f48536909f1c7c42750778b5a1c542fe5027813a17641f24fd5836e1ccc2854f83810612941ed4f578e421a1a79dc4f520f93abe2ec914a9a530b5c0944c77887a11542298c77190932f6217851d221532c61448c0c992f0e6c7ea4bb5976a30a62a88fd90326061486c8126976b15c45ee8bb518690a5e14b8276977b13cc27c8c8e976b30746148bbd176a14fc01c835d0f5e1fbc64b8461194f44ec6174c979852122263fc2cd025131de89d8c7698e74354547400180020d72614cc2918e6307422e8c4c98e731cc614913b18ee44ec2298ca4985331fc28e8f830aa230a42a7916498ff13dc27a8c7f221610ba63fcc2f18e710f461a4c29985232f42248ca69853116c2218cac981313dc27c8c7e977b15c45de8bdf01ca45425efcc2307662f7a5dec37117792fde1798206977b13dc27c8bbc97bf13dc27c912c97bb0dc45dd4bb5873e0e6c63d455983423aba2aac27705ed0f765da837186e244dc1b88c41188e30245ef83dd17ba14ec8ab8be3006e15542ac835a97bf31046238c0906e20f745ee8bf717be455c5f14bdf8b1e084429d80370aaa2f7c7714c09988e0dc41ee8c41181231cc61d8c2922ae3072614c58f042201dc29d8345006e30a4626913d185e10fc7ae8f570f521ecc3d682db0fb21d3440e9169012616d460684c7223131ce1ee8c090b1e084429d9157183a00dc61a83a51dc61acc8ac45598b1e084403b80370ab130a61a2845710a23b847ae4be7829a03f22aac55507362f9a39ac35f20ee024a2acc4f309ea325a1b8c37109ea13cc2ac8735188e30a463980790b1a310429d8cb10d6616d4410874b012605342704cb1a2b20dc264bc7b30f5a1d3440e80930b6a05348ad4c73805e00dc60e909b17392e5e07c84e28e6b15646238213182d156639a837122c215646398cb1227a30bc6209161192e305c8b18b97189a1ebc222861f1026192418d86449963458460e4c978a7e3072639c037183915661b887351882458c8b0913d0ab2085c6394b97972e3102647c0c30815156627b84f9183a31346178c2918120d1429f80370c3e11141af81bb0b221ea428b85590aae31fe6018fbd184531ce60e8c4d185e111452e4b97a1f22e5a5f5c1a30e3e0cf47818fba972f31ec65b8ca5088a0d7a504d07706b51cd689c83708aab13dc27c839707520e3c0288b96892b02740d08493a04e02ea20dd13d18ed106624a84931f110f0e06a827886e3457c5048fd918e62fac63f8037188214fc89d8ca700f20d2427b84f509f2323c5b08b6316ae24cc1af841908360f0c3d487350a2e010c1b88554991f44ec653843919612fae6398703191e325c6948bea993b13cc27a84c5193934a689d844b194932762658b72992f10fc6944c8fa2761c0c2798185031a13d463b84911a522dcc2658167140131ce89d8c97193a31cc21f8beb89e606140c684f516c62d94260816713f9282689d8185031a13d45fb8beb02c62fbc2488c8f141210dc5f94c8f991e2fda5efc6bd17bd323e0aa8bde8aab155479d8c8ea2d318bc06a829904f11cf639e87c70791459e3e18838a2cb1c0c37d84f309ea1b5c26f51638da645628b0c54f1fb9457e37d87090d0d44e62798185031a13d489c485184222142898d1310f650f7627a84f9010a168c1ee515d8c5e09e28adc6b309c5456627984f509bd455e27a84f907ae0f54008902d8a363afa360d02d0d81455627b84f51791410e04f9042a2a712143d5c7ed0f5545460c98185024d453e38e85d9033e45368a2833ca2971c6c7e08fe19fc217fa8a4c0451d79451e38e8336a28b3fd43d05143801e14647605141a27a2f3a89fc0d7086944f627b84f51e5944ee3168f82a27305842704f2d81ae10ba5e4c3531e592ef65e48fbd177944de27a84f9226b165c1ea512d80a2))) (q (q (ReplayFast.packedGroup 6 0x4956317827a9b47146429185c8841f368c1078dda8f0b286c3c28a28a4a70144038415b83320c7c046815aa4a300fc1b2524f8b3e0f52171c79f0f361e2c3c882e3054d49360d78342a497195c36e52498dfe1b247ab40f18b0215ec78840eb976a3102002c0f1000a03aa1dac561076a1622922c5951e7148ae10b883c834f1d6c0d384e8a3bb0d3c9154a0f85fe283a506ca0d23b927be26584bd13dd48c60d680f921620582865c53f219548663029230a3f3169c90c50218bbe40828b8c03322e1468633891a09a0719dc6814e918ada3a42860c10f2181106627684188ed706f43b5477b864e1dea73cd1f91cf148fe2f885e504a545661f69158a447180c911522f9c0607746c7522b8aca14da6c8c1dd1b2148a668c8ddc946328c40e38a149b3b347c1088d9c960f2ca458382fd1409346668c9228a41b291490689aa9a33084c1078d18a45348fc68e52138236065a2f9d1cd081115762ae85f2a4230df48444d7590a63ee422984391ae947a659889eb09822cba8efc03d06d546ce027922a8ffb1ff43d6426d818609b27f1cb21062627f232dc65b2452355a32dc44508ba3542136c60b04d9194e9088e048acf48f47a8426d8cb609b411f83fd239226948ef91b305ae159c20187f71995159e2b391e90ca51c360cd923a84db1c0437c92450cb608fc38787010e1a1be42c982d704da0fe490985f3134a477c8ad8f81199509b616b865b0b8a08fc911840919963efc1364df385fa2c1266fd22f19bd194e38086f90dae194c6f9823f2456465402b8fe284db17c438381bf2456465483e805704d946562b381d29fc71c3c38686f90e0e46c415d907d0ace465410c47778b221ddc41645fd8e363f8c2fe523ba476481a923cf5b034d196e32d87010df2491291ed23d1999491632b86d6945f29141628a2ea48712ec36d52419b96338c0ed8d94a47f08441098d9aa47b48741088d24999b333466052119b4208446914ccd842233327a8cf5119c547ee8fd9210875333cc1d44fffa4763ffa32dd1ad0cb61c1c2a38f56a4773fb49025239887a113c7414d7388aa113421d8d72a46f291c4d682fd14793f167e287e0a46b076c6cb52339982083466652318a9e46b2692cd2503be345a917ce0903be36427a8cd9503be38326e4c0cb088e3d426c9c2a305560a82665cd9319c2332c0ee8cd09b2737240f081db1b2537266c281df1b9148b62a1853f1c1948ae2b381d49ee300cc7b84ebd808e3af2914c4471bfd489e6698ddb03be361a912c29b024d488e2ae92218a8e162290fc6571ead48766d181df1b01486e755812c8c7300e422e8f7081c318e407052198a863cba908d21113e128e651c89e714860c1c57752178b3a17ca90ac7010df21b6a909c3f92365451638e91452001484657a83071495483e2608b629473483c18982fd1471483e4d482fb13b1483617e83131475482e1838af0a413428421752078e3a0cf2902c71d0bf941068208efea407068c900c71f0a0a3c0c84a51fba3f6278417d89b2a3ff195c34451fd8cae1a2a8fdc31305fa28fa8fcc34f069a0efa506ca0d05fe0c5c4f04a0d961e0bf45064e3b8e0e38ea8fbc1a30f1147d60c3818f010e3aaa8f9c59b07d20f528f0c70f0e1a167410491e100fa065a171c17105c547c61828af0a3df0c0c18289f2a3db164c2e351eb834614128f4c59323cf171429b40e181c210ca7bec4d70da90dee07c8f7c809301241bd51958b3a3b2a71dc3ed210d0e061c0805c9c671c0438391948f2f097c3cb4e2b9c6638ec1cd8e2aa3cb0c0c57751e383ee021a8f0c08123a1477e294852f0be547764f88af506162cda8edc2ff13b5476617f89d8a3af15941ca51d58c5e09da8e9c0a300b933ce67983a5075633aa679ce45074e33ca1d4ce571c820ea467751d18b3a082259ac4c51669473e2b2838ca39b06d428551c98a3247228e5c2f9061e0c444f24e799cf215941df51c98a3617ca8d9c5272365471e2cd83d89213242443c830f1181471600780110165470e2ce8204a383097c84141138df21c1c843850b0aca044a8daceab236a00aa8dfc2691ef2061c15c4cc5875233128dec13502f546ee25f8abaa373071c85351b78faa1e8a3fbc55d0b11044e3fb8112a36b03d409251a1859246824d2c5250a5617ca15bc2b713420bf450d42b7861e0be44d2411185720adc08881d48ec7133c3b151b38a5a17ca8d8c1bf03860ada8d7c7010df21b5a3cbd0af061604cc3cb51ad8b26172a83ec5ed20f946ae18e89a6a353421c8ba8fdaa34f070c1a986390a6d09b613682b89fe31f547f851a58df21c1c08586870c5a11d28d1c10905a23bba8d0c26d203d467e1488e06a33b0a246d8519b9bde0e746f34113a2ea0e341c890bd0036044c0ae80fc92db06744b651998992299a73dc4771cf611c28cbc07d0409465625c818708f1464e34b81350ec71b0c3b18158a3230c5c4d9518f8042006c059518d899613fa233c10308cd462e37c87070d0d3ec67d885029aab355470782891b69449e38b84c90a0139ee08784329adb35946b6839b1af139c60c382bc8fef003c1c844b1896e12c40a18f768f631c7c3d887f69cc31c6c2824a358f160aa24d1c9a3062e28d267cce6119f1398e1d483a31bc1156e387870d0e0e0af4173819686f7156c1bd4d0d829205042194d03822a) (ReplayFast.packedGroup 6 0x108e7e58422a7131a8c2194db99b72355c1438d469b730a141488db889531c4c2549354a70f1b443658712a70b1964346538387f645d29c0c5690cee43da9bfc2cd1f514df676b8162a3c705148f1537b833a13047d853798ad219ac87b52a9a55237aa9bbc5930b2a1c4a9bac54d162318b432e4a0f8e421a3a4f1ca0f13c60c5c5884a0f85fa283a9b9cde51bf2111c6a953718e4219729b7c62d086548b603e807f0b4941be38386f90d1d37a69168de90a76379a718c64f0caa14da714c4b908624c7a6afc181025135668378e291ab211446af4e2988a611547234d6b863a2bda6a1ce29087638c269ecd6b089a359a69dcd3d1a7611146a1536d8ad219ac1ca536b850a36d2214c34f0706043c23a84290a6d4da631692ce81db0d940768362a6cf042c9b2c66b08e94d8e0f8823aa69704d49a54f43833a130428146bf9eae4acc32a8f3c8bf31afc7a185f8a6c304246d6535f83f21ab417b4795860a097c77c879521054d761f3915ea6b7167c25183daa6b3160494a53579d8e09629aad2a308654b0696087baa6a701fc1f583d6a24b128c9274ec1a24a0f9c760800f002244241c8528f8c5a46f624e8432817302740cd832109e2481c8a787a3237a02e21f1c66d251d02e63d088250f461f543ab871d033e3ccc2ec809d0a760f8c05c858d011a02242da8eb99d720f2a9a8c4cb109d40460cf8313011a40429a7d291269b09a47cb500185fa4002763c72d1d8d4d2e0ce84c11e82419c24c53498a3614ac32e50ed99e633e22a5c54b21d9438687091cb23de275a9a3c5470c1a171a9a2c45722e5412e27b904aa687411413d52b98a3a171a05ec03b257102de05b816d01794d062819067093506ce39681b31e1d4cfe28c85250cb945b60e981d10a4645b299ec18702c14cee30a85cc8d8b02c495186c4a673071c04d85db1086409405d53378cae1a3299ac66d0d1d4cce38d8fe1250d4cc624f842ca65f2444486802aa65b1c1c8d982baa657165c1ed53298a5e14842e7532783820862992c2131a3534f621c84511a7902465048090a64714bc29085c6a4d707049355321a1123a44681531f8cda0ae298ed05d02c136766ce8de8a6370f9c8bb5319806a053c049531786162bc298ac32b065a0a541395313807645ac0ae8ed6a5c7195c971531193fa2da42668b64a61f118486f530d876644b2985c5470c1e1722984c54f21cd3c0e9438f03240d059609f81ab09b20592424c4c3109141e626290788feb0b6478747e78fea1f9a16ac2d51e1d4c1e19785ef0e254c162b0838ca60718b47b052e9828e4ba2980c07f07b14bfe08592fd834a049a3fec7fd09a54bee2a685c6a5f313bc4ff52f582923c7c21892f4a5ef052497ac6af05e53b1e16c8ec6909b21343d2833a990732ac2238c82a5e719ac7ac52f18aa20d8a967c3510a9a4b3a977d29b0c5a18a40c88474a5db0b6412c52eb996611545fc52e9828600aa969d2d125a54b9e9738451089a10ec63e849d18e94b9e63c844508ae328c24e8caea5cb0b5c09552e38e424b8616b868aa5bf4b7c6594023804614da96fc451190111e60c78478a5bb062425c4f1f82923c7a96dc6a70d5614da964c54525914b662af866f0a6d4b5e1138e90a5ab115c65752d397ea115465752d1889a116c5f852cf8b2e14da303c037078e1f0c1ad45918c0e1c4a03dc4f109da01ec2c883cca59b148c2e552cb8e5219ac34343c789e213b41e344d189da13ac26852c9888a0d747e592c789da13bc30f841ca58b13b427784450c3e4b1441c44d18d6e1342962cfcb08394b0e39b8374878b13c4276858d078943ee27884ef21f54b063f78484878f01e41e352bf8072111c1ac8fcb25754af60a884d2a57713b427780cb083d1fee1e387b50ff54ae606b802aa56f1284219842f0cde421a95ac0671ddd0f2e2c683ca8eef1cac7c841bb83761dda3d8c1a30f614ace327865520f94ac6196866d0e2517062dd85c0a55f1c7493c4361810a0d82956c05b255d466e2c0857b0a6d34de6988d3707363502731d2ad1cc6466a957c56d07214ab66708cd50736335a955c67308ed4aa66a682891b554a9e07e8126a54b411413a52a38c6a18c438952a18cde1c4c31a8478a53f2cec5ab836f16c14a762b181d6a53718ac3148712a5331a5c26186be9eff06647bf500b833e402a7ebc09f1fad4a5e2ef81c71085410638f81a320814a5633486670a6d479e2de91e6a52713647c84fc78e523f1c333864f0d113ff60cf8ffca52304240d8866d1f2e0b440949169216d4a3e1688ef4a51b161c6df528b811e3b4c1e44ffd9ffa02ea941c57f25054a26351869f0dfe3d5c32a8e7b07063c42943c71b21514a161e883f2a507161478852818e421b5293fc66b036e0b6408590871fb604a401d83b324a5008e01183daa4fb193c7ab527b8cd611da215c42b097149e62ed809b1ee949de2a58ec0a4eb0e348e792738ad21c4a930d0c324c149c67ad8162a4df153c760526d81ee03cc19780a9032e04ec815526b837e08ea934c015003a01c2933c30506222bca932c19f0675498e07c8168a4c32c7417c8afca4bf3ff405c525d82120492750c62d085928f6750925d14460be451e525d861a0bec54b4ea1948e3a84551525ba4b62a7c18a8ab4a4b70c3418d8b1ca023404405e52599faa096a92bd15f024d)) (q (ReplayFast.packedGroup 6 0x232c161892305b2213c997492384ce0d341a98e37087238b2480c1a520d203e448888cb058e213a47dc2672166421449b847b12c6105c13383531bf60d341a98f8691f310dc6b148e18e3e1c644b448c79a86114421c8e3890fb069442fc1611083061c09447ab834a3f4a246c48d06b31eac1ac48338e323ff23fcc31712211d9e1b790208ecb1c742ff426784ce240447d42678eca23ec49184011296231c12e840310be251c42087150ece117c13384e68ecf1d9c277835106a63c7c9cd88f910fa0c8c099869903323e5c83f88e08ecf027404d88328ecb23ec49184030802231c12e90ef275e0fd4277894710be24fc43e8937126221040cc8135082e02747cb88e1064a040c3b387650eaa20943fc90790dc20d341a7907b0bfd248e47d892308fa24da484cec7265e0c5c18789611196195c16b829e918f4e4c463893a9193394c21c8e46918f23249c988c71203250c47ec47b126d231e46390ef10f9231e4a5887d04cf3b1c99781b1126e23f413382d701f24cf47ce4267a736099c46383111d2923f61a683531f72190c07c88c691f74e4c49d48c9a72624ec47d814d00520d3400b835311fa3b1c99782fd062e0c3c189890111924cbc49b831705fa05341a883531212241c78f84e6921311f49a7872b0cae1ccc34686ff0ae21b5c30688e11246251c20183f510be24c4162914e92030b5c014834d002e0d4c464c8c901fa235445e889108fa35d448486d30806100410c81f104b123f60a6894d126e00a400b835313c523ee0a69393097600a400b835311fa23ec4a6890113c7278c21c84511c46356c729829901f924064ac8ec720524cba47dc14d06a20d4c4808ec7265e0bf45f388fa920305341a8835308f63b1c99782fd17ce240247ec14d09760d441a9895312be3b1c9978bc305fa23f45f3cf1f09c12f0e763932f0e3e278c5e1895b026a4dea5e1c19d06a20d4c78f88fd02663ec24f1c34d06a6259e21e84531c7d25361a6834f06a638fc493c4611c7923b60cd813502b122ce34b87190d851e4e3c990ae9163222480888649147091c0384863831a1c4a3c1c61504b51d2609e82ee8c4f39241cd8e568a63091c7df409381260e5c01280c30a5b009400f801700e1143e8e590e484cf14c428f865c8127099c3c18dd706a637e41a88df5069a3794014852d002e348c03c850f2632024c5f38d528a1f1d243a687b50f660d6c2878bc30c4e38023c1c34d1bca00dc69146278a8a228c70342679a460d4c6fc886304fa0d3401b82671aa64dcc065913106b1099e49b83511bea01e4431803706a637e413e852d069a3e1c2228e011c0e375c14c8db10c4e033c451835b0f521ecc3c1874d04ce024c17e89109147150c29f8e051c061b4c9a34863869a3792248c0c3004b009428f834d0a4e0d3c2488eb319f11246012851f0a4e124429a8cdd1d662186701885783be363a248ccdd09220b240128dc50a3e149c0f08eb31c05124601288c10a6200a424888dd04ee36c412f88f51bae36c4143915110ae381a248c025118212441638efb265d12466e283531bf20d446fa88c11bae218c17c88610922249a431c2cf265d2186460833106222fac484892d21de24a242cc7192325215e29880290a3e005c32e909301f921062ed85d9106722c49cc893090573ba41ae47f58dfe1bd434547338e4247f2012c8b3004a4cbc16ec1b70e661fd2012c8b3004a0afc7e48109058a2382012c8b307ea25349c988ed0e3a0c841988403069e0d341df85710c320094451825911a6259c430886310ae176433285ff1d9220ac41986930f161e94841914704ba0b74420885892cf453c49848ed869e0d341df8619128d234e08482d11f9122ce488834f069a0efc30c88b312ce1c7c8f5880f0f4a3bfc15f9095101a0b1c47688d30cda407c74d92e304d2278a459c34f069a0efc2b88025114622cc7fb83f9049208fc4a7932f1f7e22d404f871d1e16209c7908f0907c623a27fbcff70e3a24427fbc8b312220cc4432834f069a0efc30c857106a609649cc894f0bb2453c2ff82bf058e0b1441888330256233c47487610f4a039407c866d1f2e256444492e304d23e1c8078fb5161d22ce38d88b323d62442459c71b069e0d341df85710c3200944518809104a17fc2ed85d91fee0fe411f88b29fef103c9cc88b09fc31c6c7f09286804b0d3c1a683bf0c32147c012852d0416172c7fb82050ca53fde105891106624e6430c857104b6100c4988943128e068c38f8ff69fc317647f0509184b60cc44884d7d9afa111c74050678dfe1b5a7f3c1a12122140a280c4cd033a1c5c23d8fe720ce14029d7c4d727414eb615981d6a75706842fe4343835e0b341a153a9848a103a4a6c34f06a613bc27891291299249e1a8835311ea3c7c49353a785a63d1a488cec712214e967a88cdf0d7a489a0d4c1a906854e8e3ab80baa7430d441a98dae84cb40dc3af82649103220426784cd12b1220644084c911114e7e1099060a73b039c3218762a7371364842532f8052007c0128017265d4e662f8834f06a202c41f95397830208ea9cace7d1cda11147435393869e0d4c8945391a6ce257a842c13f21091b7e05886dea63f09a498f538f8c6a10b29c6c587259541a61689068a717069484c51cb862e4382872d0e123964392819c4cf14053f2e59b903315e9) (ReplayFast.packedGroup 6 0xbcc7bc82ef0dfe1ab427286d5109208142b785010b824e945bc48598e52411c16c82d705a20afc0938071002609dc7bc88490a022c9c1878abc909327a44e1852d8622281a293c1e907ee0fec24885e5016202bc05384f90a4e0b6416b82bf024201c4009852d0d2219ec42482508a5b1394217852d0a022af45b28b7316da039c88c452d93fa27d44f48a03090245e2293c1e90c320fbc1fb83fb0922179416c82bf014e063c0c084f90a5a18f433d81270d2203947ec852713fa27d4501848119f1149e2988501164e2d945bc8b730a4e2162280c501109e4d4498846d59292250443d890d0d7f1334427452d83d218642f284f90e52219c1688195031e06040c487130cce049c75182f283d318641f583ef07ee0fec24885e50e5202c416880af05b20b5c0538195031e06040c4809709f24a9435f87130cf607a4090861509c21b54928886b21da14b4555486b8a1e1404506452d96262d0459e8b4515f247dc57041e98cf60b6416b82d1057e049c02f926900e200f430a84e10e521b5429681e90a4e4c4235fc2d10bca18641f783f7016202bc0e886ff0ade1afc435475383be363235fc01705ae029c0ca818f030213e43a986be90d713e40ca82d70e52179430c83fb09223d34433929b0cb9219e37f86868a032c9459589e91642140459147f9802e1aa4356919a8ea700540139269254d14d6228843b1cd110de226844b086e39aa293c4c5099e132c5c84491802e0fac24885270a6a1bfc35586a723361d4c16b86af016202ac10487290d0e13a43fc486586162aa23fcc21903124dd4259475381620b6405382508a6b0fac2938189096e0fec27441e9802e154c12892950b4a4d7c0f4852d0a6214d405d874f0eaa3c843c888090f421d4c7e58503206e1b8c1118a828ea7143c19a45358a6214d4427899d1306267c4c38789131514d64c7899113121d7c4bd4531833a066c0cc898e8a5b43844b7852d0342067c4f8452d81761d4c3aa878b0f420cd44dc89ed137e24044e945278bca1ca405380af032a063c0c0818909f21a8c25c8713254619ac7bb8f7b0026049c1fb80708a3f070c0e086af05ed124605380b105b20dee0e0825106a7185410c4351897212cc35184e8869f0d3c188830f14150d3e5678317138d024e38e914c8053151c2e340178052005c04940258a8a0d7200bc20b002e17d447a401f85b206a200bc37b0a3e0dec00f80250052005c24888c107fe091c2038351069e23a21a8c353038e0d421a9c34f11690d461a788b506a20d4c4a78fd70efa1e2c853939089234cbc00f8029002e093c460437b86f61244433437b816a0dec28f80290126082c848451f86a2100444082d9265e0d3c4a1437b816a14b21a7c351005241021a6c729220500963368029003e005c16883e312220d34012928d0a6201c21a6c0290662220c1a6892b0126082c817434d85a20d3c1a880290a3e0d3429383970b1238aa1a8c0290ff221bc1a888cb11ea244429a8397057e007c00b886b11c20b1c16288cf11d20f8c0848fbf048e01c4432837b00c622c2437c35111ea244429a8397003e0d3400b834f06a64d9c435895f058e0b1446788e90cae0f8c7df89592732091c4a7807110ca0dbc0318cf51a0a111467f486b8052007c00b840711810d4648882bf005222b446e8351114e0b1c1628891112a195c33682a3237e03e444c8fb710d50d464888313061a0bec16288ad10ea22b4352835306a23c7c27d88f5057e22f445c886f07c623ec82b48bd8e52195c36c90ff054521d645e88d910ea195c1f180f91b2522b648881a3057e00a44568925058e0b1490088d511e20bec084931f120d249648881a300520c5490048ad92220afc01488a7115a0b1c16284c9112222547cd8109263e0bfc44c48f58922424246ec9110052480a43cc16d1fe114d615f8029125a21e4395852d004a0ef4347922f0cda14d2296c0290a592306038802490f324b400f8017126e01c449489110052249415f82c7058a230446e8f97021209a41bd88f51f6e21e249bc9370b0e0afc014801f0a4e4a3433681d7245d24de0148093041600944888331205d24b649d892d057e23740d682c5265e1cb4787492d857e147c293866d125a1cac20184070b121a3a496c9370cda0afc014851f0a4e24ec4948f9707c60b1c0d18fbf118209a447a82470b1224c490082ff125924ee014806f004924de15f81b3265d24c639091fe892702742494923999a338a484c801204a210a47ecead100123ee1138fbe919700a4049488989922faa424c6a51f411f9e37f86d888cf119c3f3884888cf105c233449180521242441c029004922060148dc48ff3082c049426786163eca014d39304ce1ddc47e80290ff225a2014c8fd04ce1ddc4ac88cb1112220c014834d002e0d4c9d08963082e131473488fb08a203f432b8e828ff3099c3bb88fd12b2232c444888306a622043fc894d0872393a480c2c3237123f647e888392a6099c441877712bd220e465888304ce00a41a6801706a6132c47d80fd120239a42288e83053224247274901802e232c0148883099623ec07e8267069a10e421d8e750532242472148fb84ce0d341a988e29197099c1a68353210a42cc47d895b12a6257c25e88cb11c73a346b3843d1cd1232e13390b311f6257c842895b12a612f448088e301f2)))) (q (q (q (ReplayFast.packedGroup 6 0x147e32f810905790cde76385210a5e070410c8337003a086c30a8258866f09342e34027838606fc19b9095057e009a0f7c01d0436094a011c949002e3b1c0e181c105de04f4422885710fe220c00e851f10d2071c16d85330a4214bc2948219004606fc68b874b037e07046c081ef1b151d2e44687750e9606fc0e08d81110a3622446c01506d5221601b90e291073b1c4228317121921fe46d831710e12116763801d10fe071c422487f83860704177813d05e21a4c42b851f11b6224c47288710336131c45c9030908b3b1c16d851f03860704177813d037e384c098801d110621dc4428719058a0cdc3d1879b0f323c847eb887f108a401243fc4c310fd220e28f8883099e131c4aa4883837e387c28f81c303820bbc09e84e690b707046cd4857838606fc0e082f105de1bfc73846f382664e72311c1c3037e4dfa249c749111910669949228856b148429781c10b8e0862013c2c51f52239a00ec027003a2502136c241081d009e4578027014a08fc9358243056a1bcc20c889b11e620a4180826d117d106620c82fb062a0c34482826d1175106644b82ff05f222ac136888e856b22bc013823f113e009c4578243121a22bc01380a524d6030c11f82470a420ad48d68882856b22bc01390950f42209438f80a524d6174c061823f048e0ad42ff8944856b14840df81c10ae2077c91e91ad1b29009e15a80271d8e10642b8861924060ad445788b110b6244c7f0891c88330ad40138ec7037e106466582bf22f2216c0d088af1162244c467891d0e364a1c2ec84931012215c7fa4419856a009c76388af116206fc02f922f22f2216c48981a10926233c38d891c8377076c6c740279d8e22bc37982b5038606fc0dd871f23d6203c3d280270bea3bfc15f82c708323ea43114027838606fc77f880d057e0b1c7d4862311d60a7407c8026837722bc37982b509d622c442d891311e6068404e83231196247438d92870bb2200c4048feb0f9e1d54412939f0375232e45786f311e6070c1208619113620a418088bf0cae0a7c1508121116f06fc0e088b6856b232c15a48b785aa48cc106921c916b22d445b8897063221ca45bc301060621a245ac88f11760c1c43646258592070c0df8fa88833070c0df82bf058a0a747d488eb048203e445a42b5921a22bc20c801d1162070c0df81c1081e179c120823b116a06240c0818f1d26058425d884f057e0ad416380f90c470b1445b441989d6007445788b1037e188c31281a11196244c04e88d50822247438d85d911ba235c02f83b31ea61d3c3aa83e311b21f3c40488db122e40347e08325020619941e084bb0e8a204420c81310d2612dc48c48dd8762236448b847b12292366085927a91af06fc91348d58c46232c467c1c1115e090444d86152451232e45788b1003a4ea2312c6231d8e216a311c01d115e22c4465840e837702ec0e181bf038217648138f33201a17fc1a385710a7615cc0ef921d1b0606ec31186251021232e84a87a30eae068c45781bf0382179c12086150c3208ec04b885d0176017c0df81c11ea248f444f48c1813a3ff245ec88705fa23fa45ac6f31146226c43b830711e5228e451886905fa225a451c2fb062621ca441c1c1124522060cf92069053226c48f830911e51bce0e181c105de0bc40c4870124d50b560df81b79a4a3302013c2c51101007645785210a5e06fc29481c1003a091c11f85cb113e100c06185890acd007645780271242217400e81c1002a06dc4518241113e018c666861519c506de458840c804f217445786f3116a21ec4578533004e148429781c1002a17d441489490e4a220c38e890d1faa08f40db89351d7e135c2e5889f05aa3674219808d0ca603f422984391a21220e43d8829129222bc458892f0bb202740e08883113e34647bf4883915e22c449785d90332070411e8883121a23dc17e8fff1173169c10c4829915e22c449785d90bea02740e086b321024c8c45c46f390ba22c44978533004e148400a90b309b2137449e8949126a3afc21986970802251499185d90e2a20a411e890d033e1bca414c7150382227c2d690771b3a194c4148451102a4a62379c92f0bb20274278801d037e14a49b383e312720e5446f8665064a3b24379875720f522e610c889e916b10044a248b1816217c493544678cca119a456c5c30431229e35186d8912b070c15f889491331e94807489581f20a72448c7311e1d147e0a4851e9107070c0e08fac9103235c800887090eb17ac11d486f8cd6421c08581af049e0b6478d81290076494a3f2c36f0f9e1f941f286ed22f921ae47e90aa90cf005c9184859834617640494853844e094a424c6050c224a6a293c6690add14065a68afb16a22d2c3ca8ae283d33ee44298d751af9058e0f483fb016202bc05380ab0a020fdc1f78527002e0b4416c82bf0302062404b89212056406c02f816310922c6c4cb8ae5150e3ff40e386e31211212625d884f16251b564278a9e8a4f06040c4852724a205822e0c03d00e1149e0c081890a4e04840b04527831e060400b81272056149c30c8cf88a4f149c4ae847d12ad149e240847f12a114060c7850083d3063c0f4850187de49ea248c71f1ff907a600b81e90c320fbc1fb83fb0922179439480b105a202bc0e882d905ae0afc05380ab031e06040c484f90a4e411c42c81211d46) (ReplayFast.packedGroup 6 0x7141f144c391ee130c5b948ef91f623ba261cb7909862d9247dc4bb030a06340b348f791f6132425e8b74898f23dc5bc8b73098e280a47bc8f7140e12fc50048fb96d212fc5b148f7898213345ba48dd91ba2b0247acbd919623132477c4f511de23ce47984cb241d23ce50084bd13f923c6295851d0b95032e02380ca91df13cc50184f3193a2d92476c90120421f543c748eb85a219b41f1868f0ac6405c0ea812b1d363caa362c5f109f20cbc36248e98c86133c36148e78a261a2a472d1d913cd164630985908ca3020409192128a271964328852e8197118406584850fd61cdc3ec851291c3402413d48df82d63c7a46ed1bb1579236e4e684c715a9235e335868a91ab026c45548d1873234e2467c537024d23362a4865c91972abc559847b1559230e02c9156917f16142bf852e82b7131c0ad48bd82921abc25a843105e522ee04285a3040922e60d28f9302c122de13c8282916b07147c0856301d522c66ef82891b5102be057802a8de71a6437948af834a4cf2456c135033a4d02455c1a11f4922a67b58241221922960c0804b1e31228e29485630ac2227e02e802a91372214176814a912f1a8c36b48958e0e1be4344489388f6480a447c563037e152433f8ed125361684297488d8aca49ca00bc0171c61222e00b91e6910f005c9ac40bd802e02f2442c01725b5220e00b92d890ff005c9744877802e4c72439c01720b921c600b928290db005c94440f1802e03c2434c0171f8d218e00b929490bb005c936410d802e043242dc0172565215e00b919a90ab005c90d4845802e47d2414c0172369209e00b907c8ef7005c8ad476b802e42c23b2c01721691d2e00b902a8cbf005c7b3404d802e0132312c0171d11188e00b8faa8bfb005c79e412f802e04ba2e8c0171e2116be00b8eca8a6f005c7554535802e1742015c017005514be00b853681930324310876a8a3f076461e81dd181d143e2c384938cd636fa215c18b10c5106622685348703176c3b2437b8662143a1b5c4f725dd0cde0d18f028667067c9574327813a402a089c1b102250b86165931e85bf1c7c8f542d58c6a4cc215ec5452689089608392b48287050c21542238cce49f210fc3af1d8107be06a93148153005c10d801d0151044e71d811283d7115491c416d85f247ba07fc0af0701009e2a185ae8047008c46f81bf07c5008e00e8023037e071c6c340238046227c01385f500460074290852f10d207ac2e581c11a321062013c02301fe25140618619116e227a011c02701fe008c0e082190b4e093405a81c31f5a007447b8225128a0be42ed923b043e230a013c01d01fe09241268223123a05b40e082190b4e06fc013871b0ef60f8c46d402781fe092401381ef0045088e00e81a3057a176c11142bd804e03fc12681c30382008c7d6890312ca0be426e926311a1088e199816d004e008c0e082190b4e070c7d6801d0ef643bc0b6801d240a209c79082230666068c0b78327038606fc47f88e705be042415e865f20b1087e44a802683df43bc48d417b833e1d3c3aa8f210f42210c371833c81ff03fc763801d04360dea07fcec702f5009e43d8ec7003a009c07f833705c1009e170824d0492009c01181c303823eb400a821903de087c25d84d706d61b4c486894511ee24f449a900105fa1e8c6e78ddf0ec21174476421f837e087c0df80c305aa055466f42e1913e008c0e181c11f5a23dc00e81eb10ad0886392903a82f7007407fc21b04b1009e0e181c100463eb407f802702f623fc249888682f705ec013822101fe070c0e080231f5a240c445830305c105ee3a5871b003a176c312817b004e0cc407f85a70bfa089443d81552071009e486822101fe189401381c30382008c7d6801d064e22f4275871f0432169c28f887311160b7c17c85db10da416432f92e28a3f0bf447b4221866e189207fc0ff0442237a170c72711a10896486824910b908864148844843b4254791822482f7068c0d0819d10ee092442a40ff928203fc0e181c100463eb447b813310f503fe311890d01fe42543cd871f09d606fc013801d043a070c70a82210382008c7d6832711ee0b8428f881081ff13ac31181c3037e0074193890d034642543d1817b01fe19b415e474ba64e189644f8027003a07ac434449386061c9c46640279d8e243401381c1004622b4434885b05fa0be443680270382222c45c801d0bb6221c0d1923b058a189443840278926070c0e080231f5a007410d889b1152094412988a30e3e009c3cd8f210e9521a60e181c100463eb447b4493838607040118fad0416124c76388f31146216a249c49310af0c1c42d4829838e0072249c20b038607040118fad10b60bec45a872710ed10660e08da48047008c249820b03821062249c4930046082c76381c303820c5418f88290e9221da249c0231d8e070c0e0891f10ae0bec18984931209215e011801d038221140e388ef10ae24140f58d9a908b06fc6c345338f460cd210fc0c3244d008e763801d0436008c10f8259066f07041a942b58c32489a10fc24d056907be290852908064412011c0231d8e007410d8251080e094a011c0231d8e007410d8337113622ac44b88a90e320bfc84a879b1e4207bc128821f1fae14ca10fcf21003a087c3a5d0430a670ffc452421f838606fc00e81c7112622a4275821f218a)) (q (ReplayFast.packedGroup 6 0x2df4722839f1c792df61cc83a51c952dd67468e5508b2357258dc8630d112c466a08cc51a612b96492891d0b9d2b5655886ff12612b462b593ac958b0d442704ab18cae2abe39086d693c72abc4f189e6955f0c5418989f8950f1a4477984de950706943ef4a7990c6106a512c3f3081d28362a785ca93db23f429749e3863e2c724e9c1230236065a4e6c9a50ef526e61478dde8dcf36fc346854d10c51266439819688c703540154171900e200c3f487f308c6119437381710931267e2a88b10933b17648a249978a6e3b924c8c705096d14d629a8472931f1c2c37e868a9317020c03f870893131b5413b49878c121fda256c4ad0855260e1768206930305ec193497b910a12da4b4c2ed041125764ae8a1e92cb0cac3fc821c92c734846f882111b3d25860a281410055257e345866704ed04de50f8a9f156229e4549813715652576513847f1449256e237906a92b333bc1ce8e4892af020c1ed49558a8e439a0bdc2c5038e05ea4a9c32d0212065a4a8c2d10cda1c84507868b0afe161400b841b0bd623aa4a7d00901c1253607a80fb0151252e0d680a5032d22c64588d4a92930f3c35592dd07e50ed630685470769251e39284d70a152516912812c927f11ac24f84a1127d250e8369251024d24fe10e80eb22b124f60d8810b025124ee054823a9177089c45d405780ae014c0cb49399a0610c247fc32f065a23fc0ec49378102065a49ac09d0bb23dd2497d189168508d611a91d08c53153488a93490c5218ac2c885c8925b19ac34748c3876611da075c0eb1185223e075888e911b03ac446465181d619422c8c0eb0b2121260758848925703ac952492981d64df2492c0eb26ed12a607584a8924303ac9aa491f81d64e2a48ec0eb270d246e0759342923303ac983491781d64c4a48ac0eb2411244607592a0921b03ac89c485d81d62172482c0eb254523f6075929a91eb03ac93a48ef81d63fa2423c0eb24891c4e07592b08e2303ac8b5470981d63b5a381c0eb1d1d1bee07591648c2f03ac30b469181d61a4236ac0eb208918e607590988bfb03ac850404d81d601322d7c0eb208d08e6075823889f303ac42344f781d63e0227ac0eb1dd513ce0758f38883703ac2fe43dd81d63b421bcc0eb1ded0dc60758ece857703ac2d740d181d6034210ec0eb0e25065e0758196832706947c68128831b218c345418581d6230c1c840eb81d60e5c48640eb830a18e40c680eb121a0ef4620853f032632946e488f48327061489e8bf30c7244ec8aa8cb7057631720c2c371031a1c2437d88ef0c7208741cc819308c20de489d868b057e0ef4075818511fa0b6436a4379831a0ef431c835501d613cc27b83dd17de0de420d871111950f760c683bd0c720d5463b837981d606145564371843a064c230837907ba0dc48a043798c7208741cc819308c2329c0758379189908765ef818c832718e40c684f309ee0e6410e8b55077a13cc27b81931705087631c8399043a063407588ef09ee1c240c28aaf00de26043818ad1120a4a3210ec0eb09ee13e40c28ac4832718e41aa841b087231dc89d821c830b23bc61d819309e6061438484f525c60b5c27180f9025118e631c818d09e613e41dc8c8e8c7318e463d490d977a0632482c2d9057e213c55249038a4a14742c448ff95ca071c54348fd81d61bec279870925c22aca381c18d00be23bc47e46398c721bec38487030d0d23f604e88aa8e0718e420d818d01d613dc27c917718de0ef438188fd11fe0b5c56348ff89e613e423f836f16f923f631c86fb0e121a2a381c6fb0e121c0c345471191de30ec27984f50cae2e5a31ccc2918390de647f8638831b30d45ce818d06f21c4245ac22704310de645a868306f1106e63b841b190a2ff421c913d1959106e63b84510876106c5f1437986f203ac62688ff11fa2f6489e8c2f08763dc486b8c1c91fb23fc1bc80eb0c720edc60e48b58df61c24620868711fa2ed2388c379031a03ac27984f705ae232a381c0eb05ae2ab21bcc4f309f20e5c1d5910118810aee2a28378831b064c0c2812c81d70aec45a8703181a18bc13e818d17ba1c4407588ef1876445c6148c2f186a10f427b84f9261a30bc6118c47183a0e644818543007220aa45ac8b5173923d61b88bd2916b063462082bb03be03aa0c6c2bb0d06063215dcc4d182e0a445ee88f5183a0a445ec8703181a063461a89050f521cdc45a8c030ac60aac7c282ba920b06348b88121173922d661a88b511ea307427c82bb22ee308c1cc890285772e7445a88f5183a111461a9171074e1ea43d787370fde0aec7b28c088577240c15d48f585222f645dd90d706e122d66178711882a44ec89e88f4831b06346094703831a305c1438285189a304c3418bdc8577308c1d88904831b245415f8193030a1c240c681c50576245a0c6c915057e03ac2a4890d122a0afc13e87110e06064c37d818d0e1224448d882b9057618bc8b488b50a5e23ac0ff82f4922f24440944915989a0a3460b4913807603f2488ce9f181a09fc60b437985120de246dc8db099a12fc4e5490d98262f641458c16920f158c2c4490589ee13e4982490388c23bc247ac4f509ee23d45e48c2e91ff187c31088ff185d192e32585151e7d23fe8aa8c0c886b008421a48e591ca27e247ec1df173908761b88bce813f027c2ef821c91f7) (ReplayFast.packedGroup 6 0x4368d8810c97d70e847134afd920a11d2543ca79002e263a3b5c76b032d29fe06e819691cf15ec394888711cd29ce01187648aab00840a2855494e303d409449e193c229c4553830315e929c6885830f153527864f8910b13c11b068a88dd686731c64360833894df1b7444b84e090cb2194548416d82da35aa534c2fd15f929662648b2a94a3008c07886831f4128fe53f81c715b528c60788d04943702041044a1189f6284250bc9c1153e0c5c55a45018a022ab250ac5fd1241284698884c90996281a4dac8d9021645dc09649b18cd6283a123ca43048e36324d6cbfd0439268e51489a314391e165208784929726d48d58a4c91134d840d6805712960752391c7230db5219e6a783992551101e4318c7b0d8e0872202c08307ad0ffe02b81d484df04fc534424f8046219a126c2bf2081019e2038066848f26a41878a1e826f066c19e406780ce093409b824f148902fe1858a36813f0bf488840678c3204dc126809f00ce008c05f826f1bc210144448729048e23ac1ff488991123134444830f135a12044d448899bea287a137c2d710d1019e39481ad00ce37c4137888905a23e5c336925d0d1203cc3058a8722b92226126813714c60ffe82082c7058a2862137c137049a027c39480671be20ffc0d682472346101413782bf058e3c644ae426f84de37d417c8889142e29b451f8a3108fa04f46c58a709113120477f8f23142909be52b8a11145a294477f81c71b3902fe394809f026e0934011824f080a02fc519826f1111268e18b89a09113222415f82c50d1e19b44d1488994e6068c38f888917d63bfc16b87a30d1e202c33589b084df04dc126809f14e61ca423f89af0cd61a3c16b8dfa817f06b403380bf1be2222415f82c7058a28a450c82ff1f2e49740848a1b04de03dc6814889911229dc537919917d522261888a271112288a05fc8671bf62962033c1ad017e019a6fdcdf5062229dc2408a6e9beb289c2408a2294b329641888a1e90cf219c6f8c0f925c92a1e5438f6c9bc3289c626c30f136521a64348ad494e7464453b49af935e0c5c539486190c23372534c18b085604f46264a3394b20c5c4d449b586220c3c4da49b1897626c445e92371f4e449c4da4a31865a07640e38a32942b28545348a311fad369666981db1b0d027e30c809f018636866dd8ddb03c2334a6cfcdbb1b0e07746ed4d3981f603d4015409f849e091c126813707fe101420380c30c320b4404f83a91a72489a04fca43142228b452b809f14a136767918fd6981f076460781db1731294e7988ce69263290c52b8a551126294a434c8690cd224c26cac1c503a613de0ec84f69b1f19543114d8d948645e452b4d8b81822a0a6c4c88d1869360639486090cfa25924c8c18b132135fe4f791e8937f33d44df8315139d0c1e18389be9afb0bec18989da886310c40f44d758cf635d24dec2eb01ba09ea309c2fb062626f22dfc5bf0b72184c307886316361b1c2c84d2385ea05044c482f08fc3375c691820d1b411dae43f895680d700843f040678046019c035876b10ee059c09081171d2e1a3a6bac9250a25359e0e38fd684d309a46094d6391e62dcc5b284c514052f8e2958be2826f185409b49e593ca2a12488c911255614ba687c0391a1d19ce339856e9a8707746c4409f838e027a698c32b032d344601180170dad016602c810b072927ce9148d27041a36924f2c1c715c1258e2b392288ca72c4c16283e315c1159e68889e513ae0c244f9413792c6091c30c8567080e1014061824f0c161ca4389820b1a62194c914925b0d4a1a8c09b8301061a2bba329c9231a3238341d586529a6319b4165868e92c7159c394820b048e182c38985a104060ba47cb4567880a0ffc05a8d31048e030c30c8567255a34e44b14c7786560b9c63b420f83c2083c70649639b3a37a449189631cc63af26a0ce0303c2337269cc1d322860742108cdcb1a3608446cc4d318c32030c123820b1a62148c102801903a234ba698c1d31a5f489c7a88213036d34965a08b4513ea1334690cb4120522c4a4f2c2fb062a2792688c313063e0c1c57b4d058e461b5a681c7650c7133d61868319063627ca677cb65109e2c82666cbef25520e9c6644cc58cea407a65bc18f1abd32c60c0818f015a04b4094803b00e132b6235821c8d5b02041034429a29610a486046a98d5a1aa445f4ca78a8e172a652c54523f2384264ecbcf1afd20a607d88288df31c1c37c868a991f15849554c03865608741bc8c02990b1c2c0c8847698f7218c3434c77832e31be06c898898bb1abc8c24c4d924a1ac2424c54d10921972623c72d125931060758394987724147bb4c3581d60e4a617c021016530a602b81d0984719d410e4c1d9b9a369c1448d48982f1c843894c138592407a606c4f703ad30262ca8c038d5214ba5fed04b0ce614ba5f9c4cd13852fbe6a9919d1c0d23464688d2f073e34ca468c3a511a12f9e5f38de1073e379a5f3c3a5073237ba5f1c51d0b9d2f7e1fb8fbc97bb24145ecc5fd1eed2f4e22e845b1cd92f3e2298455089e39d25e4c88d072119d633a86710a5d12de43f84b697871c8410d801d0cf62ef648c80169777167c10e4bb58cf61a0410e4929834a24a25cece031bca0e6c6f64b978b3214ba5c8c6d51d4504960c0818f129a04924adc05912b52e0e03e80b296fb))) (q (q (ReplayFast.packedGroup 6 0x35046d091fb0367120423f8a6a815b02947c380ad0b4e151c3078ef71c6216243fa8ed1261502b67638f871eaa02b40d9457b9486295c5168a55058a460c40641b382563b1c1288023014a3e1c7aa81b3045208ac2c181a5150603dc07c812d0ce214dc7df808507e6102439485810af6221c7c6868a8b0704ac76380a503663eac41441b390b2019c2c181b290b3094412d8cb110b120a60ed8f87014a3b1c0dd825100463d54114822b1d1a019c1128eef035a042c338882912ba45fc52189a9058e0c3c6dd4829825620a4042909e90b3182411d46718ac230d22c1c6f90a921fda052c12b1d8e02943468ccb0b06096c8d182251fb23c022c1c68d0a1e3f6410840ad8ac6222474640a5814a158c7aa8f8711123b1c74640a59d8e09440528107015a07fe1d8805c814b0edc763802303fe161c12d8571014a28bc1fc8a6514b6291442c8a62814b161c128858504b602947d28d171b0907fe128812b02123bd47d48eef025a1c1c33880d504b606042c1823b0cea3efc0ff802b01f60f0a6c2d241016a0e5c52985431b0a45246684fbf840208ea0edc1db0c9906ee0dd8dc49f4b20f48d6823a9bdb17c47d24d419a82371266eccdd074637b27d2c0b104752f7e81e852e84232f7c1df420f841e084268cc1ff1a313c3e113916c8e5b00640a5805686b30d6424441b39e661cb40d98f0f272e095268bc9f31f4a076e9208da5042633040ed8d169f4b214c1138fa4822304447b94065806601927dcc59d0b420f7249cc93921d119363268dca9f6f062411d4fb3841a36627d8c14b01d53eae01f92768e671ccc390865720cd3cce12d8251018208ea326d3251b75191e32685110c8d3c4e7998f13204d056e2d6871502b53e9e0d4825a924708ac8e1420f841e248a7d2c1b304a93e6e02b90149f273a9c6d6927a9f1b19fc33c8f8c8c5718ac36488cc88e33b54753847108e615ac6d64ce9874e0e646744f8d883623f44664f8786520cbc1284ef7981e152433f86790fee162410e85631dee49027bfc72d1efd3e062b08588837706ec66e4f7f8e52096a7b8cdd7051a381a13cc0d904f13a3630c825a84f7246c13d851d23d931362018b098802096a56bd1f116552a6e54d82ff15ad27e617c831116110c761a78c4d1545094e4fc8b1d063a279a128c25100ce094a708c6151816384412c48f98cae38ac55848e39d1a238c22788f89e731a0447e8f3896eb2dd47204c9d993a2f3a7b3c5bd0b8a3a3a788cb4516260c5c4fa4b3796122cac17e8a0694173d9c5059107166527e6188830f13f12bd6788839291c34cac47090e6860b2bd41828b36956b430c9308ab49ed7213c4f04f67a1e6282a7a6c43b08aa354268cc0a910e903366fc80cd1aa529b63438905117d291e523884f14d927ce68c89f29e7b148c7c288748a5b14b455089c3062e2b0279cc6b117693cc67258565080d36ae6f582871b5539262de8e489e4737ac6f2843b1bc536e6228843b1c7d22c66dc88b08a5b14b4595831d13d114b6187852c9ab7114c21c8d5a84df09bc0b04f1b9a96114c6e74f119e9e2232611c6cd0d8e308a470c51d11c13c2e2cb8f8290ff21fc25c4a7f8a56286a06cc0d914fd2f9e442821c973b2f9c5ce4f098e564cd2781c5190a4a4dc2433c86717dd389e7138dc49def153449286c70b913bc62cd83d49dd714ac1ea4ab39566410454f4ee5a2de14ac8de4ed7895a2852768c7210df53b3e8ea862f1a63037406c8d3104e93b2e924865c9d83166c1ed4ebd93322d9c5908b570e3a2302344c7210d112eee4d288fc8b37166c5dd4eb3a6de4d92756c49d085d3aae9b58dda9d2f4d2497d42399232342c11c4e958e263032747c2230cbe101a71ac02308350c7e18f8313155138be2d0859d17693816196866d1249302e28c8c0a922317343908e050d0d180630089109c4f389c71783991c69389e1cf83a51c4d3a2671880289ce31ba48184e6d8e422c6a735c8630e6539a67188ca6946728cc5214e5787ce44248ba4e4f8e561a1a36cc7210db1321664289ac98470cb46114e4b8446222a724c5c5080d0f5e8e383d907ae1aac5da4d3f9a7e053c6bb4e459eee07a271cd1c726b6087271bc593194d30ae1738c2b04f538c6291851b0b11343e01b8d0e9c5b04f450d4e2b8dfe1bd43434e2388120fcc70ac36125ee4432413c7070e0218ec413443f887e3a02709c31715dd384601192cf1c1b1b7c20744078e42101a505c9dd14160bfc4f54d758d0235d2702c54d0d9a24942e54cf58a324b32637c52b25711d7e5338a63144226ac3af8a3a92cb1ca44b24951865a2542456c4c111591bce18286f291d30c744744bd388024e0a43bc69f2711217601188768c27069442e42b78c260ada4a5ccf51295184e1868612939b11545e949bd832231ba301c6031399252638e8fe490db21c443645e98bd2252214bc62f052d1a9e31b89bc82871a9c0a14dfb893a146c1ed80210a3a10ca6fac0230a5d13de0e284f69bc31c542fc4db3863a4e726cec0c310c1037e06f92b6908f069493845938b26211a69eca81038e2b724d7c9af149132762258c9c979f36745e78d3c9b3b39b4739845b1ac9194603e86509b1b0b2477a4c9d88a232726c5c2871b6535ae59584cd13d13416011874b0775075600c81d49a070d3c626cb33063a27aa5fecf7b0971) (ReplayFast.packedGroup 6 0x169c15f82e30e9206940b3813f0c8218d44178f03087e13f4168825f097e2e1c19c8b2e905f2b3c25f8ac88c6b0afc5988b8915960c145858b85228e1e6c3c88ef90c69190601182e302d203dc0d28167027603cc7498e9d04c217142de88630db23d5c45185d086733bfc7f6923b0bf61ba42ea85d70ae20ce467986410c7e334c6e78da9105e0d140de8768887f499c59982f916190b8e21782f1087e4c4212fcb33171a2c345768eff2476097c37686e905c518d61688aea887f0bc42178b6511e61a8c36c442f85ae0bc410b842f11c210de21b843f08ae399a21fc437087e39ca217c42f153618d40d28167027e2a9e55d84bd15792a6e6d8844b089a37aa3b5c7210db2415c380890c860b2a6c182831105f22c3a217c42f08961134723442f9cb6115c72042f19d8e0afc17882d708521dac2178dd91a0605a474e8e93123e0b44845442f857e10a4217876a937b06944de442f85a21c8470786d888532a8c4278aca85e30984011841905e205a406b81a501ee059c09d813f10e63e2c217852b0a3a18c4843842900b6240c66f4a9b95362a9a178c217083203847218ec705e20b5c47090e106f61dac43242f18832008c10b82f105ae23843b58e0109022aac36c86a310da4e3a178c217083203847218ec717cd038680480e105e110669ca84191cea10e47414e439caa397c2288e428c6b2af426589c285e30bc417786351a191a9e09f84b284c7098c3534e4b84b23bd42074e0f8e021c14352892a9c1737b42074d979f8607426c5c16702761d2a667cea304ee041409348e191c203824dec1691eda0f0a4a7d17b137a049a470d0091e691dae6c58dd88d4f074c61486a709ed13766728e0f03be365a150cce5050e333a130c2a10ed6048c16b854d0e56142c88b86d304c10a86090876b042e253c26e82a101864e9c16481231db20964197840d01623bd406c932b128e238226ec12302421dac7638e4b065e382c1dd816921463f4c09f84dd031231bc13c84331db722c475ec1e91571382e3b5894f1d8e392c11f81230242085c7058ab903d20b443958777081a1b1424e8ef49c17253c3b58ec71c9608fc76c81230242085c4588e0b055637b42064e0b8eee382c206894726563bd2725c0c304b1356655189c7159e2b240cd834f1db5253e090876b00be085c15f806f1ab20b249d382a1129e07a41fa8ebc9ab30484091806d00d22174037876b1d8e09647888ab91ab207a4168832f0246008c395877707660ef406f918b1c561c0c2938e4b0a593c460378ec70242046c3b582bf11623c4415582af042e09646f6805f11863bbc75e4f1180de09641978121024601b4034885d0046085c3bb8e0b077a3d9a705cc6f09ce402413a45938b2600a26c5cd8b1c153c0e6eb8db19c0e0a1c6d849ad8dfe1c1c38589ac92af165c4ab4d319a6209da3b5c76b1def030c2094ef59bda3a9c36f476b80460ecc06182d904b2046c036812300d20cbc207876b0dbd399e2208e66929f253c874476b8b2e0fac3b54eef886222c2770cdd91a96054468e4df3a31626244584d259e2234925f3cb271be6280a2d8cbe70b61331628c85230a4a0f0c6624ed18102260a73dce9d025906560c481951b1135f66be920b13d136b657a801900363ec26cac99b011a280a6c2ca1120662de2205c06708152f7e128860b047516be34e88ac83f316bc0fc8bde9a67174436b4d1781d6065c0c280ab005533a6075819700fa00aa663d1870b6524de03e893697bf16bc5ef48f791ee2d92661c0d512192c461c6838f0a46448a519cb111466331c1d28cc294670e9c1d58d3293c7278c5194ce787d6065a5f5c3c10dbd29ae1748a6a90731ca401189651219009e0138838942f094c50b4be79dc20d6a57ec07f032d28be84b9009249d009e770802692b300cc66849498c32252405282410e5241bc7b187131b29252630c8cca913f19ac93d8e7b03222f9a441cc8f0a5e220c57e48799cb639042228e4c83f307e4297483199d22fac673472d92b239020edc4e118760d42043c087108a227a0dac01b0e5902966d680a503b6345c2b88d850c32096c0da83fd018220c47aa8953145d20c65278a4514ca296c4a485d91fb620c4049887914bd076e0ed80a50e563b443468f470c2a096c8e686d30b993b4605281db0a8e183c7a3825b080638c42e541db83b636b628f80a503621cac7848f551ec61c0c66541db814a02b47aa81b112a604b4083929d03b536167a380a49a2f02947a38c4c996327f4046899894d7168435843ff89ee0ffa236c46d17b1295e06c82768c03042c4d686010e0e4c0c8ee4a2d83fa3dba33ac675039a3bd24d7c03f0e2125767b88dc49123132c814488780b20efa42ccc3507e520a64ad83f28b7f06bc44845838216422495581d68af707047dc85131f19083e0e58250815b06047d740a5814a3e1c7aa8ec704a202b4346906f1ec6332c113857b041e368417a8a390b06096c11288891d2a1c846d145839b42008c2df85670b0515ee0958f551d36069407c812d0e063c0c6d6420f9d8e0944056812b0d1a332c1138d411ec641bc0528f871eaa083c12d91a3044a3bbc74f8e9502160bdc3908da10ace28e48fd847f135d083e7638251015a04ac3468ccb044e07147b1906f014a3d543948dbf0e2619ac74f82f7041e15ec2c1cdbf0cd6)) (q (ReplayFast.packedGroup 6 0xc2c58140cb887a032a144c1c1051130ae7fd89b8945f16dc5174a41810230aa2f6c3b31cad0c6e18d8a40818b17b4062492d8e5624b211bc59d046d118e0e18462972f07045cb4bfda44629e244dc88517f90a26040889a81930a240644d118e423442434c02310d10bae1758b208fcf271c55183130fcd30262ea85d70a2d2bde3378f8a949726e48bd828293af302484b49a190e6059a180c319056e0c044eb44cd945226842668a2686370c34180831b15ed26ce4d98319061e292a4d9c9b3061a27c2320c0d522f619041394db9a19e31026becd7d241936d67d98dba9a07008c3bd8d0288df11bc0cb4db1881e1b7c12a4c419eb60efc85e8c4095fb288c50e8a2726a2268206ec27704ea03747b74307856e2a441838a1c914f1c9426b88a6944302345104237846e465a4abc95715fa4caa553caa71571362e1e1917b0212247a6c1c06910b935d6011887d01ee3d1c10b8d75022e01a430982589aeb3f246798955108934965608aa105fe2a524dccd251aea26e46a54d75851a0a2c6ab4d259b7637341488d489a4706940858f1900d2184a683c06d00d200aa4d6c6f71359340e207888b87620fca33ac5bd0b8a19d4445496d834225b267ec18906a133de1df83f5072933ce0d883f5110f221c0964ce7a1ce2112656cf9d025601b442248e191c23b7a642c0d904e531ee6eb919f1aa50a1e14392269847404c02c4bad9846085c02c854f175a47b42e3859503621cac702825923be45841978f5b20361c0c11d4c2f9e9a37fc21e8d56975b2eb402c4c23882601646119309075e103c36f82589847096419785bd004601642a783b71d1d2eb62a780230b7a1c842a58c7a9747013c2e04a25944a104a339cea70dbe19ca5c6c43d08aa394a552c1b121792a6654c90d515492e1e1d79088970b35dc74384491cf92df65498e9300b928961d78a2496eb38642308e1a8a6b035c29a462796fa189c7204b31a3c20fca576c32b04e506ae0d5816095a70bcc3808e2295932b241d583a71cc92b2667e8d07073633da46fc8df04e92a7e139863705e92a6e3d288809527008c6c58846919336e44644a3f9e561c4461780fc8833241420c49eb8e5631ea4ecc1671eda286a4bdcc0b1ae923965498a9f05fa2702432caa315e60c0c4f5482f9ef63cb4292897a8fcf2a8c8bc8aca8be706240c0816086f745e458a42f1855a0abc13c842b032d0b6e47282f11c260b6c18588e4850f137414382a11b06077c6da416d8be643841bd816c8ce73a440e8919500a60fca2f9c37b10ca43822c9c52d07523492057c0ab015d142e55089e906062bc221bc2f913b10e0e06c891a86ff2bb458942618dee1f9a035c8e316e9016602c82d700d63a5c340868304c2008c2de86d30d8e2f0c1bf85f308190dfe2de854d10b6308c72481d9060b23fc4f2406b85ae016433d86810d0609840358e9684df0c1423d8aa515320bfc569406b877e153401185bd0da61b1c32780171e62477421584f707060dfc0c1816700d6142c13784b90713358c66f426f9f8a44d212fc6d31f2903161c4867280d710b47bb806b096101662c9805905a2097c1308217147e031411f882e818b09842c9805904be28fc60582d103a64d5c130859300b2097c51f8e8911fe38ac10b8249018a0304137872b086e393c33588f51cc528fe01185c50b7a1b4463d8863130e162448e8561159123fe60c8c31074e0e945d645939d8e0164168825f0046085c2c9823f153620be19784130a12141c2068e891bda3bd47158f0b0e051c367c18ce68b27164c12f850700b20b4416b8261042e1c342a389870cfa3a2448e89e503b11c360118687219a38ac8c586691a4639240e98ab5244d164e02c82d104be12ec15f8413018203141378547130e3a2433e891d03b223fc4278a3e84df008c866918b1c921d6c13781a6832b0b540ca8d890942245202cc2d104c2085c02c832f0e1a164c753882f0e560ec46058687231619ac793823a905f085c753823f047a20ba2c9c593077d1c3602c823d047e0cbc12f80230b4e0afc2e285bd0d963a3c27982310be21c34877840e961b2bac093470d8ba6103c0d884d70762236448a8b0b13fa2c843868b669617227c6f28df9088a381a44fcf23087211446ff4143828609ca02cc05908064d5a137c119032d016612f802300b2151c34283b10cfa15fc5868b0b0b26255426f8c6f23da060c3828421113e3dec1374b0b961a01642bf867d07621a142a3825f004616f436584db11162c2c0c581830e1e058464281ef1e5a18ea585c02300b2097c3658b0b09e52c3602c857f04be0e5c130802309d21acc365888b0c3a2c342798c1918622e4c6248451161f00942a28fce961b008c585c60307f24d5a02cc25f04c2008c1df918b219a39242748c0b0eb63b1c12c83f90776030402c8aea95db0c3c4fa4aeb82be05740cb48e191c23b5220ccf8b093e32b420c4ac9983230c41d3839917452a6e19785c50b7a1b2c3908e8f10c624642c44a6983be2e62417ce0b04b11dae6b18cee8c8318dc84b42eb964e12f45924279832e0bac13c46358d464e3a27ec17d0a1510de1fe842f9bda096220cc9051ef50ce621b841884bf1ddc12f42f194d22c72171cef504b1097e16b825f05c60bc463789bc85e305a40f780d5042e1daa12fc42f05ae0bc47638261042e) (ReplayFast.packedGroup 6 0xfb486e8ed726cd164e03388650d0a19f408c8059035a023e6f78219018225a40cb402d8492164c1fe806700b221647958119035a08fc432820b016a08640608711032e00b48d185b71bd2074439587b114660ea4047915926da25a2047ccf919f62b242c6808f0e9a14b441191128f630dfc913459390b204640d6823f10ca019c02c80c10492034438881970022005410c88ed23463cac0e88a410f6238042c947b19c2a3cac53f89f707da0e4c2918569143625a40a487210d0213843d849f787e61c048c591d110b614e40a484c719bd21660d6823f10ca019c02c82bf217a049c80d8f5b008204140838109049230a442c83fd0e560e3c52b89f70046086446781f7148615c434181e911622a8c4e38acd144e29f2521d17f134f10dc91348679a5e2ab242cc1ad024e406c1248109008242f443282bf00ce219c0e088cf03ee321442c89030d062f640f488b1155a2a8c5658ac708fe410242cc867035a01040e088cf010a07dc093901b04923d6c08290bd10ca019c15f8a43134e2ffc5ec918b0a4a2162433c1ad024e406c1248109008242f4432806700b20afc05a8d230046233c6ba8d0312061a0c6678bd9194a07a420483d1150e219c6974d03835a049c02080231aea233c084823f1eb630a447683d1071313841c448ed80ce219420448e596ae2ae45448ae716c24a7c476443791ca340c1878436934f0d442708d63134e33bc583837f11c615dc742486585ae21926cbcf730762474a53fcf2d1ef6052453f486587f2100c037806700b206b411f82490182468c43286830d0a16142bf8023043234cc72384e90d5222140b68d631bb11dae19c876a90cb365c43290bd01a21c4400a8219244e14b4700c66b26ce3d5c39088771c9521966cb83bf057e008c10c85b7244e219408c8f2b032e4db48eb89690e4214b2432cf5b00823104467852523c62f644f0835111e6213c2708e0111c62192725c6551c5e1802723c57f242e13ca6bac1191ae9390e0088eb49c530ce47054747808a1d1a70fc219112e16dc82d83509c3708cc6ec4e1987d20f6a709c3f307b7020c1ed842a98e731cc16382c315bd384657182c51629279e3528aae86f7279c073837a92d3020421585a112d10dfe1bf8aaa9c1f01e41e54e0d80ce308a5a7ca1b04310dee1bd8b4e9c1722c455c4e058a5214842c44ca5994a3cba697d2a9199234bc6a741bf837e016c01543678aa20d9a6f7d1c90fed36ae1098cd287b712bc1ed4a4380ce1022515c2c7058628aa4fbcbd9134a30ea4d4ca4313520c3c49844b18d4612c24f3c9f72406279a6bfc4e9096935d602088449aa305241b042e781b20b9c48d4b35966a27c252bc0d914ad34be02387469a47041c9ae83930a522112681d1e513cd33c637e9072863f252c18f40659b9e019466949e394723de44f14319861a0c644f34bf395822fcc55e4065806642e40324c2b983230c41d38b988e8f01940198746934708640fb8c2a863f0c7c4d14a5794ae26944bd4a65894a101251bce5d19e2077c70f49a7875234824cec52d148a29944d5899d14b50c0e51b8303134d33fe66a83ab1bcd33ce0b6922699bb260c27944cd92960c7c2664cdb9bee08ec6f691ce99af1b7c204430186020c1a513c5db19b5191629e8644871b0ff49b3838c899b0afc2668a27109e0b6450e4c77a0363d6c4a98e2b2316008c0938107217a07dc1798c770a6e333c0b587210a4a0e4c9138cd710c12a7e54f8cce99b7066c0494cd781de285a662c9f31e1e34ba656c54f245531ee66e83ab073e335a077c0ef181744bc6f740ef873e0eac0778cfe977b1c1436b4b81832e03645204aed89f635fa56bc60b12f52a9e77982af25ed27e64fc8ad68e2f1c5c2824a87954e10a252ccf031d4631ea4dfcdab1b9d0c7e18f89be93132c8452c8b26886b10d41ed497b95da26224a6c62304a9246601482d90f052386169825a8ea71d4c66d48db805217323d8ccdf036e489c14388db02aa273a3adc4eb09de13c45c04675a02e331486445bb80d2233a2bec01710c624622b6c4391aa113262be856d077d118e7ad83ba88932a843d88abc84672af455c84c91581072e1198b8280533b1c0e580290c2a19ec3418681004609643ad832f243e25ea13dce5b1c9a11246ae41cb805218545d6418d8302063c4a68128805300a407ac54f22c23afc036812a805300a401185bb1d8e0964197818d042e03d42a6865725f6302c8f690e70b2a392c1ee8cad19e6253479e40f5804616ec7638259065e063410b82a3053e1a3437c80f50a8e15fc27e89d704f6392a014c0230b763b1c12c83e3039608b40c691a10cea4d3c3368c1300520a644704029881e0a8c34680fb08c6340c1e9802893af16f453c44fd8b2e2a1c873427b8b8e1cac702827b201240f44eb84e709f9063676380230b760632470c12b076638422ddc5bb0dcf183c373418d831a153401188e10b7a1b34431875a91c33a5c0c6475b80463a5c12c85bd0d8e2ef20c6c6151d8e008c3ad85bd0b8a1c840c6475b8eb609643bb868d0b0a439c1d88e0c8eb709643468955004631bc45f82170eb623840958cb71e791d6e34689550b0a31bc605802322c21d6c3958d7511ae139c1de8f5511351d6e27484df0eb6348c44d48e18fea19b447090b709d2137c3ad88af1c5137e6766932a9607))))) (q (q (q (q (ReplayFast.packedGroup 6 0x64409681b31c1a433c0ec81c50e0a0cac37e832911fe080414d808f8dae023a100c8ff03b207141958329134d06ce00a90cf077e029e7ec90cc802b030c00a402b8e4a1b5a00ac02b002a0292020c68d141e197200ac1ad005604b40848f191eaa04ac056822500ce010405389031f5619c494e8bd9002a03ec7028855035a08fc124812d021204ac0d98657053244848bf82db1b4a279470b41b381ea45fc59d40f5913e06ea00ac1ad00563c640568041044a04b403380a712062f64084929d1eaa19c40958fab047e092400a83fd0eee37bc077917f0376239432988c681df233436483dc802b00ac0d6812b015a1c4411f8015002204b4082804100ce029c481810904ee3c645ec8f550ce2019c7188903081203bc2a3877b1d12218c1f9891d1bf103be0338e3104322b4c10440a7835a00ac112812d021208fc0e88cca808300ac20183f900820edc09580a701f609240d6812d1e323d54033823f0afe1614011885501de085c30189d719cd03be0118733043213a42db81f703f620bc25985130672358c5058dd8814f06b40968109015a3c647aa812b00ce1c4400a823f049215fc2c280a70b4e180c4eb90e718de3e342748bd91136292c19c8d631ab1029e2c282190b6e029c7dc867f177622fa053c7f5155e13a441784b3036501061fc84030056089405681ad025a042478c8f550256010407a8fdd047e14740e88bd9014d010611281ad025a04247808cca805b283c99f402b8056152c061802b040201040d692f106ca0d8c4a192512026004428c851b0a3a061c0c7810b0212342c61a8bd901de0b4c1218ccf040a27cc01640ef8056080402082d706c6146c1b28011035a250c28c8d0b0212061c28e92f100ce333c8c58e2b17ee3cca016cd9d005a03bc50f420185b20b5c060802b075e0fe42018041057e06b403389af217a049c7ad8105021209441008853111220fc17785190a46149467a8ebf17b227cc0088afd07b21b041a88d6309c2291c6ec89e1056e11ec5244201843600744d782010456149c1238cad19890c662a886811c5e27b2123c2bf15fa489c18f87211be638bc00b42019e6621d438092190bde3444294404184920b5c02040a7843216dc0534041805606b40208189135e3d6a020c02b035a08fc06089af032e254c08381d10082383497882191c5631dc5578cf2808306b401580c112a6065c083823f03a204143ef89af08060fe40208ccf02d632141118d7f09d206ce263852d1bb10106020855117fe3afc00883d7014d0106011918b1c5622c417980411c922aba020c4e902da386a016ccc91aaa077c6a284dc8057030c0d680670056010416b890323461a0c66781b3018200b41fe82011e5636dc8bf4201a17a33345ec8ebc805b00b4015804100ce0b640d980c123460b5c0d68903199e1a1433e8683057e091c08c8f2b0402065a123d0bd199a2f640f48ac714462b2c23f87e68367019c015804123460b5c0d68903199e00b43418e31016a06cc08c80c10e22065c0088e69149e27cc4918cdc840338c4204923f1046384a0d9d0bd20363d6c3388bd903d22ab45a5886717de4aa46a784610a8a37fa020c2d9005600b40d983fd0082468c16b872b0eee3cac100824707520c7c9248bc91cc5091e16b87b084031cac0eb8ad1181a14642928ecb1c9d037e85f80df225101060d983fd005a094410d801d005606b403390bd024e3d6c020915f119e4b9439587770402398c9138a39145a0c7a100c10904a2086c00e88530e0644946ba41b3818200ac01682bf035a080408c819723460b5c7958247075213341bd8721036649ec9b3866b22b23b5a0d9c1b306021a945ce8289911a0e4a0d9cafd036626ca123c067018206b40cb91a305ae0afc123828924f64d9c3358ea722b23b5c913872109990a26128821b003a232c4d48cc50632489c0eb822f0a32148c2038da2848f019c144824687130e9c1d28ce086f733e47538d9c85131f844298d9c840306b40938f5b02124b9410083a9099a088c6678f79060e47ec51e84810d81080615f81ad217a049c08492e5020a3d6c10082970d02278c913893111121c0c66286c7267d080610088cb1dde2cea100c24715660c641bd8d5283b73b2c343402b85ae00b401583f90806030416c80671c6e06b40ed81190e2203440cb80110402248c2c2857f051213ca100c251043600740338e370ae21a0c34285850afe34cc4f9899c83b7094410d801d217a049c7ad8041020a042446786830cfa1a141c48201010a07f4115827314da076c714438993e6049c08481051eb60afc57e8a9f116100ae16b83f9080600b401580c105b23cac1df8067071233d41ca936708d624421c4c1ad0e22004408c81971e560efc033838910a6248c9b68565176a38bc4c145659eae14a618f9226871309440d68119032e3cac03391a31e023ccc43a8701231639e48d28bc326ce34344b1875e805706b401683f9077e100c03390bd024e406c7ad8c411f7a041408385250a5215945ec804100560b647998085014f0d441c4402d81860b5c016408f85b6489a016c86500ce01640d6823f10b20464016867d0d0a029c1fe808e814f019c432802d035a240c42c8f2b047e1a1433e86831c620b6408c8059057e164c05391371c32208c46c83f31ef61c0410c8aaf143613a40a4876a9047) (ReplayFast.packedGroup 6 0x104a2b2c5db13760fd42b2456d8a4e2cdc5288d7c8acb149c59b850b1afa195c197802305ae4b8c399868d0cd217142de8bfc8a17142c2b289db05f2270a2b2c2fd061e2a522afc6a1209d14a600a898c8a4f149c8ed89e88a4f0c5c98b45219ec641bc74a4501829e26aa27ec24113c913761dc85c0899b015c94e44b387ce0efa224c6a1204510f61009012884718bc14c8d8a88231b745758e991779102e2a1824288131bdc83342478046091a203c1a500da360a0dfc1bf0b0a1864877820f802a104a100c015005106fe2a58619037e080400a80290fee3f3410741bf9d8e005430c8fcd0432008c12c81f50456218c20d857f0c3206fa1c9c02310e22ac21c6c4ef09da2daa1c3c8571c550e160c78828860f0dec16c8384821b02bc183810c86031f8418043858a9a151c346437b802a1e0a1b5cdc71b2238221b3c01504a90cb67bb8338860f1c1c9c083f2860b37b4208430383423aa2178c2f11a610c060b480a313550b4e16984530ad90b4e6f1843d1a99000e30f800b00061114211835e859b05ac25a908c85770ecc20942b7876637da159c60d194d0a6e205840884c3005412d424f813a3d4c3f2874e848f21c45574243806e282481f42258f26403a107c5c50b12157c390821d0d8e1a2a103c5fd251d036e7bb8f7b01b604a2102c1c10a6e081c10280a9123d01c6009801b00e108062e180588167012c05941d38c2a104a0dfd0ef082506ee30a88e10c2a06ce0148c22835b0acc0e941538c2a016209cc05715a1030663d8c0a817f168410240a38146054c69f40a39aba34b40a88e54812327bc59a40878cd63d5a037c2b706020c0c18340658daa29ac10e402d817e293200ac0c3035a00b40c8806f00ca06cc0ec832d065e00541b38304802b0194037802d1f0e082c0d68191036600540a680b5072e3f6460c8b93183e02445db406f805a01940378121131d01be0168c0f005a01940378c3100ce02d486b8f8718320164100406fa19a00b2032c02d03160eec00a402d818601bc0528067005a01948d181ad1206030400a824f1a6204ac70282250e96448478c8bd9253a43740968e9d21ae08fc76380a10432021c87788cd149606ec07a8c7310622ab2050ce311c0a151c9118e8910c62472043c409221a388c38086f910b614e2037c067005a01940d689030182005476382bf0d06021c0cb8127161a04ec09c813f01ee435c3bb88a31f1616242a3829a80cb00b400a81ad00ce01bc1fc80650a9206cc0c381070046093c0438d05014a08fc2bf86790cfe3e3415d860303f60862032c02d07620edc201806f002a06b40338065014a0afc71b80c1010e065c0938b0d027604e409f80f716fa228c0518243053623647964087802a020608c88ae80cb00b41d8840300de00540d6823f018201945498e9d2346365a032c06f049200541278023047e00b40d6806709762c340c38105020e042c08488af1f36341407b81190afe161437c8065042e13f404340658fea08644d18aaf03ee06ec032826f18e610a2032cda50891010e55e823320522a82016c0c304c2091c9288015048e03e413081ad008601940608081044a04b478c839312b600b2040c261002a06b408c891f032e04fc86880a105b24d9c0408cdb04a101960218015048e09840d6806506f6005407980f7035a019c08c836b123e065c09d813f01421ddc16c86810cf609447608cd68147094416681d28143019c02c82191c5e0b4a032c015031202840518d0480871a341308015048e03dc079820f018206b408c836b032e0e1416c801501ee03cc08c836b035a065c09d81bf123e06b400a8a93008604fc07c8067016a462c79986ad00ca14ac7c54385802a04fc08c80c1123e0afc033805904920b4c291852b1f160e3414d420f802a091c0d680c1041e0dee74d8f55014a08fc6148cca841f005407b80f3035a04641b5819715262df41bd83851df6083a1c2c261002a03e407b80f302320dac0d68197027e0dec48f82bf1c56236416c86d9122a0ce451e90ed0a010dee08c8015035a2df448f8067047e016416985232346074a032c339147a0ea4032436b94e62baa130c015035a0fe412380f904c21a347ec8887077e146429285690081098600a824701e603dc07c8403035a0b6408c82611fba3f648b0851b0a4238ac3b2891f032e2bac09f82d30d5a4a044f9878505b729846ec4261848e046416c801501f2468c20181ad00ce0efc0608ea7123e065c575813f15260e141c38f2d05b609441b589110b9a19ec130436b80460afc14d808110ea27cc00b8785244d0b6e00a813f05b20afc033823f00b20a6c340867b05a608642ce896885a708fc5a7429b86721b7447b8cee848f491c00a4065867228f4032408f820a29c2040c0811c5e081a00ac08f1f0e0052047c0c3011e00546188191035a019c05a812d219e435c60c805903660806652820108a23122100cc1903b22e64615874683671a0c096408f818600540c881ad025a433c0d98e0d24a2064404789450401023e47f81d9038a1c1419586fd0652023a0d9c1b3035a00540c8812d219e0afc0ec81c506561c3c37e832d065e0ca4033840307f20ebc02c90cd128a091c9b2836b01ae10cc10c910f1322489c25d8f6b1a79091e79586fd03160e5499f8cf11c3e13820d9c015219e06cc92881ad002a)) (q (ReplayFast.packedGroup 6 0x1f2a135c45908b509a605389a51209082605389370411037606e8fac83b30764168866d04d6283a0ecc1d91f2e09c43178268852b3b1c13042719d8e09c2135cec700f909a632e85491d8e0b4433680151b7e096a0eccec7014e09a433682d104c24a343948f9704d646849a7810907c600540118d930cae196431187131b7e04ac30788e703b2223c5d186ab09c627cc9b785ef060109a633682d104c21ca47cb826922d21a2a016c567005909c633682d1002a1aa412d409f9f2e0b44336872b269e4a443458f0904e22332016c9ab013e00b20f7c0a70e0507062cc80150052173a03ec0151d19019603281c1045601f20e0c11f014e019406a8295055e07042ae868510ba0fc40f78119170101960538685052a13cc66186a500c907be15682ab0ab64782032c0a7052a035415781ef19862a9c03241c1814e182441c407d814e0a540e0825100fa0b3c19f8015190a360412a485d814e07c41158cc290b306640cd85288933029c0d2849890a735ac593483f87ce2c42418c29b0af60fca417d10d166120a622884531aad1dce0d2885c80170544005473d84263cfa1b8c0a706e11cb60538f388e1726f43e5464b8e5a16962d283a1073233aa2d2ce3d074e33b228fc5430ee620b21adc54306b5116e22b8d56869347cc1f484d705350286053860d01410cbe18387e285170054737427f84fe0a2c6a3432b8ef62252194ccb114b907fe1de81fe83b306946944191802a0bec20940a78322029c1b2832a83230cac01e8b99065230f40ef81d883070d2403c873c814f0cac1db83b90322060c053812686570cac1948f8702a6147a195cf87065230f41958a6903b10cae105832918320cac1978c1f176e00dc10c910d01863f3461885f5187a0e941ad87ad1886309440e870a86530cbc194801521a504462b1811086371bec34741378e3a04da03bc0770635110e109864a83d716940f5845b08863a02411cbcf139a327422c8e868c971ae42a0864a8ff3030c1cb92530c4d1f8e2cb87e28fcf030c76c85ec85630ac461447e5998236ac67147e18a5e174449286da8f6737ec75f801100263b92382c0d50f960f0c51780af0e091b5e28386cf09d115ee30584128317062c2bd41ef83de2e421a5c34b0dad15762ce855c80071514001470b8a863b9a09cc70b02711c1607c8d8a84f31c1413c446d82fe11b2065c3a101951dae00a927e89bb1c943b542af8e0e0aba1c2c0c309b9072e3838384815702ac942405380a6072a3c9c1a3002a25b231bc27d1be516c62a185b083f3008c0fc457b82fa3b5a13cc63704f111b60c7846c897f15242bd44978d2e12fc24b478593f234923b5c6a31ef91d9601181a51341009e2c780268ebb00fc7584749860e48aa3a3cda51b7515f6390857d1cd911d600a81d2872311d4239856907211ce66c293108e6b1cd438e871916f51cd65948715165517262a680290b9116960f58b8481d33d8c83785a4801700d41ad87b30eba090c00580e88e67030c014470f860e172a381c4f301491bf62b68250828705ac46f8f1f028511e6023873921bd0e8e73b8d09074639fa210ce3308420fcc37f84788def3d1c20946d7837a3012224c5eb08911aa6394868a8c83414490a841a8c67005412c461797be096a18dc0370e690c6600a840c8613005497642fb834a0bbe7d182d283ef005416c81f685a7069401183bb2146341c7ad4237863608dc5548a2905f62a7211bc6b30f0a0c2418a8a9083fb0b4c9b941f78162096205fc0bf0f5504f616c8260817f02fc0fb8119065603dc01181a501e604f40fe8ce905a2247c0548c2905b2048407c823721260bcc37f87011c5615bc18c83bf244e45fc5a28b1306222aaa11bc2d105b2048407c81a5002a333c74f86330d0e1ca412c40bf83ee046448f80f701e602a416c832b002a008c33e82590ff2185a03ec07d046e02fc27941fd83ee0b4407c82ee83ef04f419581fd03ee3a4c38441f783ee03e474d82ee83ef0694195813d01e603dc17481fd00fa07dc49480a485d3008c026885483fb0ba40fe40b3802a02b403e80b285df04f432082ee85d303dc079813d0656069400a802307c63a6c4a98057015202bc5c190191ec6425a0fecec701ee03e4079813d034a005401186d70d5202bc31c853705d21d2489081fd04ad0ba61958e9f04ee190437c85250a3a18cc04282e88d53008c09e86d7065628bc3548e9f04ee190437c85250a3a18cc174c41b05d11b5e39486d705e61b6674f895e8daf1fe47b146a9827a008c1798f630d521032174c16b1d3e09dc1748633216e14e2301cd431b791576115855c88df11bc10e45ef91c62972178c6d505e117062cb8a0c8b2745744dc44f7802a10cc2168f8b00e242f20d6c6ff0dee13dc0d642af8dee0abc4bd456d8b7e09520b8c47b082e12f40b88fba8a4f22d412c450b8a16149c59b856d05ae1cca2b6cd7d0a4e2cdc28582d7004617142de8e6a8acb00a41c9443d887a01621c9c657048e2b5205ac0b5002a25ba05ac0b50a16149c59b8d7d00460e4c2e285bd037639aa1c9c9e9016a15942938b370a160e4c39945658a4e2cdc28586571afa008c2b6924b0812159456a456d8e42195c2e285bd03762c6a2b2c4bb1c9e0afc4278be6872727a40cf80b50ae20afc2858527166e06ec2b68b07229e024c4fd85650726) (ReplayFast.packedGroup 6 0x1ca042c01500aa100492c808501ee03cc1c888f70152005402a840104a90e4604282578232045c0524203810a03dc07980f9002a015420090ef00463f643959349267e42cc05f83f525260f548688ec726ce095c0838117108a080c67b822b097d095e47b80a904ad054e20392fc813f0b5c43e408585f601561c882d702a601541c881210eee136404290ef002a027c397860b00e21c4436a8edb08174d24396409f8722027c09e415380aa0e4409087aa813f0e44042815300aa06941c88121002a1ddc03884d9010a43bc10c840b0a5607d427b859d0b420fc400a872b013e0b6416b92ed11be07a41fd8637155a25fc5448ac3151e2604551440b834a01543bb8219072204847e9811b09b243bc10482410456102c1f889030d61102e0d280550eee08641c8811b02423f4c104822b09b2021487780230e5a154c4f543a38dbe20ba1c8c055034a0e440c7804b025203dc76e420380460f5410188448723069402a877707220cac42f439f9ac20e7c6b443918046003c00c810711ee265a195c02301ee045c24c4085a0da015602a877680e714dc0cb405589b219bc05f80730722015419890ef08c603e492880850f2a0e8a042c40b08c603dc07c84d921de069400a8023015a04b442a81070a0e23944a4840d0df21a34195808507e5102e231925102ba03e4039839100aa0cc487781a5267e223c1d1c7850b4901ce23190ef017e0154198807305ae2ad459e809f0722069426c86fb01e603dc0ae81190f2a2414054887113ca2dd2039cb3d21de02fc39583a30722069426c86fb00aa0cc40a68015004604ac056812d01f203dc928810712922ad429b88e5081a01cc195840b0872249a205ce511c7e102c69543a39696015400a8995033e43bc5a880bf013e2bec57187891be22ab21c8c4630722015419881a501f203cc07b815d24a20e8c2338119120a02a487781a5017e027c55a887113ca3872233c055066243bc0d2814d002a008c056885500e602fc4a48ab5081a3904696832b1cb2102e497840a8747057407c90ef034a008c1d14391a1de0694011846301f205741c883a3911e19c428c8523267e27aa1c8c46324a2192c02a833101f243bc48e405589b243bc0d2805505ba0e4497f92fd1eb61bec084846708fa0d8c87580ed0a32223c1d1447da1de136402a82dd07224bfc09582bf25fa04242338107034a1bec28382d7017e239467c868303d211f45514467962a2c5c58e8b1915b6119c05f8aee8723069487784d905ba03e407b9251072222944738b130c96247605f878491cf04b4083802310aa02b4283883f11ca478c052439189b2239c1c8879491cf03cc07b80150046069408c8905015e494402a82dd081a186467c8b1280ab0b7402a4795834a008c08c80f301ee057447b80af071f03ac1c746fb9e5a406c37d466f834a0e44337405589b201540f7810b08ee44a457b92fe88fb2ccc5968b2f15e61e5456f405589b243bc0d2847d0e5602fc4728051020e0154482447da6ce13641c8847d0226005403885070e210e460858023034a4bf448280f301ee057402a80af11ce0e442928f8a88fb0b5c23e466f821611cc23b866f09ed11f645281ef96422c4c23e8b22810b47cc04283d303de1aa4333868a83df1ac410c81ee86573a5c637832b0d1a25541f948a589b2008c0d2810b1e3224f407c80f301ee1c0c45280af07223e2c292866f2351246e08588c31e31245e1fa83b1076636e23f0c85b0439079e3cf876f00c615dc0f345b38cd2488206fc10b03620f9c1f580df032d0bf64e382fd152d15be10e86a3117d12a602b8888821f19ac2f88f5906fa1b7c08784a922511106828856f0fc107ae22081eb1ae6355a220c1eb170a355c2208d70885f3ae42d942b18c2a103410b82b1085d180e3018de68563092c37b40a7814e0ac218dc0a706351f8605387e0922b029c4e9446f814e11ba174c0a705d1190605386409223029c4c5490d814e24da290c0a70a41133605384cc8513029c14442f1814e0bc2103c0a7040d0b9e05382e6920b029c58640ef814e03ba47fc0a7190923f60538956832b029c0ca4419814e106247bc0a715d518de053863691eb029c51f4383814e0e0a386c0a70e1923be0538e489107029c44148ed814e36b2473c0a71a2d11b6053846c87ff029c1ff48e5814e2bd2300c0a70c0123860538c3a8ce3029c33841b5814e06d225fc0a7097d036605380d891bf029c71748cf814e2f622cdc0a70b35232e0538e34918f029c71c48bf814e3bc21ebc0a707ad22be0538e949147029c536489f814e2852424c0a7109122560538d88911f029c61a488d814e2f22444c0a71819221e0538bb490e3029c6144867814e2a0a432c0a7127d21760538a7880af029c02b4839814e2b92314c0a70c510616053818481d7029c07547df814e2232328c0a70ca1164605385908f97029c49544a9814e12a2388c0a712411c26053891a8e07029c48b46fb814e245236ac0a712191aa605388fc8bfb029c47a45ef814e23ba2e7c0a71e75159e05387108ab7029c3ef44f9814e1c22279c0a70df5138e05386d488b7029c2fe404d814e013220dc0a709f10fc605384f287bb029c20d4301814e0f72068c0a701a10876053821c832f029c0cb42cf845e46ca156c0a717b9062e05393670cd6062c54142718532))) (q (q (ReplayFast.packedGroup 6 0xa3c969925118f90c1e106807718960ed421d848324a2035c2438c71223a0c1c7568631210d121e278858d07921ed440d873d18c5120e619845517ad10ee228845d17e2035c21d803706aa150427884830a0e121c75d8c99093a47cc38844878d72319a241c54109e213b42758b7325ce32641e487cd0e9a3aec87a86b315b110ee1098c66876b0ed421d803708a24b1465143b5a4a203b41da8455194510ee63c843b18e9115e27784eb16d9012627884ef00910f3686f8c88876b03b45f643a1989601dc226845725a2494463c432f80f213c427687fb0565011e27884ef09d60e8402392c106e90a3664984f126360f9c5d883a7168d08360028c4480ef00146228077072e312c27884ef041a0a3460d83b7077232446598baf008e0dd43dd87b90fde1f1c1e48c9f065e021c21d844d1fba32a46fd8cb8865f32cc27784eb25d61212146c3af07623202106c077072e312c27884ef09d630cc14683af010e115421d844d17c231d463e830718e20f2410687c8860f0f9c9738eeb22390a366108c33072e13bc27590fb0f7608363f7848a8383309c61c87b31859028615e835a80ef01dc1cb8c4b0a8a181c27884ed09d6021c228828f193212745ad83f516e5021e275807b07ea2d9203dc4f116ad01de1cb8c4b006e4b240028cab06b61ea439b807719120ec465481c1194501de1cb90fb057232a41de8ba8800b312c03b80050142021c1068615072e13bc27583070e922f442e58bbf08a2165c2418bcb0fd61ed403d420d80ee0014106828d0b2e1c3a146c4f109d60fdc2008b5c841b312c05080870a8a00141cb8607184d0706228828c8143153c002839700ee312c1d783b703821f8c05041c1876e0ebc2a7839709e213b427784eb041a322c5e38c9100f20cbc24187eb0fda1ed441b807b079a315428a81c10d661912197c45522c22f92106c54f21b213c4277820d21f60dd40238bae841b1eec3dc87370fde1f1c40b807b076a08341978c5a841b155c10643b598b20cbe30a8748841b14f42a784ef09d6120c2bc84550bea458441e8bda814313bc2758c9f190e326487d87bb0fde120c22a916117d1021e002839700ee13c42778307010e0ef41d88ba118da011c1ba87b90f8e183441e8f0718a601ec6384087800a021c20180a0810f001404380a192321a32043c00500ee019c1fc85cd010e1d6a002c20d2026312c00280a10a8a0a3c31b8bb8851f114496a40a189da13ac5e28c7918fa11341e387c90ffe134c0aa8c62800b01dc6259013041a001460d828f060e15140508bd108a20e64197807b090e2efa197c4f109de1f143da873b0f52000600083748143151431b86070736028496f428f98da322c5e3854508a218da002c07709aa0c1c1da820d000a404c625858b08320a3c63c8c7508764b1c3ee87c700f6121c629428f80ee135418383b51896404c002820d0b16106441c8569051e2f445e68d3b258e0cbc3ee86b30f8e2f8c03d8b97177d162e5f0828f1765135630886d10b990ed630291ac865f312c228861f258e1cfc3ec87af106a45c43228b95076a2f52147c545060e18dc222845119462fc430a85cd235a1b4420c420da0260cbc03b8c4b09de2f2c6388037051e326c26a8c87060e3264228828d193e183487883b5235a1d2436586d1174e0fc46328c5711ae0e9c1068a5489ab0cbc62580771796404c638800517d20a3c64d8037060e3264228828d0732327c964860d21e2325447891ad0d961b441f888d71ef50a3e22b84d508ae00dc1838c99051a327c3068f80800b404c19780771896001414780350b1631c422e8c99051b13bc275828c8b17312c8098077065e001429e828f0c92306a243c61510790ace27684eb25790a3e0028bc508ba00e429e828f0f5e0d741d28bd0851f1854409845d0b9a1acc5e082910c8d001627784eb0cde00145e58bd50a8e183441e8bbf00f62f443e487ef090d0016337858b193e18342a382b3235a16541f88c9918c20a3c0028c648cdf117422a8c788b17162c2a286368b1701e4640860d0a8e13c427690f1056646b4359858b0b2a0f341f887c918be204c14786468c93117431b432f80ee0cba31bc3c70f8645ca26ac4ef09d6151401b835f0f521ebc3da87ef078e3264643839909050af677490fa851b0e948a9802480ef2ee46258015005201dc809821709de13ac60d8c07182a151430a805918663044228828d000a2f5c24387eb0fda1ed43ec883700f64b1c3248c27185a187488e400589de13ac0a784870fe2001203bc0291896404c61c8077089a115c63c4077842e082c03b8c1502aa2ee203bc2bd18c62f04628854500ed0af627684eb0d7613543ff87af17720af460d45bb8e56235a2d2c4ed09d62dca23ec4f109d62d721cec03706b50ae627884ef008e0e741ba42798dfe09e415c44679ec2421c0d8872b10ca1dda216c6ef0dca119c2168b2888cf13c458f84eb07f62c9a216c42d09e22c7c27583fd164d10b62788b1f09d62c9c1fa8b1302de05e47ba898c884301b4034874b132d09ee6a58b8d04f5101e09f81a50216156c38683ef08410f5665e842c85ff10fc5518a9705fe2b3a0b0ce2d02c10e4600780190b750bbe44091b7204d02160cf925e80ab01540d282ef034a021400a8055080243bc46d821901e603dc3bb815d26ae01ce01180a903e6) (ReplayFast.packedGroup 6 0x6ee0c88007000a06ec24f86d7038600542bd41c389d613bc1af8b6c8377069c27884eb16ba13bc5b680071c6633f41f941a789d613c45ae8191093a070a0c8c007177213ac5018191034e054463441a781be352a0c8c0df1772053c0aa8bf481432ee43778151029e3234050914482eb037c5dc8bfb02a232ea003c0df02d211f400280070da605d4002800701be115c0c886d3034e104a0c8c6d300ce183c42481bb0925001e23e84eb0b4a04fc22b8b65000e0b4c06f80cb17ca114c6454007800e032c2758b651682090c06f80a1073232cc30c81908487037c0658bfb08a632d2003c4ed09d62dcc23e83f7072e12ec0a680cb1772001431e86ef0dd613bc27584db000e2db45bb8b7906fa090c6508de10a7e181a121cbb9019600dc27884ef0a860d6c2d686070f52090c1cd8c86800f136c23e83f7072e12ec0a680df1772032c01b84f109de13ac1f3849d051e150c1ad8a750f52082c39b8243000e0dd45f292bf19110a3e06f80cb06aa001431e86ef0dd61b942758bfb1926320c1478b890bf22e2a10fc453193105d61fc83f711b5037e00283cd0c5a3dec10f830b01be13c42758b5d075605d47f98187069218b47bd870707da11da1a4c18909e213ac5ae83f308d61c842564175861613ac10f80df0756400c5828b6501ca001431e86eb02ea05bc3728b79069200141e6862d061613ac4a084f116ba035c7bd821f027e101a1d5c005079a18b47bd80d7061613c42758b5d1282087c25083ab09d2101e43380f7015d0eae1e6821f093e0c2c27584f116ba00143168f7b0d9e0eaa1e6c21f0616037c072800509d6115c5b283cd080e1b2425c818726c9101e07280df0616087c2758b65079a13c45ae84570a7213a43558406879b3c7c2758b05000a18f4375817502de1b946d786a716f20d261a48a02861713c427683cd16b60f3402a81b101ca001431e86eb09e205d40b786e5128e27ec5ab8b5f1b661d8c1858ab715fe0a6497b43cd843e0fd406f80550362251c1e684238cd6119a1e6c0e5000a18f4375817502de1b94277905b16c24be45b88f1f16061d8a10fc00521a24d9c1c640df843e037c3bb43c980aa3caa10fc4eb043e13c45ae421f87ce0fac0658355000a070c86884ab079e13ac4a08457000a421c27c89ad0a9212cc7318b4083870f9c8948456822b153436686110b8d037e002911f022a0fa41f381c307ea0fec06f8c450da6165c97d40df9866032c00280df0872087c64484a301420c0465441c389de13ac5b6811507ce001488f9128822b039408a8005223e0f2489481c28793070c8928a6508fa142428383c926a647cc23743c9800a29942db912505ee18f437584f102ea05bc37284d909ae2d5c4fd8aff16be0d261858762838713c42778b58822b001427784eb03863a7c317829922d20d2408a911f0e0a00441e483cd07ce0fd48528b6c879b29941ec85b720790f26002911f09e213bc1e48ed516910f26002911f09da13bc27583eb07ce42945a98b55094a14244a94115800a3a7c8b4834909da13bc1e68115096a108c1e48b52822b045400243cd800a3a7c8b483cd002218bc2218f7b0cee120c21d847d0907001474f862f22d2110c9088f7a888713b427784eb096a108c1f383f508850f3614c862f0e150d261cb800501960d541a483cc888742945c7442389e213b42778ed516fd0f3600291691d3e0f3408ac115002201fc2118270822b18bc74f8f7b0cee045422183e708ed110e14d843b87b21cac2cd43cd89e213b425a838d16b60f261f390a486930e5c14c862f1d3e070c88f870500760d247318ed5107d0d26466834901dd0f1633f88cd0c5613cc00b439b800e4b0a050cbb9019600dc1cd80a0865f30e41978c268197032c60d412f8a92165c873867f025e1b1c27943b58ac6183491043ab9c760d7e335821c85a70fbc43340cb86be032c00292f11d6a00441af82d287430f1c76990f481970e845eb83ab000a3ad4009800f076e0ebc2758c3f184230cc02380cb089e30b461c936f17fe1b5c24f8b8703be222460043ab800a154486c8b9a87434bc4002435f98363f6400242bd874a14fc1ae429187360a3e15e8c96841b4494283821c800b00145dc4185872e0e9c1cc8baf174a0f9c2b08a650309000627884ef09d60e6424287eb0fde1cdc3d7800080ef459c1e24005989608342a0828f000a00dc962863700ee070464a421f89e213b459f8b5b07320f9c64441c189d6037c5b24077851e0014625820d0a8218dc03b81c10522087c5f48b3b1932150431b83a707322e9c643803b060f030c9294291806e15041af87af0ffe134461c41c19896083414781c10009087e276821e838300dc2a0835f0f5e1ffc26884ed038230e410fc49d16c5070601b854106be18dc3d6881d0f5e204c0e0844318c907061488c64800b0c1c1d0821f184e10540e0828f041a001462584eb0d6e13443ff881f10a2301c1b08b6909ba2d9210fc307184e0e84183828f041a01dc625821f075613bc875906d01da32a41e68ba887571eec39f87ff258e13440e043a187560a3c1d043ab851e0c1c63880df89e213bc5b080df16ad0e862758b64860f0a3c625820d09e20f243e487ff09a201dc1838c7d09da13ac5b18b6509ae2da435c8c62860f30cc2a5906d167630fc1d58b9a851f01dc62583a1060e)) (q (ReplayFast.packedGroup 6 0xa24394868b1b7e18b442b8c8f0b02178420d8379037e087405a81b1110a280c2639028852327a415289e90cd64d9c1448729251a100414882bf1406035c427860b142221dc10e42b3835e042c16c92f3136a311a152c2a5057e143c14442a5802a25bc02f810b043e4bcc4fd42918802280c085887b0256049c7ad82bf035e27a4820884f097627f450888f3089a113c3518ecd084a355c6c78886851300544b78a050cd623641b6824303620a944dd82910bb6026c4fd840d05660f92121c8d906da00544b7810b14060ae44fd92f313ea090c15f82888487280c00a896f0486203c3d28881002a25bc46c836d057227ec43d866b02161c7419892650a160b4c39086a50fc2235a169c3310e3a4994285852d05c20af616289d48487042c00a896f11b20db450182b913f64bcc12189f48573067c38e809d0bb2409c7898f170fa61f5c2b887a51102499415f86bd1362281a152c8d906da19ac00a896f140a06c415289fb081a409c159c91b0fae0afc54d42a58e5606c49b383f508461b12148c3f513ea281400a896f066626ea146ca0507ea0a344fa428f83e2096a146c01512de0a260f3888084d7042c97989f507f6280c121c2df090227f210fc19f013a23047a986e30e9e1f3c82988d8841307c41528ded038a3a9c85388d913fd081e0be8840840b081400a8217249a1e0a102c2172675080e00a924d04b5073e0148218838706bc0848c7e8383200c40487910eaa42ec17241bf802a008c0858f191ec204a40288ed9017906ee46781e8834f10247ab40e985ae03a428941858cda18646df41798c1608720bac38919fd05be37f866b0511059602583f282bf354c22e8e06825f226c89f40df8a9213cc2c4405d8caa0174363802301be16e4431859081bf005402e86c701be0c04011888711de3e9a06fc05d0046193c32a86570e0e00743bd801504aa06cc02040818046188a00ec21b003a197a02ec0bf00ba020443e40cb8432185a040c05d0046193c32a87210102032c00a80f701be1b2410e865f1299037e0d281a900461c8436d86410eca059c35086ad1e920942065c08100ba008c32a86ff0e0e218c828815f02ba03cc07b82e9245a095c47b408180ba008c32a8219034a03cc07b808110c641440fd815d05d1020602e81bf0c9e195432b804080bb037c0d280150cf6020402e92ed0836082410c405d8102037c00a867b0e42008c327865521de197c120821d07ba1b240b48e930242032c0e7805d0716103a06fc01f034a19ec011864f0caa1c8414a82510c46106c10e83dd0d9205a484e8f4901970464309400180023e22050c0011d91021e000874480f700044084077834a2434102404981ee1262004c00903b228aa023c05703ad002650e82c503b22862003cc9d179e208c1358d76800b1524354852e80032ee406580df025e01ec000800517e2111c95d82910fb61cfc659873b0f5e0ae40248f5d1756313c65a83bd07690016000812f00f62ee4065803709e213b427784390732001420f841d001214444158374800b032c097807b0732000421c8bb9006e13c427787db0e7e1cec3d7850d06e50006097807b000a01dc00080070a12028406f80cb17da328c229804705220e645d48ca9077a021a097c0770002001c284850701be032c1aa83e714ca449407587df122e223203dc07b1915028624e9353040d01ee06580df17ca114c03d800702ea021e2768b4d000201dc277849d225501ee03b8001000e142406f80cb072e0e940c287e717ca114c0e0400181be02845f8816f00ee032c002808717f204bc5fd854300f600045f2407b80ee0f9c03d40878196037c0508bf1010e05bc08ac3a516750286003807b07f60ff4050407b82de01ea050c087000e01dc20683e7217e021c08a80071faa10b406f84ef071a2dbc0b280a113fd021e0b7808682eb13c41fa8b56822b05bc03b80cb09e205e40ba8115195e32e41d28291191a0f9c5a34115800e001403b8597022a42b40b78bb902a227f20bac16f1772032c01b84ed09d632ec65a8cbf02ea1ff415e417982de01dc065800509da13ac0978cbb196a05d426987ff0f5e1e9c1cc828c825f183c011812e82df032c0bc845902de32ba0bcc16f01be2fc20b7c0df034e032a03bc0df019601dc0b78179034f114c2258bf482f32ee403b80df065e2f5a0b7cc9900ee2ee41e387c90ffe037c0658bb9195e2fc422c82b280ef30cc00381a709ae12ec0658bb902de0f1c3da87a9219601dc22980df17ad01de5dc80cb000e00dc002863d0dde1bac278807716ae2da46f083fb16cd05be00381a709ae037c0b284bb01962ee4002863d0dd613c40b781790dca2fa40dd89fd16ae2da40a783f507fa1b0c59d899910960e9c9d141a7834e13b45b141a7800e2ee40658037000a13b40d381bb0742082c1018a008377037c065821f17d1069e0a684e701be069c6a58bb9000a1acc36981bb17f6084c0e141a78196069c5dc41c381be2ee4065803709e22fa49458bfa8377001c06f80cb177213c4276808d16b60fd459f83570376053c5f48ebb17f506ee2788c6b1d763192003c4ed09d6001c5b941a7829e114c6334007800e13ac2778b6d09e22d740c8c37d11b1001e0028007032213bc2758b6d037613c45ae83ed0386069c27486d706a21a8c335842a8387127c23586d70439) (ReplayFast.packedGroup 6 0x6940ae80f7043201cc12c80bf1d4a1c0c1b889488153434c430407d802a103a03bc0f301ee095c03e8077123e02a41bc407784ae069407980f700ee065c054807d06f101de763813f02ba06a403e80f900aa08dc03b800914c2389203bc13f02ba06a403e837b04ae03e407980f700aa27cc03b852b26920b9446e8dd8835301f41bd825701e603dc0d4825101520b6a03ec2d901e603dc12880a906f6095c03e82db80ba104203ec257034a03cc07b8251015218e407c81d906e204fc47b837b00aa08dc03e8f0f13e60b6a03ec0f904ae069407980f704a202a431c8237024201f4913437986f209421bdcec706f50f661df902d07b1016e02a820e809337dc08580f301ee008c02d92ad015e012207fc0f301ee008c05780ff0931119e2f3893a88bb084c2804457891e383a186c30f061a26aa11cc13904710a361de80c2842f085c146421f80aa087a04fc0f9013d06ce2e181b2814f061c053431b8cd20c6a1edc59b07b500d66878034889f18242ae44498b7a11221c4c0670711111e318846c8887046c6ba443b81ca3b82219c1210ce910b6271894e868f0d1c23c43ff94b2257211cc23907fd10ae0118d38884b166c70c441f944225f220ece711ffd101e1aa8f54880716dc97a4393877a0292165c2cb07250ff6335938d0e5221b411186550c4608721e2c54b078a0ee43468fd902550fe68578af0878b43ac978868c82df05bc34343699b8a114c6a442ed91a234da173c8fd06c2086213bc6a92229037e2ce85a107e1036e0b681f10431030e06180db0c321cac20940db8186036c16b861900e209dc32c87f7120e0f8c06f8cb705da096412d82e704750bb616b816485cf0a740f8870881bf186448180c300e2036c13b80231c62144c32b80df1db204740268d391d8e0b9c7a490d285cf0bb435884a7076909de06180db05ae3b6403880230fea1be43898fd104ee047402682d7053e06241738ec70476434a13bc0db05ae0a8a06dc619120638c4061807106d2008c2018777078a036c09082d107fa09dc70540db8186008c30c89031c62100c3bb83c503623b6403887f50df2235c38980db0312013465b40db8c32240c0d880db004638c43bb83c506d21c0c0dd80c30eee06c43818071120609dc0118e31078a0da40b283f91571100e30c8ef687fb39140f4800711b2235c219812310c90fe69548c1d0cb631ca1e3cf3d078d0a261448cd5005e347a1e6c16504b10f1e10c83c68797244469c43c782ca09421dac77708250eae28c85250cd201021d0c0c300e100d668f80351a9907562f385e30bca07548e3439b843a3d8c25f868a871b423c0f88fb684d309a4219438ba31e116a1c4c5e70bca463a102c389040a19321c4cdb51a350df638c884d11650de600a856c822b04846a5909b1bae373c22981151bb50dde48682188577030c15d4375844e27ca1b9ceb70d190d7e346836902550a066a58dbb050236a20b2c0151e8e16fc209405180a205921adc10b037e11da1abcd4b1d561b041d28dce85231b1c148435580d201b44b04349975a096a19bc7930a6227c2199d3611f910cbe7638782865701c4489430b8c2a0c2c809420d87ea0832193cec307950ace159886e861708041d785c105c200546d842e584fa22da170c4031232100c0148f4716110b7e0da81d6857b026c05d8fdf209107d612d81f504b10ae61958772854b30dc1bb42918d9a0872146c015044e1bf2002c6790b360012144c03700663302135c02304d61a24152840884d7008c3078a308487017436e42098d921b3c10e41e3838e429c3c6877103c502d605a82bf04d6281414684fb002a0b4416b82d913aa270c4f4880d04861e7c4ff878b1202470414489bb13b6082412d40b5851a09ac502801509f63b1c4f4824313fe0a4415c89d50cca0b14406879f0f361e2c79090a71dfa07144dd8ded04b607c405a8dba857309ac502828d09f63b1c4f4824313fe042415c82c713860b8405a889313f90ae61358a05051a13ec76389e9048627fc00a896f05be0cda144c26b140a27ec2ec828d12de06840818665058a203404982890f3e077c51a4291802a0a3413584fb081d09ae763828d13d209ac126826b052227ec2f289e9051a21ec82092030a160ae44b2866d05790ae614689e904d6480c15c89ab062a0c34503886913850ae615c89f504d627a4033896f051a09044dd806310d50ae614883f713f50a962dc86e684d70a444fd89e904d60a941fb89f4854b0a3423f82a513fd09ae14889fb13d20a3415f8eff0f46202c1fb89f508fe09ac4ff429180ce25bc14689e9057227d414889ff05ca0b7c82042e5857e0b14946866d13a90b7e23d89fc8573027438f8063092a124423f82b913fd0a3610f8a02851325bc502871d118227ea10fc21f1d8e27a210fc21f051227ec16f828c8513087c14489ff140a1c7400a896f033e0f7c2ec840d05a627541629207012623043cf81df23010b4e16888d3077a3c2210fc01512de10041fd89f513f6018c16989bb048a27a4193874f0eaa1f3c3d0821f05bf0b1416389d5269e270a10fc01512de067c04e833d043e1b8c7f789fe85a70fec4fd840113ea00544b782d313d21dac12589ff03b21d9c4ea87d70f024a5a169c5df002a25bc0318981121223ec4ea42b9857e0a9619882910046042c33588d926ce)))) (q (q (q (ReplayFast.packedGroup 6 0xef40568249000a12fc445824b04760ccc207424b802a161c9ab42498b0e00549ab86830afe161c33f86790492005411e82428493005412a82e704560e6a121c2590456073a11fc72f1f21066e0cf819b12e508d604e85d91e2a4032003c32d0672035c00340198a8e08d428d823f202a0064827423f8a8e22d211ac5630d4a151c28d8d10817308fc05c40f1804603c4180422f89ce1dda112d337077a101a10fc47f22f1079e34692f11c4d078e15f80a8838f1b8437485fe8367086412a418b80921dca0bdc0490eb904de09b801503660cba09bd33b0c2a10f2087c2d904a101be03786a5063d04267e088090eaa06847a981e11d5d02e605987f5155d02ce05992210ac64934158825a81674934011825b04b216f42e28e6d0d8e15f200fc0a9017202cc02e801f069102e60598f69048502ce39086150166186402e868681670174204409f851e37b2030c06116760424033899900c6027c15f80b916423d1c5b280b3048a2a24181875510121d3c79082b303b22d84573847f038e42a4371884282130184107809f057e02e47a38b20813f02e459082d900c2005405c8b210dee018459d80151332018c05c8b210166091454482b303b2027a05cc0b901660cc4128801504b6179c0308b3b1332018c52e8f7f02122d9438f90410922404423f8097016a062c5b041099332067c1988a5d00aa1ddc10f83291fc612ec080cf0d0a6502e605982c503b22b9a059c0b91642018400a899902022d9405980611676018c544886b0136200423f849102f62d8415f932115cd040602a80b501722c8400a899900c22cec080810f16ce096420685f10162042457382c503ce04da084c72b036204249a782d104f21c4a087c0611676018c05c8b2107f618641208b57151223044c082bf1e122b9a080c72b002a266405c8b2100c22cec38e871916ce2da41fd86190c2a09045ab88f9151223ac4c08ae68173018459d8249049608f44cc8b671512018c02c80b5033249e499c871515ce0d0c5b4409f96c2078c573406180c23b1c59040618662005404f806105a219b416983e3251a09640548cef045e358c39c86a3182d018604f8331002a266457382b90d661c840308b651dfe1e7c3d1878b1016089405c83f716ce096c12c8fc1040237b408784bb249607c45b08ab923822c0205cc09f15ce0ae4359806116ca3bfc3cd8f210f461d5c00a8999033e0cc45ab82cb20c24a5c677805f151212ec219826d0651018604f80151332067c499840107ea087c5b38b570e3a481c04e914f017223043d180850202040c03087d5011208d215ccae7013e00544cc819f16d21c6419e879f0f461e2c3ea82b908020fd45b38b57229e409c46081df06da107a15ccb6916ca0ae402f84108867012442342b996ca00544cc819f013e2da438c833d0f461d5c405833105960fdc5b382591f8202c439c841100d201b415c42cb93323d4c5ab422595ce0714219409f858e0b1455c8ae7269a07643368c1316020804165825d16d2027c11280b488673a9c20fd0a711b22d82208c0151332067c79480b50092069405f809f25fe41a45808ab916c21e245734407802a0b5c2b280a48723012497f4047845a254c023438b820a038a1c4d0f71eaa223a1bdc04912250cae19587ca86b7246c1ad41938092064a1bcc19b0982446a1bbc73300d2047408b83771a710cae139838911fd0c1602492fc85f7168476842f7919221e2173c0a500da0e4c05281d91efe01a417380231ec641bc34686a9127608ec0108189031a32dc210917b05ee3b1c0378d9e85cf3f44290413380920054195400182661a6400042e58046217216dc0d5009203f2089c11308310a1e011840684df07840ef82a884d3107c05a40298052095212bc38b04d108d61a3902683f7106c35286910bc634420e9c049117106a60f981ce82cf012417d415d804214d209dc023072104be02483ba81f312ec07bc04902d103ce04b81731e6e08ea02cc04905f60162054c04910f90166125805a80af118c024cec7017e03e40d2802300ae02a402480f3044e0162079c01500ee073c02d804900ee02a402b80bf01f20694011824100b310cc73d404980ee03dc00a804901e600a4937805881e7012403b80a9002a149a024c121015203cc07b8049025e189428c8fdd099104be00a80770052046405f81a5032e086409d8235044e06b430d8968809302a4024811900ee01540d28015025e065c09f82e7106104be07980f700aa008c0ae40a9825e02a402a801502ce0c1412c416781520d4c03b415d815e0a6a097c077015203fe00a81ce815301dc07980f700aa069400a8023015201cc0c38873048204bc03480ff081d04be0548077002a0154059c241082502a60d28057015202fc07c8055002a27640b381f5027e168439184c30f0a3762054c59913b1015e00a807700ae00a402a81d280af0574079807701ee0694011821900e602a402b88710e96042448640a9802a01dc07c80f3034a057407b821900e6096405f8055004606a42f081fb0b421d2c02680eb0166221c29583c30432168400a8259221a3e84054812f21a60a1a097c2bf0a56146c29184bb004623640978fdd04ae2324214425784de0bfa054c015015102ce01180f301ee05740d28077043206a40fd8537032e02bc03980b28353005403b80f901e6) (ReplayFast.packedGroup 6 0x36ec6e7853f007207746c383a506ba1ebc3f78f650912374422f82b6839f0d143b4839c837f0b642df41b38c2a07ec21b418585a206120c9c53b1bb9062e002892c82a3185409b83cc812302448f440cf88ba0544814406f80de0c7a017c02f06163772017c02f1bae49449788d4b0316377a017c5a72136334c1db8ddb1a3a0ebc6e881e1002a36ec0e78775037e17d40f5802f03263752017d09b19a634740178ddb1bae11840f381b304b2098c6d48e15037a033c6e98079068d079e84d92268327426c66983b71bb634741d78dd1039e1dd40f581bf0bea07846dd8193002a1ecc6e980790b1a0a941ef840f0a0e14240f3825721be123c19341eb843607b40ef8d9b044e361a0f3d09b08be0f5416a84a10472489a0e7c19321360edc1d78dd11a3a376c6eb8cd30f7a1d0c86f930f08be37543d98dd308ae0f520dfc3b71bb60ebc6e885570a760e5c40c8578832737640c98fdd037d064e6eb85510326377a0dfc1691dc202d20c9c44d00c1062e22a8060827b426c3fc410580d201b40c540cb8b2600fa038c1a120ca3d4a00bc619002d019e4718060802f426c038804d00ce15ec14d8dbf26f2005c65b83f310fa032a00bc68d0926012482d801680e3041401d804d00ce15ec14d802300e23b74057805106f61a346df86670cda3d8c394831b004618549c285131f320f1a082c193016a36fc333849300ce01c40308f7711c6028a065c4e1093a005e7b1872906361a3401184e10bd2005c274404da1360132029c21904a1013630c806707f6014c082823f00aa06c4305872f004618543468f63063601340c48a65040e08ec074803b11e901367a384010c32019c0298105036201c476c80230c2a013465b80ca820b1cbc027852080a7019c20081b107f604140278053044e3b740e889530076081a082c401020a186409e8f47173a194a09ec619027a090484d81051c4e019c20083fb1e8e017c784817b93262ce45898a8513ca177c484413d820a100402a861903ce0a2c68d4105880206c41fd8bd3225a15a40df40fd804614da076c97700c6293a04ac4d7117900fe140827f1a920a146d3402b8036047c04a401b80221ddc015801b007e01f402482d703ed03661b880d10295006e00a801b00220ed200dc0d900560b6416b8137003600443bb8015076e0ee40768e2b250210cc09b88b104b22fcc06d8dd881db00ac3408551076e0ebc06c82d905ae004400a830901da197412186a881db1a0409b8023044600742208227039d036609e802b80560254095813b0709025601583b71fb21a32015c0110eee083a00dc01b007e0124138837300360354024803f05ae03f200dc011065241a400d835f05ae05ac0f58060803741a406c829721b604aa008c3c505ae0044165801b03020ca200dc095078a0b5c008854b05a2008c00d8d311d9e14ac28e822313d613a200dc01b012a00841e2817d036200ac274401b812a0f1416b80110a960b4416c827304ea23fc00d85250446048c8998cf2812b0f1416b801105960b440d280bf065223fa015c2d9002a0c2482f825a804300ac00d8105070a0c140158013004100ae3948011078a0b4416b8ad68043426c39483c505ae004416582d102d6152c75a83651d7e1a1c7ad83f70802146c15780951589004600a8023078a0b5c008802b0042152c09b80ed0e5205ec00f8409112e393c270417b81da008c1e282d7002200ac010813708120d32076c011078a008c16b802b004203b4024883b24a103b601183c505ae004401580210a9638ac965909b0e5205ec1b280ed001e004c45788e10ea637f20bdc011078a008c16b802b0042426c7ad8401077613a2015c67b0d02154410486a926924cfc2974021878a0b5c16c854b1c5600840bd802b11620afc3d984bb019a10a20bdc3c505ae152c7158021002200ac0bd4329802a062480d83b9007a17ba0bdc015144a104c1dc901a80571cac0d88055078a04dc16b82d90a9638ac1688021155e14b484d8f5b0952489a010c137002a008c01f80490242047c08c92511fba05ec07e8f2b075e146c01080d306520fd41ec887f0056139a194c40f0e1a2b120fbc1f70acd00462a5801123150c5e7958f5a802315441e2860b0e02152c16b8fdd25e2436c75a81671eb6004418b899f09d2139c25c83f507ad0c5e00a8223052a3de400e91d1039d0ace0108011127607cc12d40cd985e03320afc2b302be37920b0c8df02c10c0e0b68d4a85b7132c030406f80de2aba06fc6850cfa037c45142d39e1219b400290b6818331ec0608e02859700fc16d42ab8d0604dc3808609104e113c31d801d0365098e155833f0682098a15cc4a1032d0ace4148d4d08aa37aa158c16d0c4d0a3e2858d4a84f307c462e426d8076048400a8edd009e04cc393825b056204cc00a812100763b74027872704da096c12c811d0bde062403891af081224ec6c6829f03e20e0c392841284db195c099425580e217bc76c814a84974aa44148bee849348d46e641118b4621d2077c85b07b901ce18b837c800b1a0c002828d02550016146800500461a0c2a480a5130e19fc33c80730ac6241c601824122d20442039c0050d0604ac30c80ad1eaa00542a480a5130e240c077807304b103be341816480e7005411d84130eee06c407780d101f601ca002c01500461a0c2bf85870cfe)) (q (ReplayFast.packedGroup 6 0x150c2ec80b503320e5c8138ff906da16341df805f1ea6344c3a7808b039e01ec34a8ee280bb13142678b2504422caa020c7c10759007e1488a628033007400c801f04d608947638261017218ca00fc2d70033006400e820302ba069a00cc01d0e42006400f8346803300740598aaf0d421a7c00f88a703623b1c27b8e2b059e0984319831926ce0a3400c8ded06c21b7c86e83170ce100760028ec7003a1ddc020808100f90106171801d0e421b6c04086a50d460104721826102a60b8c45a801d00d6195c02e8cdf10c2489c048827513c101061718f6301020a5418488b504b21c8435286571ec60b443e5806b00823d6c32a8243018a18d41c580a28083020400e865700ba1c843bb82e30082047c16c82d1052a485436d80ef0d4a1a8c18482b301e202c406c40f1810200743bb807c81df3cac45a81d081470074030865700ba1c840b286db10ee238c05180b4810319540408363048e193c20081bf0c2a007402e87210db6414435283390a163762040c64f0caa020407881bf0c2a01ac00e805d0e42044436d86a50d46358c07782630422142c51b40ef8222017400e86150e421b6c3518d6320a206fc32b80ef003a185439086db0d4a193c32a808101e206fc035805d0a160ea2088c01d1f2903be0d98d2080d7195c12f801d242a01aa06ec123003501ae86d80050082221c352805d0242007403080dd07420b6443b850b00d5037603082630c6a07f2020c65704be0074327865520a2010206ac36b0c06112c917401d8c9e195439086c901aa007404080f10e260874443866912923e146cf401d8c9e195406e801d0612001483740dd82221c8432b86c901de221c10e866b0cd20c0406e807d0a12004409480ea822303bc36488870caa1c8410e825b0cd60374327865700ba0fd427083cf022204a41a841119ef604aa077c6550d921c8410e825b0cd6221c38980dd0c9e01741d980ef00fa13842f483cf1ef6111c6af83f281df135c7a38c4d0c6607d422493531e790376364831904b20c0406a88871b421b2418c82591d8e1954390821d04b619a4443871304da03747c28cb707e6044431940dd8e421f7c8ba937901dd0356763864f0caa035404081e681ab3b1c32a86c90e42087412d866b0e260184327865701aa0a1406e85a325ea3a8400881fc81ab195c364872100ba1c4c44380d502520bcc285412982fa061c0c481290e063d5213ac65700ba09d414082fc84eb195c02e833105f20c3c4ee848108f609d421b826313bd09d632b805d066213ec171872109020a041aa843705f20c3c36d827513a212ec160884e86ab13ec1718721248640a2142c05d0a150a0632a865700ba1c84240847b06aa042c14087010d42090c13182850756270415f935086ab0cc454c889113910a0632a87210cd60a0410e841b0bd60cc43194333805e3c6a077c65501dd091e2c3833282bb080c123401380260572053c17f014d0d3630a8eec85c30b847a2434985a20b4a06dc0db063d054e363855e81ab035436c407780ee054a005c45900150d1e1718a6e86570a3402b41e9816218ca09fc39700b7016c010c049077604fc2f981a505a202fc16b8729065603dc010801f09760b6402a860b057e227c20581e9116210a2196c06319a505e630d817884e306740cc820881db09c43c980ed06590b861a382e284ef3b1c31940b38c2a04dc059425f84ee080412f8137072509de23a825f02ca185409b82e10b6642da12fc165026e1a320b2c13704be0594100862904be04dc926425f84ee097c1714277800a09dc30a8261040211d213bc13720de1cac13b4347826e3d1a171c615041e080e30a82e30402185409b820282af055c0b98fe6868700bc6e74341846e352a19cc3f7010215bc2588d6283cf0074319402b825600ac1df41ab89ce06ac26f40eb99ee03ac1df40ed833e079a011c0231a0d005600a80ec81bf008c06f417b802a05ea159c0150565066e00a819a84ab005412a40ef804603ba155c023002a0aaa19bc02306ed027e00a809e81670054059401f802a007a0d4c01503510576011815c85cf0054173433380460ff2197c02307950cb600a83368653008c1aa4269802a09a20fac01503e903a601180e8864f008c210430b80461262171c01511b50b5600a8616821b008c08642cf80460e1a165c02308850abe01184b6815f008c05742a5802a0b8a14bc01517050a4600a8d94850b008c44142818046180213fc0151db109d6011895084e7008c2894271802a14c205ec0230179098e011886c84b7008c43142598046216a12bc0150bdd092600a91c48487008c2e84239802a25fa111c0151309085e00a8974841300544bc41fb802a264a0fbc015133507b600a897c83d700544b541e7802a25c20f0c01512ed006600c890683bb075c52984451b85075e6658005049233920c5c18b0b7507360b581cd0e0217ac5e184e704f20c0a0e6c8870412127c27341c39ada0e7c1cc83a51add054606b837a8053376c669909b03c2079c6dd8ddd1e36373c1d281dd1b0e352c84d8dcf007214fc1ae87a91d8a18546dd80150046085c0148d9b043605440e693691ba620b410581c304b50546014822d059e013c30a801503ae3cf42b582911b46172411e8e108053185400a802902a107860f081e7826e37720f0cd4b19a6426c6ed8dd512ce) (ReplayFast.packedGroup 6 0xd24595873515ba0c640ad927902062914540809f03e2071402e876d03c901f60068013012a05240008b130aee17d40068055016a21640d885290e6a14b449a9279163e2a04058809f12a613346ed400180fa2cac006834915ba0c9429483f5163e02740098b230206015405a885908022ca42ec86650e6a0004578877709ce100c804407d801a0244030406ba0e209ca02ec13515ba0c9429487f3010e401c04e83c11dea2c7a009c061001a0154009877700ba108c0354013801a06c433582d706b50036006808d164e161c00981c500fe01f4591806108f6218203fc08d001a0fdc58f8529164e068403f4013811a00341fb8b1f0a522c9c0d0801300ff017c1d98f5311b21d54591880900fd004e00680130482076456e8b27014a0afc03e8b23214e1e3c405807f818a020203ec08d001a004c12080a505ae2a840ec8587048e3e7c1c88f9309d226244a58a3680270034046858707ee2c7c2948b2703422a040098fd70efa1dfc3c587570faa3d4c810805f06da0efc46c83c516460afc16890a715b9004e0e283e31a79003603e808d001a026c00981a5065601fa009c08d03222c8c593852916521c6c0d080130a0a201c3c5808b1502028c16b82d115422b740818098814702d40458a8101361b7c1e085f1164e14a40468b290e3606840098505101220944028f1d001a0e5c485890f078a04ac052802b01ca15c42c2857f266617ec0e385d50bae22b459283cf05ca37d459588530c3a099c2d5815715e2073c78281f11c41026e046819116462c9c2948b290e3606840098505100e1fa4006836d0bba2b7416883b11a81004e03e808d00262c9a04cc665058647041548af1038a027a046c20f162614a400c8b2b164e068404b80b5206e20243aa8063016e02ec04d808d1501025e01080a8811b14a40468241148902062948b270342398438b84ff16522cac25d8081069a1a8c175408b965214a410d8b270e360684045805f0132025c826409980920c24095408b965214a459388d5097603dc04b407f80360efa009c19101ad00360368397164e2ca438d828d0026017c29481a11216243c03f82070146008c19380fd018e02d404b85030ab222ac46a8807100620140458089011a05cc0bb8099013a2a043f487911e3a29143a0800d10421efc3e680b301722c9405784e9016a417c28580611e964cdc55040b983421c6c2818809104a200c3f988ad200e1ba434d81c7275615d42da40b383062e7c2ea93aa815f02bc0718ecd096a09741fc8b2a815f10542138061164611ec23287b71d09025e05a82db164d01fe03680691652017c59385290236025c08d8123164e2ca438d805f0a520684485890f016a01fc06380b3017a24542e78141164a2bb4578850b1e86156445588d50d3a198c0458089013241d40e0407f80fe01b45948b270046194405c8915015e01f205cc0b500be14a40a38145164a2bb457888ab11aa1a7404e8a8126962c7c6f686df082a11c415b407f96522c9c29483c1017202f4011808300fe245205ec0b50236048c5938b290e36017c05989150b9e050459285af15e102ce05a8b27016614a205cc11b00da01a402f80978616025c07c88aa8147004c65b82071652017c2948b27034201f41d980a302fe069405c86df07e62a04996933915b902e605a871b0a520f041e88b2515da22b42ac88d50d2e1a740468a8116562bc482f8a4481470ecc1dc807d002632dc103828d1652017c2948b270342254c2ad8add26722a042f886df056602ac1e083d31f0a2c94292856b086a028c03380a9141e1392051c5290342398440180a9141e1fcc05a90071655004e02f8529164e068408e812100262ca438d80b9041e008c0518911092a398458f903515020aec36f40138076045c08e805f0a522c9c0d080d91646039c03483f7163e230c1d98f530cee11cc00985830e9e2b7405e8f211ace24342338a8081cf048400b40d98242005c02480b500be14a459381a107ee2c7c7a987551012018423d918c8147047402f8b270a522ca410780b90146035e59180c588f6018205cc049016a0344059c09700c2132c45540a3851a045c08e82e31f3e008c486891126ce1a3407481508123015402e82d701220ef499b409180aa101c02e406b8032139a02ec06b0e5610040d887770c66017446c810b26ce19ac1d8841901ae1a1c11882b926dd017603583c90e562a841a48add05861ddc0088203016a0174073809101461a34290801d0a5a367a051c3c906920ef4002929d1f92077422390b681230fd42008c4d0c660f241a48add163e2ca429480b50332080c5508121012215c42c2857f01462cac39a84e70f2e08d457883c1028609e2051c67d000a135c4f388cb1e5a422c155409180221cac1fa83bf19ee4db428c852503b61f7a035c3f508022a841a48add05862c7c5948777002202d4073890b0a52080c6a48091164601ac626809100220d2439583f5080218cc05180b3003a1a0c33d81cd0606139c1df81f11e3e0ca43578f5f0aaa231a059c43110524aa2051c72b07ea02440d8813b07620ecc8eb936d1eb6083410e924903564bd4147406b820602d40738d7b00d63132048c8d907662a92035c20b016a039c22f866500d600142188bee80d70c9405a81991af215cc03587d10fae1e2c3ac826f1ea501ae6bc85f71aca))) (q (q (ReplayFast.packedGroup 6 0x142c296828700d501065bc807316e500f604084e8807706fc128803d044e06fc00783f7009a017c01d820500a100ee00783bd010200ea01ec2e7001d00ee00783bd077202a4026806109d2035200bc03d07ee005c16b82d9007600f41fb8041149e010401e83f700760fec1f380210156236415f800f0002012c029821f14bd014e00c8a76809726ac3598f29015e018c104404185a20104120861504320d841668e148083006401e83fb07ee0084274403d80820b5c01e404180822522023c3431baa37246a540418152017c2db8615016a086402084010b6e00ec1e081e114b609c415e82e7142501060078046807b00f40208016807b16dc30a8219009600f402f8401007606fc028ca63000207840388a5a807b00ec01e81bf0011012e0208047807a0292020c5b7008e012c2f3823b0302063c020840100ba003c09340418b6e012c12085e7008e3a2c11d8189007604bc00c89ab0bea40f4020404b85b216dc30a8052808f07540238731067e09140d680a70b360f6c0434047807a00ec30a80470106101425284af02923c941eb877725021d7a023c2d11d4e00f4128822d0c2a2454025867d0cf619a409c8047036201bc14d802f077d012e01e8251045a0dc439481d5007605e445f856f1de6449411b834102d210ec4d540479e4a0694023403d8b6e0d4a01dc61513e600ec2db83f721fa186400b800f04160084060828a807716dc1fb800f0416186445d81b6802f2524007c00f002d00b61b48094801f09fc04b802d007600f4025829b001e048c3948163122a17b421288d90cce19ec0dd8060801f0b6404b802d001e0144394861905ae05bc00e852d02290146025829b0bca058c1f9404b80960b6400083fb057e017c120805114b6078404e88330032299a028c0970c320b6400080b506260452027c0b50516293c0fd83130201012e1fd82d900be02c404b80b5012e00b41fd8249122a1864087860b0e5e00f401d800f0c2a08644b486ff111a0454176814f038500b630c802c80832284048402d802e00b414d8edd00960144027891505b201046a888a88083185410c82d4805b00b41fd836500820b7418380b3027a0bb40e1814f016902ce02f80b1830a05ea016cedd0096013448a804f0742090423382fb02f219ec1208edd0096013448a804f0742119c17d81790e5e3e440d882dd06ca18542a980b109ae0524016811481633b7402783a104aa346412d40518bca0142057c31f19a502b69a880608157006418f40a380ba06c45529256814322c44dc82d104fa05ac00c80a104fa033418e80bf087d028613d80608137086c28f4037806e346a04cc367037e094204acdbd21363342048ca6314ce22741328a3a811b0a84669408b83621bd42cf8f911f061c34043d301032d017602e8013023206c416c8319010e04c40f48196810f015405a801305b22164000877709760b5c02e82bf01ca006439a852d20c60cf203fc7770e5601fa02ec01302321cbc11f82d700ba01fe93d811326c9017600982d7069208fc25d8055016a0b6442c8001057e01740fd8b3d15c20dfc19a879f0f461e2c78690a709fa0a2a02ec01305ae08fc92884bb00aa02d416c8859000206c41fd82bf0082039400c852d066a1e8c3b0815902620e3c02e40138082252403f805500820c647ed92510eee08bc7a3801280ff06c40208fdb128e4944796807e81030074346407f803a2c2c030405d8c32398a020c1b10076095c090804d022e00ec0d8805501a61cac7c8831900ba09b4020407d813e18ca020cedd009e09fc1838189008101760908f468083139c0a484a50746043415240138026010428381b1015a04b47aa83f303961c0425c905b0d1501060d8894707f61cd428384bb01ca015405a8859000212941f483eb07a203444a984f905d203ec216852d06761e8c3b08fb50c964bdc57c40138e56004c0d88f9100820ec41d9801100ba1f7c0758917072a3d5416b83c880bb00440d889471ec6129c71582d7267e03aa020c5fd094e0e3a009c05503623e441fa83e7032a3c7c0ca80610a1637dc008800d05ee001408a9226801b0e242b085690d1d0006294800d00262c8c02a81b1016a21640008b1300c60174578832300fe1cac00c834916562b7434c81030cca01f403081ef049e2c7c1fd8b290e6a15dc93c80a10de62a042e98aa101620ab4040836d008211a2040c2d70162004436f80ab0bd2128c386821d0636041c3338273085606ea03ec00d06920004589852900321cac02e8055016a21640d88013164a23b403e8b1f07f62ca439a927915021b7c1b08ded036a0b7c7a7888880ff1ddc006405d801a1ddc02e8019001a0154273405d8026003404a805d16520004589800d00aa02d442c85290e6a49e4540916304c101760a486af00ba14a40008b1300c6003402a80b510b206c40098b230e5e22540f783fb163e0dbc1278d01020601341648adc80bb2a8402e8b290a5200045898063001a015405a88590362004c59183fb163e02741b78f530e9e1d443e7881507ca1b8c374807d164a251c03088e9165501f60008b1300262c8c1b78529013a018c0068055016a21647a9874f0f9e0f943788135010e040c03f405d810201f402e8b2481032a8400682c300ff0d2456e405d80022c4c2bb85f50a52018c0068055016a21640098b230032) (ReplayFast.packedGroup 6 0x64c023405d80ba00a201ec1b105461cac1a48659040e023c021906f007a0c6c0fc406387c600f202fc01f116a007201dc335228e00ea02ecec7003e0174002802080bb152c1de80050afe1614052823d0df2010c10188b504320e3401891a701ea00643a381d31415014e215812a8083017400a403f844e332a01ec00f24aa004a01bc01d26c6007a01ac2d70011009e45a801e80430a7c141800880270a7401f8008801f26e415180098012003c16e8aa0801f008438e800f0012004c19881ed03620d2400d83f5007a2a3455b80b50bb20b148a282ef20aa2302007c02103da00dc44087a30eae1e6c79087a1104a00d43ce88150f221d843cf878b0ede1c740cf83310012006402a87770692003c01384bb14f6231401e8aab151a02d42f8841d00c615dc2d585a91ffa079404981c702e605dc0e281c90dda1b0c0ac80f3008100de00482c506922a32009c0550013002411c801700ce2af40098aa11f1e00640048037017e0d3a021cf63000a1fd201bc00905fd004e11e8009006e288a004c021006e2af40338013042e3f0440787a51d8e2a84004888080272af4009805f1542019c0f1884e8027010c02f8aa1157a019c01081eb1f1e014c4db81a31e82203c3d288810032273c40187f3002607c48b180e113964d9c4e4810902e2105c4e2836d17d6125a02fc0530086016411e89b680a72af402f84bb097a014c03482e10d462aea034c23300bd019e00c823280bf086c00f8043006e017c10b805903d5017e0108abd0e36068482640439d8e2a8455e84cb029a010c01e8f8e8087010c5508abd033a00842658f411132203a028c20b1d8e007201bc03700322b02021c019044500de76380368083032415340378d662a8418a8042806b176c400838103be210a016c06100be00b401a805f012a080c1cb8069065e045c08e842b066e19344868037013236646e5809b1b8100d602f802d012a371421c81511b85004e00c8ec702d9003e5a280130082009c08d82d705b206c400d872b06920154146800f056200bc01a86df011613d2007c27f07420b643bb872b069201541f68ea726f20fbc10e8915094e003c0a5404180260b5c16c81370362006c3bb834900aa2d14028805d004e049c083802f0082437406d83a8808317c473186df253a0fc4020935a80a3042c03f8aa48027004c39581b107420144006801b168a030c5ce40518846042c02840538436007a028ceb30b75003e007807c809b003c06e402b801e00aa025c00f1685006e007801a8083003c159403b801e066a01ac00f013d00c600781f4805f003c1844029801e240a013c00f063100860078abe803f003c319401d801e098200bc00f04ed0056007820e80230484050400f80760b5c008801d001e0134007803b05b2015c296802e801f004401d82d90096186430a85f5002a017c00781210246046c03483f7080200d400b82510416007c10c8651052e008c48a85cf08b60ca4033850b09ca00a46e78d5b0d66331a00fc015020a003a00bc015001e00ec08d824100ee090401d80150242017c16c80010022012c30c8017003e09a41868028803f005c00a803b0242012c30a8d351a2a114c030401780760b6400a800f080203b405a8241024200d41fb805f00020afc2fa801700a20c4c19a87a30f3a1d5c3bc80b703ee4d4435f8215004e347a00bc241002a003c20083f70076017c16c80110c7a0afc134800101da0c3419a879f0f0e02d40288291019e0a4a00ac02100760b640008619057e17d40188053003e005c12080150082078420083bf013a298c1b6884f1dfe1c7c25d87a3010a10cc40587d5016a40dc1bc83e1011210ba00bc0110076005c0358305034a01240b082ca80d7186403581b700760b6400082bf016a01b420082b502aa0c3c4278abc80db00ec16c861900d600843d8406b804200ec16c80010c320afc00b81c5014e3a4418283bf03f60dfc54290f90bbe2ce41688672803f008401d82d90c3218547a8801f25ae0efc02b837f1bb9007e30a803b002e0b2c1828219016a18546938053006200ec16c8001057e005420080ad003d014e01d82d90c321854105825100a60dd47a8405380760b6410582510c3218544f98227036e084c91340318512008430a80170bea335466c8ce30b1a1f942d840218c32012c1cb800f02e90046029803b0096186401084fb0e5e0fec200805d1f22028c0d8860b0062406c0088e6305e22aac125848d25510086010829b02ce008414d861b00a61864343806b077e01849b68f2b02bd01ae01d82d9007a00ba010c61900760fdc010805305b2005c168803d0ce6489a029c03b001e04841dc804f82be0182026c3b9001d012e30c803b057e0b6400082d105ae012c1fd840100aa01740d88777001e02d401e90bd097600440518859066a398c3cf8ae115562cf4027878b04822404542404b80760b5c16c804d0096014c0078021168200f419640538096013400c803b05b2000416b8abd05a22ba41fb8b5d013a067c15f8b790e320c44863901d0f363c8494b8a8b0482059c00f404d80760b6400082bf208207da025c03b05b209340004041949e0fdc52d403d803214b201dc03b1291004e009812a807702a402681bf01da003c1de80170c3600ec00080b50d1e1a340408f630cd218f40368069007a0abc26380412052)) (q (ReplayFast.packedGroup 4 0x4c1de802b009200b401a80130d060574000802b057e152c100839704320a24035806500a2334c6ee8ddf0686361c01d8d1d1b52375c06f83f122e211440dc80450f4618846ea86930f521e64587834b00ea1adc0018079093500b6100805e8057004c341801f8a96013a009cec700260804005868d0c7a007c011806d005e00ac0eb8f971d4d007e100801e8027080400580810152010c0958207005a008c009805b008e01bc49c4047872e011c50583b903f900f613e8132801300f4004405380a6002200bc017024a0022038c27d019501be45a801680db0cdc004406b802e09f406d4069802e0634004406784fa45ea02dd08f002d015e13e83c280a308ac00b404d83e6005a01fc227002d00e607d8008806307c400b402f8532002200fc00b003e00b401f80fe80470b1c000400b806a09f4011803107420484005804d05a20b64017813f014200648ea80db06ad002e011805b05b20064018800100460484028803504fa0afc50b804d1bd20d0c6eb8d4b00720ccc2468d1d0016213a018c03100460052018c2dd00ae019a011c2d900d2046c00e8123003e06a40118121006a028410c8031045208ac0f885cf00321cb2034c16705b2019e00f8067006a09f400c80db244d00de00e801f03e20bd4380803680cf0b6402f40479bb6) (q (ReplayFast.packedGroup 3 0x160008ec7000a0b8c00180690256081c1d08027006e018a002c001001e00140044001826e002c0028ec7006a004409b800b00060b44763832b006a000419080050052152c15f8ca500320ffc00f8067011a26fc1a283a70066012c1298b45228e1c746ee8ddf1b521ad431f86430f3616a401281bd06b21ea460485170cc201ea001c013077a004c00280170026000c7a38059249a06bc78c805d0a9613a40038060802f004c1de8003002e04ac0018013000a00842a58201072e082c000802300ba372c6dd8dbd00ae0c444ac80311dc6163c6cc40178006005c009812b007203fc026803f00a603f40ff40039d8e) (ReplayFast.packedGroup 2 0x3b1c00e80010006001400580070012006439581b100aa0b4c16e80431eaa094c25487468017000400180090e5606c40c5800d00362e74061917e8013000c00a4007800600141d080010086001c103805b00e1001e00280030079001600280030081)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28696 : (runProg 6 (evenMask 217) (s28696,get4 s28696 0) p28696).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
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
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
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
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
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
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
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
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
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
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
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
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  intro h18 h20 h38 h70 h76 h82 h84 h88 h94 h102 h104 h106 h108 h124
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28696 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3756,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1065,(R (R Z5160 u38 38) u102 102),Z1065,Z1065⟩,⟨(R u104 Z2073 104),(R (R Z6171 u18 18) u82 82),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R (R Z7283 u18 18) u82 82) u108 108),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4164 u106 106),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1291,(R (R Z5455 u38 38) u102 102),Z1291,Z1291⟩,⟨Z2253,Z6559,Z2253,Z2253⟩,⟨(R u124 Z3110 124),(R Z7836 u108 108),(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨(R u15 Z524 15),Z4500,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1505,(R (R (R Z5673 u38 38) u102 102) u106 106),Z1505,Z1505⟩,⟨Z2477,(R Z6851 u108 108),Z2477,Z2477⟩,(R u127 Z3254 127)⟩,⟨⟨(R u79 Z744 79),Z4820,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1798,Z5824,Z1798,Z1798⟩,⟨(R u124 Z2684 124),(R (R Z7173 u18 18) u82 82),(R u124 Z2684 124),(R u124 Z2684 124)⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3816,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1145,(R (R Z5331 u38 38) u102 102),Z1145,Z1145⟩,⟨Z2107,(R (R Z6199 u18 18) u82 82),Z2107,Z2107⟩,⟨(R u49 Z2921 49),(R Z7448 u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4279 u38 38) u102 102),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R Z1339 u82 82) u94 94),(R (R Z5533 u38 38) u102 102),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2328,Z6623,Z2328,Z2328⟩,(R u127 Z3152 127)⟩,⟨⟨(R u76 Z605 76),(R (R Z4554 u38 38) u102 102),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5718 u38 38) u102 102) u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2529 113),(R (R (R Z6908 u18 18) u70 70) u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,(R u127 (R u124 Z3291 124) 127)⟩,⟨⟨(R u15 Z767 15),Z5074,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1827,Z5991,Z1827,Z1827⟩,⟨(R u113 Z2744 113),(R (R (R Z7197 u18 18) u82 82) u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3617⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3861,(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨(R u88 Z1212 88),Z5362,(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨Z2142,(R (R Z6224 u18 18) u82 82),Z2142,Z2142⟩,⟨Z2983,(R (R Z7692 u94 94) u108 108),Z2983,Z2983⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4384,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1395,(R (R Z5558 u38 38) u102 102),Z1395,Z1395⟩,⟨Z2352,(R (R (R Z6714 u18 18) u70 70) u82 82),Z2352,Z2352⟩,Z3199⟩,⟨⟨(R u79 Z656 79),(R (R Z4606 u38 38) u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u88 Z1650 88),(R (R Z5757 u38 38) u102 102),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2546 49),(R (R Z7028 u70 70) u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3325⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5105,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1871,(R (R Z6059 u70 70) u94 94),Z1871,Z1871⟩,⟨Z2792,(R (R Z7230 u18 18) u82 82),Z2792,Z2792⟩,Z3652⟩⟩,⟨⟨⟨(R u20 Z153 20),Z4020,(R u20 Z153 20),(R u20 Z153 20)⟩,⟨Z1251,(R (R Z5385 u38 38) u102 102),Z1251,Z1251⟩,⟨Z2191,Z6463,Z2191,Z2191⟩,⟨(R u63 Z3035 63),(R Z7736 u108 108),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4436 u38 38) u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1465,(R (R Z5608 u38 38) u102 102),Z1465,Z1465⟩,⟨(R (R Z2396 u102 102) u106 106),(R (R Z6761 u18 18) u82 82),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,(R u63 Z3232 63)⟩,⟨⟨(R (R Z718 u70 70) u94 94),Z4692,(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨Z1754,(R (R (R Z5796 u38 38) u102 102) u106 106),Z1754,Z1754⟩,⟨(R u113 Z2623 113),Z7128,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3456⟩,⟨⟨(R u20 Z990 20),Z5134,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R Z1999 u40 40),Z6131,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u127 Z2834 127),(R (R Z7248 u18 18) u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3704⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3761,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1075,(R Z5173 u106 106),Z1075,Z1075⟩,⟨(R u104 (R Z2077 u102 102) 104),(R (R Z6176 u18 18) u82 82),(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R u88 Z2892 88),(R (R Z7287 u18 18) u82 82),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z249,Z4176,Z249,Z249⟩,⟨Z1298,(R (R (R Z5474 u38 38) u102 102) u106 106),Z1298,Z1298⟩,⟨(R (R Z2266 u12 12) u60 60),Z6579,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,(R u124 Z3119 124)⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4516,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1509,(R (R Z5679 u38 38) u102 102),Z1509,Z1509⟩,⟨(R u104 Z2495 104),(R Z6869 u108 108),(R u104 Z2495 104),(R u104 Z2495 104)⟩,(R u127 Z3258 127)⟩,⟨⟨(R u79 Z748 79),Z4838,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1808,(R Z5847 u106 106),Z1808,Z1808⟩,⟨(R Z2696 u84 84),(R (R Z7178 u18 18) u82 82),(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3827,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 Z1158 88),Z5339,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2125,(R (R Z6204 u18 18) u82 82),Z2125,Z2125⟩,⟨(R u113 Z2940 113),Z7646,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z340 79),Z4298,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1366,Z5541,Z1366,Z1366⟩,⟨Z2338,Z6663,Z2338,Z2338⟩,(R u127 Z3163 127)⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z4576,(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5722 u38 38) u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2533 113),(R (R (R Z6916 u18 18) u70 70) u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,(R u127 (R u124 Z3295 124) 127)⟩,⟨⟨(R u79 Z787 79),Z5078,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1834,Z6007,Z1834,Z1834⟩,⟨Z2755,(R (R (R Z7216 u18 18) u82 82) u94 94),Z2755,Z2755⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3875,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1222 88),Z5367,(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨Z2146,(R (R Z6230 u18 18) u82 82),Z2146,Z2146⟩,⟨(R Z2989 u60 60),(R (R Z7700 u94 94) u108 108),(R Z2989 u60 60),(R Z2989 u60 60)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4396 u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u76 Z1423 76),(R Z5567 u106 106),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2360,(R (R Z6731 u18 18) u82 82),Z2360,Z2360⟩,Z3209⟩,⟨⟨(R u79 Z660 79),(R (R Z4618 u38 38) u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5762,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2569 113),(R (R Z7041 u18 18) u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3372⟩,⟨⟨(R u20 Z926 20),Z5109,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R Z1894 u38 38),(R Z6068 u70 70),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2801,(R (R Z7235 u18 18) u82 82),Z2801,Z2801⟩,Z3666⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4126,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1262,(R Z5390 u106 106),Z1262,Z1262⟩,⟨Z2214,(R Z6519 u94 94),Z2214,Z2214⟩,⟨(R u127 (R u124 Z3049 124) 127),Z7755,(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R Z481 u12 12),Z4456,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1491,(R (R Z5621 u38 38) u102 102),Z1491,Z1491⟩,⟨(R (R Z2400 u102 102) u106 106),Z6820,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,(R u63 Z3238 63)⟩,⟨⟨(R (R Z722 u70 70) u94 94),Z4720,(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨(R Z1762 u106 106),(R (R (R Z5801 u38 38) u102 102) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2634 113),Z7134,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3465⟩,⟨⟨Z1023,(R (R Z5139 u38 38) u102 102),Z1023,Z1023⟩,⟨(R u104 Z2006 104),Z6139,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u127 Z2846 127),(R (R Z7255 u18 18) u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3765,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1086,Z5317,Z1086,Z1086⟩,⟨(R u104 Z2081 104),(R (R Z6187 u18 18) u82 82),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u104 Z2899 104),(R (R Z7292 u18 18) u82 82),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R Z271 u38 38),Z4260,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1307,Z5521,Z1307,Z1307⟩,⟨Z2300,Z6591,Z2300,Z2300⟩,(R u124 (R Z3123 u108 108) 124)⟩,⟨⟨(R u79 Z555 79),(R (R Z4520 u38 38) u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1513,Z5706,Z1513,Z1513⟩,⟨(R u49 Z2511 49),(R Z6895 u70 70),(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u127 Z3262 127)⟩,⟨⟨(R u79 Z752 79),Z4858,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1814,Z5865,Z1814,Z1814⟩,⟨(R u49 Z2719 49),(R (R Z7184 u18 18) u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3831,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 Z1165 88),(R Z5345 u106 106),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z2133 u106 106),(R (R (R Z6214 u18 18) u82 82) u108 108),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2952 113),Z7651,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4336 u38 38) u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1375,Z5546,Z1375,Z1375⟩,⟨Z2342,(R Z6676 u108 108),Z2342,Z2342⟩,Z3175⟩,⟨⟨Z618,(R (R Z4592 u38 38) u102 102),Z618,Z618⟩,⟨Z1606,(R Z5734 u106 106),Z1606,Z1606⟩,⟨(R u113 Z2537 113),(R (R Z6996 u70 70) u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z5083,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u104 Z1850 104),Z6023,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R Z2776 u38 38),(R (R (R Z7222 u18 18) u82 82) u108 108),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3881,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 (R Z1229 u84 84) 88),Z5374,(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨Z2150,(R Z6307 u94 94),Z2150,Z2150⟩,⟨(R u124 Z2995 124),(R Z7721 u94 94),(R u124 Z2995 124),(R u124 Z2995 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4410,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u124 (R u76 Z1430 76) 124),Z5574,(R u124 (R u76 Z1430 76) 124),(R u124 (R u76 Z1430 76) 124)⟩,⟨(R Z2369 u38 38),(R (R Z6752 u18 18) u82 82),(R Z2369 u38 38),(R Z2369 u38 38)⟩,Z3217⟩,⟨⟨Z689,(R Z4650 u106 106),Z689,Z689⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5773 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2575 113),(R (R Z7047 u18 18) u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3393⟩,⟨⟨(R Z964 u84 84),Z5115,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1912,(R (R Z6083 u70 70) u108 108),Z1912,Z1912⟩,⟨(R Z2805 u102 102),(R (R (R Z7239 u18 18) u82 82) u94 94),(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3683⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4138,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1274,Z5404,Z1274,Z1274⟩,⟨(R Z2236 u108 108),Z6539,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3057 127),(R Z7761 u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z485 u12 12),Z4468,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R Z1495 u94 94),(R (R Z5654 u38 38) u102 102),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6835 u94 94),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u63 Z3245 63)⟩,⟨⟨(R u15 Z731 15),Z4764,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1783,(R (R Z5806 u38 38) u102 102),Z1783,Z1783⟩,⟨Z2647,(R Z7158 u108 108),Z2647,Z2647⟩,Z3512⟩,⟨⟨Z1051,Z5144,Z1051,Z1051⟩,⟨(R u104 Z2013 104),(R Z6151 u108 108),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u127 Z2852 127),(R (R Z7263 u18 18) u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3799,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R (R Z1127 u70 70) u82 82) u94 94),Z5327,(R (R (R Z1127 u70 70) u82 82) u94 94),(R (R (R Z1127 u70 70) u82 82) u94 94)⟩,⟨Z2095,(R (R Z6194 u18 18) u82 82),Z2095,Z2095⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z7344 u94 94),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u15 Z305 15),Z4268,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1324,Z5526,Z1324,Z1324⟩,⟨Z2318,(R Z6611 u108 108),Z2318,Z2318⟩,(R u63 Z3128 63)⟩,⟨⟨(R u76 Z594 76),Z4534,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1517,Z5712,Z1517,Z1517⟩,⟨(R u113 Z2525 113),(R (R (R Z6902 u18 18) u70 70) u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u15 Z760 15),(R (R (R Z4869 u38 38) u102 102) u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1820,(R (R Z5962 u18 18) u82 82),Z1820,Z1820⟩,⟨(R u113 Z2733 113),(R (R Z7190 u18 18) u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3847,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1174,Z5353,Z1174,Z1174⟩,⟨Z2138,(R (R Z6219 u18 18) u82 82),Z2138,Z2138⟩,⟨(R u113 Z2958 113),Z7677,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4372,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1390,(R (R (R Z5552 u38 38) u102 102) u106 106),Z1390,Z1390⟩,⟨Z2347,Z6691,Z2347,Z2347⟩,Z3195⟩,⟨⟨(R u79 Z645 79),(R (R Z4598 u38 38) u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1629,(R (R Z5753 u38 38) u102 102),Z1629,Z1629⟩,⟨Z2541,(R Z7006 u70 70),Z2541,Z2541⟩,Z3319⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5091,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 Z1857 104),(R (R (R Z6035 u18 18) u70 70) u82 82),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2781,(R (R Z7226 u18 18) u82 82),Z2781,Z2781⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4004,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5381,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2154,(R Z6331 u108 108),Z2154,Z2154⟩,⟨(R u124 Z3006 124),(R (R Z7725 u94 94) u108 108),(R u124 Z3006 124),(R u124 Z3006 124)⟩⟩,⟨⟨(R u65 Z446 65),Z4424,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u124 (R u76 Z1439 76) 124),(R (R Z5589 u38 38) u102 102),(R u124 (R u76 Z1439 76) 124),(R u124 (R u76 Z1439 76) 124)⟩,⟨Z2378,(R (R Z6756 u18 18) u82 82),Z2378,Z2378⟩,(R Z3226 u94 94)⟩,⟨⟨Z694,(R Z4660 u106 106),Z694,Z694⟩,⟨(R Z1734 u38 38),(R (R Z5790 u38 38) u102 102),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u49 Z2598 49),(R Z7118 u94 94),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3399⟩,⟨⟨Z969,Z5128,Z969,Z969⟩,⟨(R Z1920 u102 102),(R (R Z6104 u18 18) u82 82),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z2814 63),(R (R (R Z7244 u18 18) u82 82) u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3697⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4152,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1286,Z5421,Z1286,Z1286⟩,⟨Z2241,(R Z6551 u108 108),Z2241,Z2241⟩,⟨(R u124 Z3099 124),(R Z7788 u108 108),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u76 Z497 76),(R (R Z4480 u38 38) u102 102),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1501,(R (R Z5663 u38 38) u102 102),Z1501,Z1501⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6843 u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u15 Z739 15),Z4795,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1789,(R (R Z5813 u38 38) u102 102),Z1789,Z1789⟩,⟨(R Z2668 u60 60),(R Z7164 u108 108),(R Z2668 u60 60),(R Z2668 u60 60)⟩,Z3528⟩,⟨⟨Z1058,Z5156,Z1058,Z1058⟩,⟨(R u104 Z2063 104),Z6159,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R Z2881 u24 24),(R (R (R Z7278 u18 18) u82 82) u108 108),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3758,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1071,(R (R Z5161 u38 38) u102 102),Z1071,Z1071⟩,⟨(R u104 Z2074 104),(R (R Z6172 u18 18) u82 82),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z2886,(R (R (R Z7284 u18 18) u82 82) u108 108),Z2886,Z2886⟩⟩,⟨⟨(R u65 Z238 65),Z4168,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1292,Z5463,Z1292,Z1292⟩,⟨(R Z2263 u60 60),Z6563,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R u124 Z3112 124),Z7839,(R u124 Z3112 124),(R u124 Z3112 124)⟩⟩,⟨⟨(R u15 Z531 15),Z4502,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1506,(R (R Z5674 u38 38) u102 102),Z1506,Z1506⟩,⟨(R Z2478 u40 40),Z6854,(R Z2478 u40 40),(R Z2478 u40 40)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u79 Z745 79),Z4822,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1799,(R Z5839 u106 106),Z1799,Z1799⟩,⟨Z2685,(R (R Z7175 u18 18) u82 82),Z2685,Z2685⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3817,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1153 u24 24),(R Z5333 u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2108,(R (R Z6200 u18 18) u82 82),Z2108,Z2108⟩,⟨(R u49 Z2927 49),(R Z7582 u94 94),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4280 u38 38) u102 102),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R Z1340 u82 82) u94 94),(R Z5535 u106 106),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2329,(R Z6655 u108 108),Z2329,Z2329⟩,(R u127 Z3153 127)⟩,⟨⟨(R u76 Z608 76),(R (R Z4556 u38 38) u102 102),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5719 u38 38) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2530 113),(R (R (R (R Z6912 u18 18) u70 70) u82 82) u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u15 Z768 15),Z5075,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1828,Z5994,Z1828,Z1828⟩,⟨(R u113 Z2745 113),(R (R Z7199 u18 18) u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3618⟩⟩,⟨⟨⟨Z88,Z3866,Z88,Z88⟩,⟨(R u88 Z1216 88),Z5363,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2143,(R (R Z6226 u18 18) u82 82),Z2143,Z2143⟩,⟨Z2984,(R Z7693 u94 94),Z2984,Z2984⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R (R Z4386 u38 38) u102 102),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨(R u20 Z1396 20),(R Z5559 u106 106),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2354,(R Z6721 u70 70),Z2354,Z2354⟩,Z3200⟩,⟨⟨(R u79 Z657 79),(R (R Z4608 u38 38) u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1655 u94 94),(R (R Z5758 u38 38) u102 102),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2547 49),(R (R Z7030 u70 70) u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3326⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5106 u38 38) u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1885,(R Z6062 u70 70),Z1885,Z1885⟩,⟨Z2794,(R (R Z7232 u18 18) u82 82),Z2794,Z2794⟩,Z3661⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4028,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1254,(R (R Z5386 u38 38) u102 102),Z1254,Z1254⟩,⟨Z2210,(R Z6495 u94 94),Z2210,Z2210⟩,⟨(R u63 Z3036 63),Z7739,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z455,Z4448,Z455,Z455⟩,⟨Z1470,(R Z5610 u106 106),Z1470,Z1470⟩,⟨(R Z2397 u106 106),(R (R Z6762 u18 18) u82 82),(R Z2397 u106 106),(R Z2397 u106 106)⟩,(R u63 Z3234 63)⟩,⟨⟨(R Z719 u70 70),Z4696,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R (R Z1759 u102 102) u106 106),(R (R (R Z5797 u38 38) u102 102) u106 106),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u113 Z2624 113),Z7131,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3458⟩,⟨⟨(R (R u20 (R Z991 u18 18) 20) u24 24),Z5135,(R (R u20 (R Z991 u18 18) 20) u24 24),(R (R u20 (R Z991 u18 18) 20) u24 24)⟩,⟨(R Z2001 u40 40),Z6132,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2837 127),(R (R Z7251 u18 18) u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3706⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3762,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1076,(R Z5177 u106 106),Z1076,Z1076⟩,⟨(R u104 (R Z2078 u102 102) 104),(R (R Z6182 u18 18) u82 82),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R (R Z7289 u18 18) u82 82),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨Z258,Z4178,Z258,Z258⟩,⟨Z1300,(R (R Z5477 u38 38) u102 102),Z1300,Z1300⟩,⟨(R (R Z2267 u12 12) u60 60),(R Z6583 u108 108),(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,(R u124 (R Z3120 u108 108) 124)⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z4517 u38 38) u102 102),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1510,(R Z5689 u106 106),Z1510,Z1510⟩,⟨(R Z2503 u108 108),(R Z6875 u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u79 Z749 79),Z4845,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1810,(R Z5849 u106 106),Z1810,Z1810⟩,⟨Z2700,(R (R Z7180 u18 18) u82 82),Z2700,Z2700⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3828,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 Z1159 88),Z5341,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2128,(R (R Z6210 u18 18) u82 82),Z2128,Z2128⟩,⟨(R u113 Z2943 113),(R Z7647 u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z341 79),Z4310,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1369,(R (R Z5542 u38 38) u102 102),Z1369,Z1369⟩,⟨Z2339,Z6667,Z2339,Z2339⟩,(R u127 Z3164 127)⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4580,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5724 u38 38) u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2534 113),(R (R Z6986 u70 70) u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u127 (R u124 Z3296 124) 127)⟩,⟨⟨(R u79 Z788 79),(R (R Z5079 u38 38) u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1838,(R Z6011 u108 108),Z1838,Z1838⟩,⟨Z2764,(R (R Z7217 u18 18) u82 82),Z2764,Z2764⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3878,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1223 88),Z5369,(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨Z2147,(R (R Z6231 u18 18) u82 82),Z2147,Z2147⟩,⟨Z2990,(R Z7702 u94 94),Z2990,Z2990⟩⟩,⟨⟨(R u1 Z415 1),Z4400,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u124 Z1424 124),(R Z5568 u106 106),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2361,(R (R Z6748 u18 18) u82 82),Z2361,Z2361⟩,Z3211⟩,⟨⟨Z669,(R (R Z4620 u38 38) u102 102),Z669,Z669⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5768 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2570 113),(R (R (R Z7042 u18 18) u82 82) u94 94),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3378⟩,⟨⟨Z960,Z5110,Z960,Z960⟩,⟨(R Z1896 u38 38),(R Z6071 u70 70),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2802 u102 102),(R (R Z7236 u18 18) u82 82),(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3668⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4128,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1264,(R Z5397 u106 106),Z1264,Z1264⟩,⟨Z2229,(R Z6527 u94 94),Z2229,Z2229⟩,⟨(R u127 (R u124 Z3050 124) 127),Z7758,(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R Z482 u12 12),Z4458,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1492,(R Z5634 u106 106),Z1492,Z1492⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6829 u94 94),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u63 Z3239 63)⟩,⟨⟨(R (R Z723 u70 70) u94 94),Z4754,(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z5802 u38 38) u102 102),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u113 Z2635 113),Z7136,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3467⟩,⟨⟨Z1025,(R Z5141 u106 106),Z1025,Z1025⟩,⟨(R u104 Z2007 104),Z6140,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z2847 127),(R (R Z7256 u18 18) u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3773,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1096,(R (R Z5318 u38 38) u102 102),Z1096,Z1096⟩,⟨(R u104 (R Z2082 u102 102) 104),(R (R Z6188 u18 18) u82 82),(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R u88 Z2900 88),(R Z7296 u94 94),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R Z272 u38 38),Z4262,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1314 u18 18),Z5522,(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2303,Z6595,Z2303,Z2303⟩,Z3124⟩,⟨⟨(R u79 Z556 79),Z4522,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1514,(R (R Z5708 u38 38) u102 102),Z1514,Z1514⟩,⟨(R u49 Z2515 49),(R (R Z6896 u70 70) u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u79 Z753 79),(R (R Z4859 u38 38) u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1815,(R Z5954 u70 70),Z1815,Z1815⟩,⟨(R u113 Z2727 113),(R (R Z7185 u18 18) u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3832,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1167,Z5348,Z1167,Z1167⟩,⟨(R Z2134 u106 106),(R (R (R Z6215 u18 18) u82 82) u108 108),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2953 113),(R Z7655 u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z349,Z4340,Z349,Z349⟩,⟨Z1376,Z5547,Z1376,Z1376⟩,⟨Z2343,(R Z6679 u108 108),Z2343,Z2343⟩,Z3177⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4593 u38 38) u102 102) u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1622,(R Z5737 u106 106),Z1622,Z1622⟩,⟨(R u113 Z2538 113),(R Z6998 u70 70),(R u113 Z2538 113),(R u113 Z2538 113)⟩,(R u127 Z3300 127)⟩,⟨⟨(R u79 Z792 79),Z5084,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u104 Z1851 104),(R Z6031 u70 70),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R Z2777 u38 38),(R (R Z7223 u18 18) u82 82),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3885,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 (R Z1230 u84 84) 88),(R Z5375 u106 106),(R u88 (R Z1230 u84 84) 88),(R u88 (R Z1230 u84 84) 88)⟩,⟨Z2151,Z6311,Z2151,Z2151⟩,⟨Z2998,(R Z7722 u94 94),Z2998,Z2998⟩⟩,⟨⟨(R u65 Z437 65),Z4412,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u76 Z1432 76),Z5576,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R Z2370 u38 38),(R (R (R Z6753 u18 18) u82 82) u94 94),(R Z2370 u38 38),(R Z2370 u38 38)⟩,Z3220⟩,⟨⟨Z690,(R Z4652 u106 106),Z690,Z690⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5774,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2593 u82 82),(R (R (R Z7048 u18 18) u82 82) u108 108),(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3394⟩,⟨⟨(R Z965 u84 84),Z5116,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1913,(R (R Z6084 u70 70) u108 108),Z1913,Z1913⟩,⟨Z2806,(R (R (R Z7240 u18 18) u82 82) u94 94),Z2806,Z2806⟩,Z3684⟩⟩,⟨⟨⟨Z194,Z4142,Z194,Z194⟩,⟨Z1282,Z5407,Z1282,Z1282⟩,⟨(R Z2237 u108 108),Z6540,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3061 127),(R Z7762 u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u76 Z486 76),Z4470,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R Z1496 u94 94),(R Z5656 u106 106),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6836 u94 94),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u63 Z3247 63)⟩,⟨⟨(R u15 Z732 15),Z4765,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1786,(R (R Z5807 u38 38) u102 102),Z1786,Z1786⟩,⟨(R u20 Z2654 20),Z7159,(R u20 Z2654 20),(R u20 Z2654 20)⟩,Z3517⟩,⟨⟨Z1052,Z5147,Z1052,Z1052⟩,⟨Z2029,(R Z6152 u108 108),Z2029,Z2029⟩,⟨Z2855,(R (R Z7264 u18 18) u82 82),Z2855,Z2855⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3810,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1129,Z5328,Z1129,Z1129⟩,⟨Z2096,(R (R Z6195 u18 18) u82 82),Z2096,Z2096⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z7347 u94 94),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u15 Z308 15),Z4270,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1330,Z5528,Z1330,Z1330⟩,⟨Z2319,Z6615,Z2319,Z2319⟩,(R u63 Z3138 63)⟩,⟨⟨(R u76 Z599 76),Z4538,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1518,Z5713,Z1518,Z1518⟩,⟨(R u113 Z2526 113),(R (R (R Z6905 u18 18) u70 70) u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u15 Z761 15),(R (R Z4872 u38 38) u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1821,(R (R Z5963 u18 18) u82 82),Z1821,Z1821⟩,⟨(R u113 Z2738 113),(R (R (R Z7191 u18 18) u82 82) u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3848,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1181,(R (R Z5354 u38 38) u102 102),Z1181,Z1181⟩,⟨Z2139,(R (R Z6220 u18 18) u82 82),Z2139,Z2139⟩,⟨Z2961,(R Z7679 u108 108),Z2961,Z2961⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4374,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1392,(R (R Z5554 u38 38) u102 102),Z1392,Z1392⟩,⟨Z2348,Z6695,Z2348,Z2348⟩,Z3196⟩,⟨⟨(R u79 Z646 79),(R (R Z4600 u38 38) u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1630 u24 24),(R (R (R Z5754 u38 38) u102 102) u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2542 49),(R (R Z7022 u70 70) u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3320⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5093 u38 38) u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1860,(R (R (R Z6036 u18 18) u70 70) u82 82),Z1860,Z1860⟩,⟨Z2783,(R (R (R Z7227 u18 18) u82 82) u94 94),Z2783,Z2783⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4006,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 (R Z1234 u84 84) 88),(R (R Z5382 u38 38) u102 102),(R u88 (R Z1234 u84 84) 88),(R u88 (R Z1234 u84 84) 88)⟩,⟨Z2155,Z6339,Z2155,Z2155⟩,⟨Z3009,(R (R Z7726 u94 94) u108 108),Z3009,Z3009⟩⟩,⟨⟨(R u65 Z447 65),Z4426,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1447,Z5598,Z1447,Z1447⟩,⟨Z2384,(R (R Z6758 u18 18) u82 82),Z2384,Z2384⟩,(R Z3227 u94 94)⟩,⟨⟨Z695,Z4676,Z695,Z695⟩,⟨(R Z1735 u38 38),(R (R Z5791 u38 38) u102 102),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2610 49),(R Z7122 u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3418⟩,⟨⟨(R u20 Z978 20),(R (R Z5129 u38 38) u102 102),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R Z1922 u102 102),Z6111,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2815 63),(R (R (R Z7245 u18 18) u82 82) u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3699⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4154 u38 38) u102 102),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1287,(R (R Z5422 u38 38) u102 102),Z1287,Z1287⟩,⟨Z2243,(R Z6552 u108 108),Z2243,Z2243⟩,⟨(R u124 Z3101 124),(R Z7789 u108 108),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u76 Z499 76),(R Z4488 u106 106),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1502,(R Z5665 u106 106),Z1502,Z1502⟩,⟨Z2454,Z6846,Z2454,Z2454⟩,(R u127 Z3251 127)⟩,⟨⟨(R u15 Z741 15),Z4815,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1791,(R (R Z5815 u38 38) u102 102),Z1791,Z1791⟩,⟨(R u124 Z2678 124),(R Z7165 u108 108),(R u124 Z2678 124),(R u124 Z2678 124)⟩,Z3536⟩,⟨⟨Z1059,(R (R Z5157 u38 38) u102 102),Z1059,Z1059⟩,⟨(R u104 Z2064 104),Z6163,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z7279 u18 18) u82 82),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3759,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1072,(R (R Z5162 u38 38) u102 102),Z1072,Z1072⟩,⟨(R u104 Z2075 104),(R (R Z6174 u18 18) u82 82),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u104 Z2888 104),(R (R (R Z7285 u18 18) u82 82) u108 108),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u65 Z239 65),Z4170,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1294,(R (R Z5464 u38 38) u102 102),Z1294,Z1294⟩,⟨(R Z2264 u12 12),Z6568,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u124 Z3115 124),(R Z7843 u108 108),(R u124 Z3115 124),(R u124 Z3115 124)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4510,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1507,(R (R Z5676 u38 38) u102 102),Z1507,Z1507⟩,⟨(R Z2479 u40 40),Z6855,(R Z2479 u40 40),(R Z2479 u40 40)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u79 Z746 79),Z4825,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1800,(R Z5843 u106 106),Z1800,Z1800⟩,⟨(R u124 Z2687 124),(R (R Z7176 u18 18) u82 82),(R u124 Z2687 124),(R u124 Z2687 124)⟩,Z3561⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3823,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1154 u24 24),Z5334,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2121,(R (R Z6202 u18 18) u82 82),Z2121,Z2121⟩,⟨(R u49 Z2930 49),(R Z7639 u94 94),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z334 79),Z4282,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1341,Z5536,Z1341,Z1341⟩,⟨Z2330,(R Z6656 u108 108),Z2330,Z2330⟩,(R u127 Z3154 127)⟩,⟨⟨(R u76 Z612 76),(R Z4564 u106 106),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5720 u38 38) u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2531 113),(R (R (R Z6914 u18 18) u70 70) u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z5076,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1832,Z5995,Z1832,Z1832⟩,⟨Z2750,(R (R Z7200 u18 18) u82 82),Z2750,Z2750⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3868,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1217 88),(R (R Z5364 u38 38) u102 102),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2144,(R (R Z6227 u18 18) u82 82),Z2144,Z2144⟩,⟨(R Z2986 u60 60),(R Z7694 u94 94),(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R (R Z4387 u38 38) u102 102),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨(R u20 Z1399 20),Z5560,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2355,(R (R Z6726 u70 70) u108 108),Z2355,Z2355⟩,Z3201⟩,⟨⟨(R u79 Z658 79),(R (R Z4610 u38 38) u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5760 u38 38) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2549 49),(R (R Z7037 u18 18) u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3327⟩,⟨⟨Z917,Z5107,Z917,Z917⟩,⟨(R Z1892 u38 38),(R Z6063 u70 70),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2797,(R (R (R Z7233 u18 18) u82 82) u108 108),Z2797,Z2797⟩,Z3663⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4036,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1259,(R (R Z5387 u38 38) u102 102),Z1259,Z1259⟩,⟨Z2211,(R Z6503 u94 94),Z2211,Z2211⟩,⟨(R u63 Z3037 63),Z7745,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z459,Z4450,Z459,Z459⟩,⟨Z1471,Z5613,Z1471,Z1471⟩,⟨(R Z2398 u102 102),(R (R Z6763 u18 18) u82 82),(R Z2398 u102 102),(R Z2398 u102 102)⟩,(R u63 Z3235 63)⟩,⟨⟨(R Z720 u94 94),Z4710,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R (R Z5798 u38 38) u102 102) u106 106),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u113 Z2632 113),(R Z7132 u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3460⟩,⟨⟨(R (R u20 Z995 20) u24 24),Z5137,(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨(R Z2002 u40 40),Z6135,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2840 127),(R (R (R Z7252 u18 18) u82 82) u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3763,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1084,Z5189,Z1084,Z1084⟩,⟨(R u104 (R Z2079 u102 102) 104),(R (R Z6184 u18 18) u82 82),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R u104 Z2897 104),(R (R Z7290 u18 18) u82 82),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨Z261,Z4186,Z261,Z261⟩,⟨Z1301,(R (R Z5512 u38 38) u102 102),Z1301,Z1301⟩,⟨(R (R Z2268 u12 12) u60 60),Z6587,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,(R u124 (R Z3121 u108 108) 124)⟩,⟨⟨(R u79 Z550 79),(R (R Z4518 u38 38) u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1511,(R Z5692 u106 106),Z1511,Z1511⟩,⟨(R u49 Z2509 49),(R Z6876 u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u79 Z750 79),(R (R Z4850 u38 38) u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1812,(R Z5851 u106 106),Z1812,Z1812⟩,⟨(R u49 Z2706 49),(R (R Z7182 u18 18) u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3577⟩⟩,⟨⟨⟨Z35,Z3829,Z35,Z35⟩,⟨(R u88 Z1161 88),Z5342,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2130 u106 106),(R (R Z6211 u18 18) u82 82),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2946 113),Z7648,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z343 79),Z4312,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1370,(R Z5544 u106 106),Z1370,Z1370⟩,⟨Z2340,Z6672,Z2340,Z2340⟩,(R u127 Z3165 127)⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z4588,(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5732 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2535 113),(R (R (R Z6987 u70 70) u94 94) u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,(R u127 (R u124 Z3297 124) 127)⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z5081 u106 106),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R Z1843 u40 40),Z6018,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2768,(R (R Z7218 u18 18) u82 82),Z2768,Z2768⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3879,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1224 88),Z5372,(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨Z2148,(R (R Z6232 u18 18) u82 82),Z2148,Z2148⟩,⟨(R Z2991 u60 60),(R (R Z7718 u94 94) u108 108),(R Z2991 u60 60),(R Z2991 u60 60)⟩⟩,⟨⟨(R u1 Z424 1),Z4406,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u76 Z1426 76),(R Z5569 u106 106),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2364,(R (R Z6749 u18 18) u82 82),Z2364,Z2364⟩,Z3214⟩,⟨⟨Z671,Z4628,Z671,Z671⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5769 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2572 113),(R (R Z7043 u18 18) u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3380⟩,⟨⟨Z961,Z5111,Z961,Z961⟩,⟨Z1897,(R Z6079 u70 70),Z1897,Z1897⟩,⟨(R Z2803 u102 102),(R (R Z7237 u18 18) u82 82),(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3670⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4134,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1265,(R Z5399 u106 106),Z1265,Z1265⟩,⟨Z2231,Z6535,Z2231,Z2231⟩,⟨(R u127 (R u124 Z3051 124) 127),(R Z7759 u108 108),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R Z483 u12 12),Z4460,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1493,(R Z5637 u106 106),Z1493,Z1493⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6830 u94 94),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u63 Z3241 63)⟩,⟨⟨(R u15 Z728 15),Z4757,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1765,(R (R Z5803 u38 38) u102 102),Z1765,Z1765⟩,⟨(R u113 Z2636 113),(R Z7140 u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3508⟩,⟨⟨Z1046,Z5142,Z1046,Z1046⟩,⟨(R u104 Z2009 104),Z6147,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z2849 127),(R (R (R Z7260 u18 18) u82 82) u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3774,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1097 u18 18) u24 24),(R Z5320 u106 106),(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨Z2083,(R (R (R Z6191 u18 18) u82 82) u94 94),Z2083,Z2083⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z7321 u94 94),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R Z273 u38 38),Z4264,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1317,(R (R Z5523 u38 38) u102 102),Z1317,Z1317⟩,⟨Z2304,Z6607,Z2304,Z2304⟩,(R u63 Z3125 63)⟩,⟨⟨(R u79 Z557 79),(R Z4526 u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1515,(R Z5710 u106 106),Z1515,Z1515⟩,⟨(R u49 Z2518 49),(R Z6899 u70 70),(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z754 79),(R Z4861 u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1817,(R Z5955 u70 70),Z1817,Z1817⟩,⟨(R u113 Z2731 113),(R (R Z7186 u18 18) u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3842,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1168,Z5351,Z1168,Z1168⟩,⟨Z2135,(R (R (R Z6216 u18 18) u82 82) u108 108),Z2135,Z2135⟩,⟨(R u113 Z2955 113),Z7657,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z353,Z4356,Z353,Z353⟩,⟨Z1388,Z5550,Z1388,Z1388⟩,⟨Z2344,(R Z6683 u108 108),Z2344,Z2344⟩,Z3182⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4594 u38 38) u102 102) u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1627 u24 24),Z5743,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2539 113),(R Z6999 u70 70),(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3317⟩,⟨⟨(R u79 Z793 79),Z5087,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1854,(R Z6032 u70 70),Z1854,Z1854⟩,⟨(R Z2778 u38 38),(R (R Z7224 u18 18) u82 82),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3978,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 (R Z1231 u84 84) 88),Z5376,(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨Z2152,Z6315,Z2152,Z2152⟩,⟨(R u124 Z3002 124),(R (R Z7723 u94 94) u108 108),(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨(R u65 Z440 65),Z4420,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u124 Z1433 124),Z5577,(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨Z2371,(R (R Z6754 u18 18) u82 82),Z2371,Z2371⟩,Z3224⟩,⟨⟨Z691,(R Z4654 u106 106),Z691,Z691⟩,⟨Z1712,Z5775,Z1712,Z1712⟩,⟨Z2594,(R (R Z7050 u18 18) u82 82),Z2594,Z2594⟩,Z3395⟩,⟨⟨(R Z966 u84 84),(R (R Z5118 u38 38) u102 102),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1918 u102 102),(R Z6091 u70 70),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u63 Z2808 63),(R (R (R Z7242 u18 18) u82 82) u94 94),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3686⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4144,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1283,Z5411,Z1283,Z1283⟩,⟨(R Z2238 u108 108),Z6547,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3062 127),Z7765,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u76 Z488 76),Z4476,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R Z1497 u94 94),Z5659,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6839,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u15 Z734 15),Z4785,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1787,(R (R Z5810 u38 38) u102 102),Z1787,Z1787⟩,⟨(R u20 Z2660 20),Z7162,(R u20 Z2660 20),(R u20 Z2660 20)⟩,Z3524⟩,⟨⟨Z1053,(R (R Z5148 u38 38) u102 102),Z1053,Z1053⟩,⟨(R u104 Z2061 104),Z6155,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z2859,(R (R (R Z7267 u18 18) u82 82) u108 108),Z2859,Z2859⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3813,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1141,Z5329,Z1141,Z1141⟩,⟨Z2104,(R (R Z6196 u18 18) u82 82),Z2104,Z2104⟩,⟨Z2912,(R (R Z7348 u94 94) u108 108),Z2912,Z2912⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4277 u38 38) u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1335 u82 82) u94 94),Z5531,(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2326,Z6616,Z2326,Z2326⟩,(R u63 Z3140 63)⟩,⟨⟨(R u76 Z602 76),Z4542,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1519,Z5716,Z1519,Z1519⟩,⟨(R u113 Z2527 113),(R (R (R (R Z6906 u18 18) u70 70) u82 82) u94 94),(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u15 Z762 15),Z4890,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1822,(R (R Z5964 u18 18) u82 82),Z1822,Z1822⟩,⟨(R u113 Z2739 113),(R (R Z7192 u18 18) u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3849,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1210 88),(R Z5356 u106 106),(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨Z2140,(R (R Z6222 u18 18) u82 82),Z2140,Z2140⟩,⟨Z2965,(R Z7688 u94 94),Z2965,Z2965⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4376,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1393,(R (R Z5555 u38 38) u102 102),Z1393,Z1393⟩,⟨Z2349,Z6700,Z2349,Z2349⟩,Z3197⟩,⟨⟨(R u79 Z647 79),(R (R Z4602 u38 38) u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1631 u24 24),(R (R Z5755 u38 38) u102 102),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2543 49),(R Z7026 u70 70),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3321⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5103,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z1863 104),(R Z6040 u70 70),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2788,(R (R Z7228 u18 18) u82 82),Z2788,Z2788⟩,Z3649⟩⟩,⟨⟨⟨Z139,(R (R Z4014 u38 38) u102 102),Z139,Z139⟩,⟨Z1235,(R (R (R Z5383 u38 38) u102 102) u106 106),Z1235,Z1235⟩,⟨Z2156,(R Z6432 u108 108),Z2156,Z2156⟩,⟨(R Z3016 u106 106),(R Z7727 u94 94),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u65 Z449 65),Z4432,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1454,(R (R Z5599 u38 38) u102 102),Z1454,Z1454⟩,⟨Z2390,(R (R (R Z6759 u18 18) u82 82) u108 108),Z2390,Z2390⟩,(R Z3228 u94 94)⟩,⟨⟨Z704,Z4678,Z704,Z704⟩,⟨Z1736,(R (R Z5792 u38 38) u102 102),Z1736,Z1736⟩,⟨(R u113 Z2621 113),(R (R Z7123 u94 94) u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3420⟩,⟨⟨(R u20 Z979 20),(R Z5131 u106 106),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1923,Z6112,Z1923,Z1923⟩,⟨(R u63 Z2824 63),(R (R (R Z7246 u18 18) u82 82) u94 94),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3701⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4156 u38 38) u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1288,(R Z5424 u106 106),Z1288,Z1288⟩,⟨Z2244,Z6555,Z2244,Z2244⟩,⟨(R u124 Z3106 124),(R Z7833 u108 108),(R u124 Z3106 124),(R u124 Z3106 124)⟩⟩,⟨⟨(R Z510 u106 106),Z4492,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1503,Z5671,Z1503,Z1503⟩,⟨Z2467,Z6848,Z2467,Z2467⟩,(R u127 Z3252 127)⟩,⟨⟨(R u79 Z742 79),(R (R Z4817 u38 38) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1796,(R Z5819 u106 106),Z1796,Z1796⟩,⟨Z2679,(R Z7166 u108 108),Z2679,Z2679⟩,Z3539⟩,⟨⟨Z1063,(R (R (R Z5158 u38 38) u102 102) u106 106),Z1063,Z1063⟩,⟨(R u104 Z2065 104),Z6168,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z7280 u18 18) u82 82),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3760,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1074,(R (R Z5164 u38 38) u102 102),Z1074,Z1074⟩,⟨(R u104 Z2076 104),(R (R Z6175 u18 18) u82 82),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u88 Z2889 88),(R (R (R Z7286 u18 18) u82 82) u108 108),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R Z244 u70 70),Z4174,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1295,Z5469,Z1295,Z1295⟩,⟨(R (R Z2265 u12 12) u60 60),Z6571,(R (R Z2265 u12 12) u60 60),(R (R Z2265 u12 12) u60 60)⟩,⟨(R u124 (R Z3118 u108 108) 124),(R Z7845 u108 108),(R u124 (R Z3118 u108 108) 124),(R u124 (R Z3118 u108 108) 124)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4512,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1508,(R (R Z5677 u38 38) u102 102),Z1508,Z1508⟩,⟨(R u104 Z2494 104),Z6860,(R u104 Z2494 104),(R u104 Z2494 104)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z747 79),Z4834,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1801,(R Z5844 u106 106),Z1801,Z1801⟩,⟨(R u124 Z2690 124),(R (R (R Z7177 u18 18) u82 82) u94 94),(R u124 Z2690 124),(R u124 Z2690 124)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3826,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 Z1156 88),Z5336,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2122,(R (R Z6203 u18 18) u82 82),Z2122,Z2122⟩,⟨(R u49 Z2932 49),Z7643,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4288 u106 106),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1364,Z5538,Z1364,Z1364⟩,⟨Z2331,Z6660,Z2331,Z2331⟩,(R u127 Z3162 127)⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z4572,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5721 u38 38) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2532 113),(R (R (R Z6915 u18 18) u70 70) u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u79 Z786 79),Z5077,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1833,Z5999,Z1833,Z1833⟩,⟨Z2753,(R (R Z7215 u18 18) u82 82),Z2753,Z2753⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3874,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1218 88),(R Z5366 u106 106),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2145,(R (R Z6228 u18 18) u82 82),Z2145,Z2145⟩,⟨(R Z2988 u60 60),(R Z7696 u94 94),(R Z2988 u60 60),(R Z2988 u60 60)⟩⟩,⟨⟨Z406,(R (R Z4388 u38 38) u102 102),Z406,Z406⟩,⟨(R u20 Z1405 20),(R Z5566 u106 106),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2358,(R Z6728 u70 70),Z2358,Z2358⟩,Z3208⟩,⟨⟨(R u79 Z659 79),(R (R Z4612 u38 38) u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5761 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2568 113),(R (R Z7040 u18 18) u82 82),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3352⟩,⟨⟨(R u20 Z922 20),(R Z5108 u106 106),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R Z1893 u38 38),(R Z6067 u70 70),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2800 u102 102),(R (R Z7234 u18 18) u82 82),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3665⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4040,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1260,(R (R Z5389 u38 38) u102 102),Z1260,Z1260⟩,⟨Z2212,(R (R Z6515 u94 94) u108 108),Z2212,Z2212⟩,⟨(R u127 (R u124 Z3045 124) 127),(R Z7754 u108 108),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨Z478,Z4454,Z478,Z478⟩,⟨Z1490,(R (R (R Z5618 u38 38) u102 102) u106 106),Z1490,Z1490⟩,⟨(R (R Z2399 u102 102) u106 106),Z6819,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,(R u63 Z3237 63)⟩,⟨⟨(R (R Z721 u70 70) u94 94),Z4712,(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨(R Z1761 u102 102),(R (R (R Z5799 u38 38) u102 102) u106 106),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2633 113),Z7133,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3464⟩,⟨⟨(R (R u20 (R Z996 u18 18) 20) u24 24),Z5138,(R (R u20 (R Z996 u18 18) 20) u24 24),(R (R u20 (R Z996 u18 18) 20) u24 24)⟩,⟨(R u104 Z2004 104),Z6136,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z2841 127),(R (R Z7254 u18 18) u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3764,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1085,Z5191,Z1085,Z1085⟩,⟨(R u104 (R Z2080 u102 102) 104),(R (R Z6186 u18 18) u82 82),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u88 Z2898 88),(R (R Z7291 u18 18) u82 82),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R Z270 u38 38),Z4258,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1304,(R Z5514 u106 106),Z1304,Z1304⟩,⟨Z2295,Z6588,Z2295,Z2295⟩,(R u124 (R Z3122 u108 108) 124)⟩,⟨⟨(R u79 Z551 79),(R (R Z4519 u38 38) u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1512,Z5704,Z1512,Z1512⟩,⟨(R u49 Z2510 49),(R (R (R Z6884 u18 18) u70 70) u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u79 Z751 79),Z4855,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1813,Z5853,Z1813,Z1813⟩,⟨(R u49 Z2707 49),(R (R (R Z7183 u18 18) u82 82) u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3830,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 Z1162 88),(R (R Z5343 u38 38) u102 102),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2131 u106 106),(R (R Z6212 u18 18) u82 82),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2947 113),Z7649,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4334 u38 38) u102 102),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1371,Z5545,Z1371,Z1371⟩,⟨Z2341,(R Z6675 u108 108),Z2341,Z2341⟩,(R u127 Z3166 127)⟩,⟨⟨(R (R u76 Z617 76) u108 108),(R (R Z4590 u38 38) u102 102),(R (R u76 Z617 76) u108 108),(R (R u76 Z617 76) u108 108)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5733 u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2536 113),(R Z6992 u70 70),(R u113 Z2536 113),(R u113 Z2536 113)⟩,(R u127 Z3298 127)⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z5082,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u104 Z1845 104),Z6019,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R Z2774 u38 38),(R (R Z7219 u18 18) u82 82),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3880,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1228 88),(R (R Z5373 u38 38) u102 102),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2149,(R Z6275 u108 108),Z2149,Z2149⟩,⟨(R u124 Z2992 124),(R Z7719 u94 94),(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R u1 Z426 1),Z4408,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u124 Z1427 124),(R Z5571 u106 106),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨Z2367,(R (R Z6751 u18 18) u82 82),Z2367,Z2367⟩,Z3215⟩,⟨⟨Z688,Z4636,Z688,Z688⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5770 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2573 113),(R (R Z7044 u18 18) u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3392⟩,⟨⟨Z962,Z5114,Z962,Z962⟩,⟨Z1911,(R Z6080 u70 70),Z1911,Z1911⟩,⟨(R Z2804 u102 102),(R (R (R Z7238 u18 18) u82 82) u94 94),(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3680⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4136,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1273,(R Z5402 u106 106),Z1273,Z1273⟩,⟨Z2235,Z6536,Z2235,Z2235⟩,⟨(R u127 Z3056 127),(R Z7760 u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z484,Z4466,Z484,Z484⟩,⟨(R Z1494 u94 94),Z5653,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6834 u94 94) u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u63 Z3244 63)⟩,⟨⟨(R u15 Z730 15),(R (R Z4759 u38 38) u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1770,(R (R Z5804 u38 38) u102 102),Z1770,Z1770⟩,⟨Z2645,Z7142,Z2645,Z2645⟩,Z3510⟩,⟨⟨Z1048,Z5143,Z1048,Z1048⟩,⟨(R u104 Z2010 104),Z6148,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z2850 127),(R (R Z7262 u18 18) u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3793,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 Z1106 88),Z5323,(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨Z2084,(R (R (R Z6192 u18 18) u82 82) u94 94),Z2084,Z2084⟩,⟨(R u88 Z2903 88),(R Z7332 u94 94),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z300,Z4266,Z300,Z300⟩,⟨Z1318,(R Z5525 u106 106),Z1318,Z1318⟩,⟨Z2316,Z6608,Z2316,Z2316⟩,(R u63 Z3127 63)⟩,⟨⟨(R u76 Z593 76),Z4530,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1516,Z5711,Z1516,Z1516⟩,⟨(R u49 Z2524 49),(R (R (R Z6901 u18 18) u70 70) u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u79 Z757 79),Z4864,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1818,Z5960,Z1818,Z1818⟩,⟨(R u113 Z2732 113),(R (R Z7187 u18 18) u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3843,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1171,Z5352,Z1171,Z1171⟩,⟨Z2137,(R (R Z6218 u18 18) u82 82),Z2137,Z2137⟩,⟨(R u113 Z2956 113),Z7674,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4370,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1389,(R (R Z5551 u38 38) u102 102),Z1389,Z1389⟩,⟨Z2345,(R Z6688 u108 108),Z2345,Z2345⟩,Z3194⟩,⟨⟨(R u15 Z634 15),(R (R (R Z4596 u38 38) u102 102) u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1628 u24 24),Z5749,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2540 113),(R (R Z7004 u70 70) u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3318⟩,⟨⟨(R u79 Z794 79),Z5088,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u104 Z1856 104),(R (R (R Z6034 u18 18) u70 70) u82 82),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R Z2779 u38 38),(R (R Z7225 u18 18) u82 82),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4000,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1232 88),Z5378,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z2153,Z6319,Z2153,Z2153⟩,⟨(R u124 Z3004 124),(R (R Z7724 u94 94) u108 108),(R u124 Z3004 124),(R u124 Z3004 124)⟩⟩,⟨⟨(R u65 Z441 65),Z4422,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u124 (R u76 Z1436 76) 124),Z5583,(R u124 (R u76 Z1436 76) 124),(R u124 (R u76 Z1436 76) 124)⟩,⟨Z2377,(R (R Z6755 u18 18) u82 82),Z2377,Z2377⟩,(R Z3225 u94 94)⟩,⟨⟨Z693,(R Z4658 u106 106),Z693,Z693⟩,⟨Z1726,(R (R (R Z5789 u38 38) u102 102) u106 106),Z1726,Z1726⟩,⟨(R u49 Z2597 49),(R (R Z7052 u18 18) u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3397⟩,⟨⟨(R Z967 u84 84),Z5127,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1919 u102 102),(R (R Z6103 u18 18) u82 82),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z2811 63),(R (R (R (R Z7243 u18 18) u82 82) u94 94) u108 108),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4146,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1285,Z5414,Z1285,Z1285⟩,⟨(R Z2240 u108 108),Z6548,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3063 127),(R Z7782 u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u76 Z496 76),(R (R Z4478 u38 38) u102 102),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1499,Z5662,Z1499,Z1499⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6840,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u15 Z735 15),(R (R Z4790 u38 38) u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1788,(R (R Z5811 u38 38) u102 102),Z1788,Z1788⟩,⟨(R u20 Z2666 20),(R Z7163 u108 108),(R u20 Z2666 20),(R u20 Z2666 20)⟩,Z3525⟩,⟨⟨Z1057,Z5153,Z1057,Z1057⟩,⟨(R u104 Z2062 104),Z6156,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨Z2870,(R (R Z7271 u18 18) u82 82),Z2870,Z2870⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3814,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1142,Z5330,Z1142,Z1142⟩,⟨Z2105,(R (R Z6198 u18 18) u82 82),Z2105,Z2105⟩,⟨(R u49 Z2920 49),(R Z7349 u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4278 u38 38) u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1336 u82 82) u94 94),Z5532,(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2327,Z6619,Z2327,Z2327⟩,(R u127 Z3151 127)⟩,⟨⟨(R u76 Z603 76),Z4550,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1520,(R (R Z5717 u38 38) u102 102),Z1520,Z1520⟩,⟨(R u113 Z2528 113),(R (R (R Z6907 u18 18) u70 70) u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,(R u63 Z3274 63)⟩,⟨⟨(R u15 Z766 15),Z4900,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1826,Z5990,Z1826,Z1826⟩,⟨(R u113 Z2743 113),(R (R Z7193 u18 18) u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3854,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1211 88),Z5359,(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨Z2141,(R (R Z6223 u18 18) u82 82),Z2141,Z2141⟩,⟨Z2972,(R Z7691 u94 94),Z2972,Z2972⟩⟩,⟨⟨(R u88 Z385 88),Z4378,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1394,(R (R Z5556 u38 38) u102 102),Z1394,Z1394⟩,⟨Z2351,Z6703,Z2351,Z2351⟩,Z3198⟩,⟨⟨(R u79 Z648 79),(R (R Z4604 u38 38) u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u88 Z1649 88),(R (R Z5756 u38 38) u102 102),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2544 49),(R (R Z7027 u70 70) u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3324⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5104,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1868 u108 108),(R Z6043 u70 70),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2790,(R (R Z7229 u18 18) u82 82),Z2790,Z2790⟩,Z3651⟩⟩,⟨⟨⟨Z141,(R (R Z4016 u38 38) u102 102),Z141,Z141⟩,⟨Z1236,(R (R Z5384 u38 38) u102 102),Z1236,Z1236⟩,⟨Z2189,Z6455,Z2189,Z2189⟩,⟨Z3018,(R Z7729 u94 94),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4434 u38 38) u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1456,(R Z5601 u106 106),Z1456,Z1456⟩,⟨(R (R Z2395 u102 102) u106 106),(R (R Z6760 u18 18) u82 82),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,(R Z3229 u94 94)⟩,⟨⟨Z710,Z4680,Z710,Z710⟩,⟨(R Z1737 u38 38),(R (R Z5795 u38 38) u102 102),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2622 113),(R Z7127 u94 94),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3452⟩,⟨⟨(R u20 Z980 20),Z5132,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1977,(R Z6128 u94 94),Z1977,Z1977⟩,⟨(R u63 Z2826 63),(R (R (R Z7247 u18 18) u82 82) u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4162 u106 106),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1289,Z5454,Z1289,Z1289⟩,⟨Z2247,Z6556,Z2247,Z2247⟩,⟨(R u124 Z3108 124),(R Z7834 u108 108),(R u124 Z3108 124),(R u124 Z3108 124)⟩⟩,⟨⟨Z512,Z4498,Z512,Z512⟩,⟨Z1504,(R (R Z5672 u38 38) u102 102),Z1504,Z1504⟩,⟨(R Z2476 u40 40),Z6850,(R Z2476 u40 40),(R Z2476 u40 40)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u79 Z743 79),(R Z4819 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1797,Z5823,Z1797,Z1797⟩,⟨(R u124 Z2681 124),Z7169,(R u124 Z2681 124),(R u124 Z2681 124)⟩,Z3542⟩,⟨⟨Z1064,(R (R Z5159 u38 38) u102 102),Z1064,Z1064⟩,⟨(R u104 Z2066 104),(R (R Z6170 u18 18) u82 82),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z7282 u18 18) u82 82),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3746⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28696 ok28696)
