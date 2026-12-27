import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s32224 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178841) (lf 57349) (lf 57349)) (node (lf 221199) (lf 8855401018067335692328) (lf 221199) (lf 221199)) (node (lf 11953940565910645915652) (lf 14966931530) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16712016041) (lf 8117450179329202356244) (lf 16712016041) (lf 16712016041))) (node (node (lf 79790579942186610048679940) (lf 1116982327450206224) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 6715398561535624495238) (lf 136351925076026) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 113813078204559) (lf 945864786217418822) (lf 113813078204559) (lf 113813078204559)) (node (lf 140753663525096) (lf 801732000922091558) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 13892706439) (lf 1135009371618508858) (lf 13892706439) (lf 13892706439)) (node (lf 131403384971431) (lf 1004423672310235144) (lf 131403384971431) (lf 131403384971431)) (node (lf 135804116164807) (lf 6789149491433807593480) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980599005) (lf 950352) (lf 16980599005) (lf 16980599005))) (node (node (lf 14429659287) (lf 9150404799263056248856) (lf 14429659287) (lf 14429659287)) (node (lf 11511308765289750265880) (lf 1062972117538930708) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 106994141370981130044981282) (lf 115458116829196) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490077) (lf 1062977063193772136) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1204363) (lf 3178857) (lf 1204363) (lf 1204363)) (node (lf 1826959) (lf 1116998268757737516) (lf 1826959) (lf 1826959)) (node (lf 8486466157489704943750) (lf 15839518828) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1941613) (lf 108862657576996) (lf 1941613) (lf 1941613))) (node (node (lf 10268844169) (lf 878301993364799516) (lf 10268844169) (lf 10268844169)) (node (lf 10920940896786378440712) (lf 136353267253326) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 102158438020456222141603906) (lf 1004418179181199434) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13724936103172250681428) (lf 127554758180906) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 87970662154376) (lf 14631067738) (lf 87970662154376) (lf 87970662154376)) (node (lf 16308920467) (lf 9396019212) (lf 16308920467) (lf 16308920467)) (node (lf 189124053729304) (lf 7305712368694143107080) (lf 189124053729304) (lf 189124053729304)) (node (lf 2056439) (lf 882803391284674610) (lf 2056439) (lf 2056439))) (node (node (lf 88520954912905) (lf 136349643374616) (lf 88520954912905) (lf 88520954912905)) (node (lf 136902151184537) (lf 909832139095752740) (lf 136902151184537) (lf 136902151184537)) (node (lf 1876069) (lf 7453367388276404027404) (lf 1876069) (lf 1876069)) (lf 3391789))) (node (node (node (lf 4630814725) (lf 3342709) (lf 4630814725) (lf 4630814725)) (node (lf 1335331) (lf 9150539919346505515054) (lf 1335331) (lf 1335331)) (node (lf 129206509461643) (lf 1044940128856637490) (lf 129206509461643) (lf 129206509461643)) (node (lf 138554371817700) (lf 882795692287361060) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 13624369291) (lf 981877088682983464) (lf 13624369291) (lf 13624369291)) (node (lf 1044936279962468488) (lf 136355548954736) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8929206032956583854226) (lf 1044950569250971730) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 9150697582724241866934) (lf 129754318340146) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 7748434236364146507923) (lf 9150341744470226436112) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772796951) (lf 1044940126306500620) (lf 31339772796951) (lf 31339772796951)) (node (lf 9224371956382669815962) (lf 1044909888126124040) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249050873) (lf 8707809059874974351416) (lf 17249050873) (lf 17249050873))) (node (node (lf 10537361547) (lf 131951865233436) (lf 10537361547) (lf 10537361547)) (node (lf 1532061) (lf 14966636582) (lf 1532061) (lf 1532061)) (node (lf 15369543845) (lf 1062926485121794060) (lf 15369543845) (lf 15369543845)) (lf 3391803))) (node (node (node (lf 4765048839) (lf 102265520676922) (lf 4765048839) (lf 4765048839)) (node (lf 10773348923200854310916) (lf 9150539923744552026166) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7315480589) (lf 122607895478328) (lf 7315480589) (lf 7315480589)) (node (lf 1974385) (lf 1044925281288912932) (lf 1974385) (lf 1974385))) (node (node (lf 85771571798148) (lf 136350381572140) (lf 85771571798148) (lf 85771571798148)) (node (lf 8633913991695749628042) (lf 14966390792) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327672045637) (lf 6272523563778688778248) (lf 64327672045637) (lf 64327672045637)) (node (lf 8389615707) (lf 127556503011396) (lf 8389615707) (lf 8389615707))) (node (node (lf 117108525703317) (lf 7084306412609045069848) (lf 117108525703317) (lf 117108525703317)) (node (lf 7010591510958326464662) (lf 882786897200971796) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510666338460) (lf 91268860657676) (lf 121510666338460) (lf 121510666338460)) (node (lf 3211529) (lf 8707854102468317904964) (lf 3211529) (lf 3211529))) (node (node (lf 10478164982626875768844) (lf 7822239234749645635624) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1581121) (lf 828755796300333098) (lf 1581121) (lf 1581121)) (node (lf 1908841) (lf 97866467393556) (lf 1908841) (lf 1908841)) (lf 3162439)))) (node (node (node (node (lf 155659) (lf 3391835) (lf 155659) (lf 155659)) (node (lf 1319067) (lf 138549740404776) (lf 1319067) (lf 1319067)) (node (lf 1026937276495052932) (lf 1826896) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315742763) (lf 91270471270436) (lf 7315742763) (lf 7315742763))) (node (node (lf 9740061028098951421958) (lf 878294296514854936) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 8486322024707295297670) (lf 117660629778496) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1071978770998050958) (lf 990900776048754758) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7852679219) (lf 882796791798988838) (lf 7852679219) (lf 7852679219))) (node (node (lf 9346855575561) (lf 13087801408) (lf 9346855575561) (lf 9346855575561)) (node (lf 1071961176664260750) (lf 1062924286098661384) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 999917328870719638) (lf 765686708812726280) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1153060609606910172) (lf 129757136912476) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 14429642887) (lf 9150422813661565763608) (lf 14429642887) (lf 14429642887)) (node (lf 12416639129) (lf 12819136548) (lf 12416639129) (lf 12416639129)) (node (lf 1876163) (lf 9396191244) (lf 1876163) (lf 1876163)) (lf 3490079))) (node (node (node (lf 1597587) (lf 3342697) (lf 1597587) (lf 1597587)) (node (lf 2214830097) (lf 14362001452) (lf 2214830097) (lf 2214830097)) (node (lf 15637979273) (lf 1004403883919212594) (lf 15637979273) (lf 15637979273)) (node (lf 7315742765) (lf 120957285662756) (lf 7315742765) (lf 7315742765))) (node (node (lf 1138699) (lf 10940022812) (lf 1138699) (lf 1138699)) (node (lf 128104447402149) (lf 131955623329876) (lf 128104447402149) (lf 128104447402149)) (node (lf 120410953392339) (lf 1044946171204460618) (lf 120410953392339) (lf 120410953392339)) (node (lf 2023543) (lf 801734197529428010) (lf 2023543) (lf 2023543))) (node (node (lf 3422724115) (lf 16107724912) (lf 3422724115) (lf 3422724115)) (node (lf 12416606373) (lf 1004403881369075724) (lf 12416606373) (lf 12416606373)) (node (lf 104575551798932480008470554) (lf 7453313342881852227592) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2023647) (lf 882806687403638840) (lf 2023647) (lf 2023647))) (node (node (lf 720660063086346376) (lf 92369446043676) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 32439015923739) (lf 945846088077295652) (lf 32439015923739) (lf 32439015923739)) (node (lf 7047258149) (lf 8560172032700990390284) (lf 7047258149) (lf 7047258149)) (lf 3506479))) (node (node (node (lf 13221568645) (lf 3375485) (lf 13221568645) (lf 13221568645)) (node (lf 417827) (lf 136351119769646) (lf 417827) (lf 417827)) (node (lf 1053955576127045770) (lf 1004410481391730744) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7584210991) (lf 7453376408669798318116) (lf 7584210991) (lf 7584210991))) (node (node (lf 24740957921293) (lf 1116985077504344104) (lf 24740957921293) (lf 24740957921293)) (node (lf 58827026571307) (lf 105014367084580) (lf 58827026571307) (lf 58827026571307)) (node (lf 5704933445) (lf 115461539659858) (lf 5704933445) (lf 5704933445)) (node (lf 66528306077753) (lf 111063023042616) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10182981046451145187346) (lf 116557896908816) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 65424633159703) (lf 105012756643852) (lf 65424633159703) (lf 65424633159703)) (node (lf 8389369947) (lf 7453151215494289850380) (lf 8389369947) (lf 8389369947)) (node (lf 17248952513) (lf 1062950674914705464) (lf 17248952513) (lf 17248952513))) (node (node (lf 14698111123) (lf 819747494782402600) (lf 14698111123) (lf 14698111123)) (node (lf 2072769) (lf 1004410480183771174) (lf 2072769) (lf 2072769)) (node (lf 7047274535) (lf 8707854071681992327180) (lf 7047274535) (lf 7047274535)) (lf 3375425))) (node (node (node (lf 13355786375) (lf 734170311808974864) (lf 13355786375) (lf 13355786375)) (node (lf 1368103) (lf 131953610063926) (lf 1368103) (lf 1368103)) (node (lf 7315628113) (lf 945863680263340100) (lf 7315628113) (lf 7315628113)) (node (lf 70926084186193) (lf 6789167522324991524902) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 3154239499) (lf 837769597188259894) (lf 3154239499) (lf 3154239499)) (node (lf 59926403915789) (lf 1004403881100640264) (lf 59926403915789) (lf 59926403915789)) (node (lf 121510330785989) (lf 8707493781512778776584) (lf 121510330785989) (lf 121510330785989)) (node (lf 16980599019) (lf 127556637229126) (lf 16980599019) (lf 16980599019))) (node (node (lf 10537312389) (lf 9297915701458217795608) (lf 10537312389) (lf 10537312389)) (node (lf 9076653868811560468630) (lf 1004411578487455764) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826911) (lf 8707610877302113878028) (lf 1826911) (lf 1826911)) (node (lf 3375377) (lf 8707773038774536716358) (lf 3375377) (lf 3375377))) (node (node (lf 88521223348365) (lf 9297978760649094119464) (lf 88521223348365) (lf 88521223348365)) (node (lf 1441222253865320480) (lf 12819251250) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 13282196222757368004648) (lf 111060607123476) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3359055)))) (node (node (node (node (lf 1138821) (lf 3539291) (lf 1138821) (lf 1138821)) (node (lf 1826977) (lf 11677319212) (lf 1826977) (lf 1826977)) (node (lf 12027736546106338197510) (lf 14765514844) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15906726091) (lf 8560036937906308562980) (lf 15906726091) (lf 15906726091))) (node (node (lf 9731907719) (lf 837759151089598488) (lf 9731907719) (lf 9731907719)) (node (lf 57727112241189) (lf 138551351017536) (lf 57727112241189) (lf 57727112241189)) (node (lf 5436465169) (lf 1062958376529264710) (lf 5436465169) (lf 5436465169)) (node (lf 16577880243) (lf 990883185271996454) (lf 16577880243) (lf 16577880243))) (node (node (lf 10035389081661512728584) (lf 13825761358) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 32439284424723) (lf 666609717040283660) (lf 32439284424723) (lf 32439284424723)) (node (lf 8120885333) (lf 107761266884616) (lf 8120885333) (lf 8120885333)) (node (lf 1007727) (lf 15838642284) (lf 1007727) (lf 1007727))) (node (node (lf 31337759285257) (lf 9298023787849274884120) (lf 31337759285257) (lf 31337759285257)) (node (lf 136901614297257) (lf 860288694903832612) (lf 136901614297257) (lf 136901614297257)) (node (lf 1892547) (lf 8560090967907697573900) (lf 1892547) (lf 1892547)) (lf 3260709))) (node (node (node (lf 1409359877) (lf 3457393) (lf 1409359877) (lf 1409359877)) (node (lf 4362346513) (lf 16912449580) (lf 4362346513) (lf 4362346513)) (node (lf 127556637982856) (lf 891810589130145842) (lf 127556637982856) (lf 127556637982856)) (node (lf 7315693613) (lf 7305712384087305895972) (lf 7315693613) (lf 7315693613))) (node (node (lf 5033517067) (lf 1116999920441557020) (lf 5033517067) (lf 5033517067)) (node (lf 101716168319113) (lf 119861129461846) (lf 101716168319113) (lf 101716168319113)) (node (lf 120410819158163) (lf 122609103437898) (lf 120410819158163) (lf 120410819158163)) (node (lf 16712130791) (lf 101167015591986) (lf 16712130791) (lf 16712130791))) (node (node (lf 10403094675) (lf 16913031292) (lf 10403094675) (lf 10403094675)) (node (lf 12013838485) (lf 1004411577950584844) (lf 12013838485) (lf 12013838485)) (node (lf 138003542139091) (lf 8707691939896383438856) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445859000902036996286) (lf 882806689819557944) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 828750302635262088) (lf 9150404801462079504412) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12550824107) (lf 1044940127917113380) (lf 12550824107) (lf 12550824107)) (node (lf 7852564549) (lf 8560181039900245147660) (lf 7852564549) (lf 7852564549)) (lf 3326259))) (node (node (node (lf 11074183301) (lf 3359103) (lf 11074183301) (lf 11074183301)) (node (lf 1466531) (lf 9150422830154240180278) (lf 1466531) (lf 1466531)) (node (lf 6241787979) (lf 105015709139000) (lf 6241787979) (lf 6241787979)) (node (lf 16175194319) (lf 8117477209723059650596) (lf 16175194319) (lf 16175194319))) (node (node (lf 3020136461) (lf 102265520603180) (lf 3020136461) (lf 3020136461)) (node (lf 90068884532267569981440010) (lf 666607518017028104) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 46734814781461) (lf 1062970465587028060) (lf 46734814781461) (lf 46734814781461)) (node (lf 141303956185273) (lf 127555697705016) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 86321931657363) (lf 131951059927056) (lf 86321931657363) (lf 86321931657363)) (node (lf 101717107957927) (lf 1004392886789505044) (lf 101717107957927) (lf 101717107957927)) (node (lf 6241820701) (lf 90169349013516) (lf 6241820701) (lf 6241820701)) (node (lf 3195139) (lf 909834882237677636) (lf 3195139) (lf 3195139))) (node (node (lf 8043618171440365453450) (lf 954855485616783400) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 532543) (lf 1004423674323501094) (lf 532543) (lf 532543)) (node (lf 15638257863) (lf 90169885884436) (lf 15638257863) (lf 15638257863)) (lf 3506497))) (node (node (node (lf 13355901063) (lf 819744752043212816) (lf 13355901063) (lf 13355901063)) (node (lf 56628540153895) (lf 105565599039546) (lf 56628540153895) (lf 56628540153895)) (node (lf 6241689613) (lf 1044942878508122180) (lf 6241689613) (lf 6241689613)) (node (lf 13577380161132323209296) (lf 108862791794726) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 5301985295) (lf 12215148598) (lf 5301985295) (lf 5301985295)) (node (lf 1351139264859242508) (lf 1004411577682149384) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 120960574963908) (lf 6125057697579801018376) (lf 120960574963908) (lf 120960574963908)) (node (lf 16846315707) (lf 120959835799626) (lf 16846315707) (lf 16846315707))) (node (node (lf 7822122132367603810436) (lf 1116976278525018136) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 66524816023607) (lf 122605479264276) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827035) (lf 8560054939110678544396) (lf 1827035) (lf 1827035)) (node (lf 3522833) (lf 8707809069770579001418) (lf 3522833) (lf 3522833))) (node (node (lf 10537312397) (lf 8855301938875533361192) (lf 10537312397) (lf 10537312397)) (node (lf 581699) (lf 13154902084) (lf 581699) (lf 581699)) (node (lf 16712016103) (lf 129752305074196) (lf 16712016103) (lf 16712016103)) (lf 3539279)))) (node (node (node (node (lf 1138823) (lf 3195235) (lf 1138823) (lf 1138823)) (node (lf 1237135) (lf 1116992771199516716) (lf 1237135) (lf 1237135)) (node (lf 13893165191) (lf 15570108511) (lf 13893165191) (lf 13893165191)) (node (lf 16846250187) (lf 8560054952304818077732) (lf 16846250187) (lf 16846250187))) (node (node (lf 9731907717) (lf 1116999920173121560) (lf 9731907717) (lf 9731907717)) (node (lf 31338833158153) (lf 117661569302606) (lf 31338833158153) (lf 31338833158153)) (node (lf 1728595) (lf 122608835002438) (lf 1728595) (lf 1728595)) (node (lf 1126035163082014898) (lf 108863060230186) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 720655664502898824) (lf 14228414548) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 12550856883) (lf 1004393985764278284) (lf 12550856883) (lf 12550856883)) (node (lf 189124053745748) (lf 120955406614536) (lf 189124053745748) (lf 189124053745748)) (node (lf 2105591) (lf 7748461271151486107698) (lf 2105591) (lf 2105591))) (node (node (lf 2214797321) (lf 9150539907251877609496) (lf 2214797321) (lf 2214797321)) (node (lf 16711688377) (lf 1004410480049553444) (lf 16711688377) (lf 16711688377)) (node (lf 1925283) (lf 8117396131735627300876) (lf 1925283) (lf 1925283)) (lf 3309863))) (node (node (node (lf 2483134469) (lf 3178869) (lf 2483134469) (lf 2483134469)) (node (lf 10805780625) (lf 105564793733166) (lf 10805780625) (lf 10805780625)) (node (lf 6107553867) (lf 1004413779524010034) (lf 6107553867) (lf 6107553867)) (node (lf 1135039063399416036) (lf 828752496758816804) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 13624254603) (lf 864783498371137576) (lf 13624254603) (lf 13624254603)) (node (lf 828755251310133384) (lf 138552827412566) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 133605361344659) (lf 990907379560972370) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577880247) (lf 11946033202) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161207443) (lf 83572547584016) (lf 14161207443) (lf 14161207443)) (node (lf 1351829) (lf 122604942393356) (lf 1351829) (lf 1351829)) (node (lf 9224371956933029675210) (lf 8707754990291166740488) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8658067521) (lf 8707773031077955321912) (lf 8658067521) (lf 8658067521))) (node (node (lf 3959644179) (lf 113260167282716) (lf 3959644179) (lf 3959644179)) (node (lf 9224227823600260169882) (lf 105014367256612) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15638241477) (lf 8117477196528920117260) (lf 15638241477) (lf 15638241477)) (lf 3211577))) (node (node (node (lf 1105927) (lf 3539327) (lf 1105927) (lf 1105927)) (node (lf 10773096719422698307588) (lf 9150449851752004452406) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 7315480645) (lf 1044940129259290680) (lf 7315480645) (lf 7315480645)) (node (lf 16040911055) (lf 1062939679261327396) (lf 16040911055) (lf 16040911055))) (node (node (lf 702640716170477700) (lf 119857706909740) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 837765199679471754) (lf 1004392885984198664) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6241820693) (lf 127556167565416) (lf 6241820693) (lf 6241820693)) (node (lf 136905708339384) (lf 111063828348996) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 117108525670547) (lf 85772107743256) (lf 117108525670547) (lf 117108525670547)) (node (lf 135802102669463) (lf 14966489108) (lf 135802102669463) (lf 135802102669463)) (node (lf 121510733455517) (lf 738667310071709708) (lf 121510733455517) (lf 121510733455517)) (node (lf 3293443) (lf 909834884653596740) (lf 3293443) (lf 3293443))) (node (node (lf 85837127537679366701088780) (lf 1134999473395957800) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1581247) (lf 122606687518758) (lf 1581247) (lf 1581247)) (node (lf 16577781959) (lf 8707601874500905631764) (lf 16577781959) (lf 16577781959)) (lf 3195205))) (node (node (node (lf 13745036271623) (lf 963859940119330832) (lf 13745036271623) (lf 13745036271623)) (node (lf 100616656707719) (lf 117660227125306) (lf 100616656707719) (lf 100616656707719)) (node (lf 44535523139655) (lf 909835989198389318) (lf 44535523139655) (lf 44535523139655)) (node (lf 1153054011731837160) (lf 120957419880486) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 13892722831) (lf 864793393975787578) (lf 13892722831) (lf 13892722831)) (node (lf 11142328850567594852390) (lf 945830694914506760) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1761367) (lf 738665111048454152) (lf 1761367) (lf 1761367)) (node (lf 2072701) (lf 14093533264) (lf 2072701) (lf 2072701))) (node (node (lf 5838921751) (lf 6863008534118911098904) (lf 5838921751) (lf 5838921751)) (node (lf 35737953443865) (lf 1004423673115541524) (lf 35737953443865) (lf 35737953443865)) (node (lf 942181) (lf 107761535320076) (lf 942181) (lf 942181)) (node (lf 3293461) (lf 1062970465587003472) (lf 3293461) (lf 3293461))) (node (node (lf 8117288054694580748428) (lf 8855364989270316662824) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1630403) (lf 13288333382) (lf 1630403) (lf 1630403)) (node (lf 15638241449) (lf 7748461254658811691028) (lf 15638241449) (lf 15638241449)) (lf 3277139))))) (node (node (node (node (node (lf 155653) (lf 3211609) (lf 155653) (lf 155653)) (node (lf 778267) (lf 119858042454056) (lf 778267) (lf 778267)) (node (lf 15369674949) (lf 655423) (lf 15369674949) (lf 15369674949)) (node (lf 9150666052579048063144) (lf 8707745989688981749780) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 9739988966106397196292) (lf 1134996725959720976) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8486322024707362447522) (lf 113262583201856) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 131405532684431) (lf 945864779774967878) (lf 131405532684431) (lf 131405532684431)) (node (lf 1990771) (lf 8560118003799113007142) (lf 1990771) (lf 1990771))) (node (node (lf 13892968591) (lf 927847087293972544) (lf 13892968591) (lf 13892968591)) (node (lf 131403384938639) (lf 1044940126038065160) (lf 131403384938639) (lf 131403384938639)) (node (lf 118211661586583) (lf 8560036922513145774088) (lf 118211661586583) (lf 118211661586583)) (node (lf 17249050861) (lf 129756465823826) (lf 17249050861) (lf 17249050861))) (node (node (lf 12282159251) (lf 9297978751853001097240) (lf 12282159251) (lf 12282159251)) (node (lf 11511308769138242289688) (lf 122605479559188) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 1892581) (lf 120955675049996) (lf 1892581) (lf 1892581)) (lf 3522845))) (node (node (node (lf 1335435) (lf 3211625) (lf 1335435) (lf 1335435)) (node (lf 8191210140627507527822) (lf 13825065004) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15637995717) (lf 1564788) (lf 15637995717) (lf 15637995717)) (node (lf 68727060930667) (lf 111061680865316) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 11342585993) (lf 837759151358033948) (lf 11342585993) (lf 11342585993)) (node (lf 10920940896786378424328) (lf 138552290541646) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 102157552558725185994768402) (lf 990902981514461258) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13724918087124272316500) (lf 129753781469226) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1204243) (lf 14631329882) (lf 1204243) (lf 1204243)) (node (lf 133603213631667) (lf 14966423564) (lf 133603213631667) (lf 133603213631667)) (node (lf 1794139) (lf 7748434226463977652232) (lf 1794139) (lf 1794139)) (node (lf 2056431) (lf 891810590539431986) (lf 2056431) (lf 2056431))) (node (node (lf 101715094446217) (lf 138548666662936) (lf 101715094446217) (lf 101715094446217)) (node (lf 136901614182553) (lf 909817291058266148) (lf 136901614182553) (lf 136901614182553)) (node (lf 7315726437) (lf 882782498147827724) (lf 7315726437) (lf 7315726437)) (lf 3457325))) (node (node (node (lf 9463472261) (lf 3449251) (lf 9463472261) (lf 9463472261)) (node (lf 303139) (lf 117659421818926) (lf 303139) (lf 303139)) (node (lf 129207314768011) (lf 1062954527366152242) (lf 129207314768011) (lf 129207314768011)) (node (lf 138554573168868) (lf 8560172045895129923620) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 13624500363) (lf 11275624488) (lf 13624500363) (lf 13624500363)) (node (lf 1044936279962452104) (lf 138554572243056) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 8929206034056095482002) (lf 1062964973599031378) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2039929) (lf 11946328114) (lf 2039929) (lf 2039929))) (node (node (lf 1220629) (lf 9664036880) (lf 1220629) (lf 1220629)) (node (lf 31339772698647) (lf 1044912086343999500) (lf 31339772698647) (lf 31339772698647)) (node (lf 1810525) (lf 1062924286635638792) (lf 1810525) (lf 1810525)) (node (lf 17249050865) (lf 945857084602859576) (lf 17249050865) (lf 17249050865))) (node (node (lf 12550643867) (lf 136349911810076) (lf 12550643867) (lf 12550643867)) (node (lf 2072763) (lf 1004400584578973734) (lf 2072763) (lf 2072763)) (node (lf 1062977070777794724) (lf 8560235083095773691916) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3506491))) (node (node (node (lf 9597689991) (lf 105564055560256) (lf 9597689991) (lf 9597689991)) (node (lf 11342749829) (lf 117659958689846) (lf 11342749829) (lf 11342749829)) (node (lf 6241787973) (lf 891820484734795844) (lf 6241787973) (lf 6241787973)) (node (lf 62129856946281) (lf 1062939679798427684) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1171471) (lf 138549404860460) (lf 1171471) (lf 1171471)) (node (lf 24741897609229) (lf 860285394489851912) (lf 24741897609229) (lf 24741897609229)) (node (lf 51132995510293) (lf 76974940848136) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389615675) (lf 129755526299716) (lf 8389615675) (lf 8389615675))) (node (node (lf 10268876933) (lf 92369177608216) (lf 10268876933) (lf 10268876933)) (node (lf 9076653869361651925158) (lf 1004410478975811604) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1135028616763703452) (lf 7231871351402665394188) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3260681) (lf 8707908145663846449220) (lf 3260681) (lf 3260681))) (node (node (lf 86322065875085) (lf 100066832859176) (lf 86322065875085) (lf 86322065875085)) (node (lf 1441187619047669792) (lf 909832139498405930) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 66528037642281) (lf 101165002326036) (lf 66528037642281) (lf 66528037642281)) (lf 3211591)))) (node (node (node (node (lf 286739) (lf 3440987) (lf 286739) (lf 286739)) (node (lf 1319063) (lf 9150666016837537234984) (lf 1319063) (lf 1319063)) (node (lf 1630279) (lf 14094426194) (lf 1630279) (lf 1630279)) (node (lf 7181262891) (lf 6789149506826970382372) (lf 7181262891) (lf 7181262891))) (node (node (lf 9740061028098951421956) (lf 89620398571544) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 1384489) (lf 119859653066816) (lf 1384489) (lf 1384489)) (node (lf 1071978770998018190) (lf 1004423676470984774) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8255332403) (lf 8707745999584586399782) (lf 8255332403) (lf 8255332403))) (node (node (lf 44531361882121) (lf 1116999922857476160) (lf 44531361882121) (lf 44531361882121)) (node (lf 1071961176664227982) (lf 105012488208392) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1108007568553951382) (lf 8707628889501600137224) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1056891) (lf 14764900444) (lf 1056891) (lf 1056891))) (node (node (lf 14429905047) (lf 105563317338136) (lf 14429905047) (lf 14429905047)) (node (lf 16711622839) (lf 14966620196) (lf 16711622839) (lf 16711622839)) (node (lf 1876131) (lf 6789203536828359393292) (lf 1876131) (lf 1876131)) (lf 3522847))) (node (node (node (lf 7158066364012550996100) (lf 3285391) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4362346525) (lf 14630469676) (lf 4362346525) (lf 4362346525)) (node (lf 15570878660) (lf 882803389875388466) (lf 15570878660) (lf 15570878660)) (node (lf 8389533805) (lf 127554355527716) (lf 8389533805) (lf 8389533805))) (node (node (lf 2885787659) (lf 13087506460) (lf 2885787659) (lf 2885787659)) (node (lf 101716168335497) (lf 136353669906516) (lf 101716168335497) (lf 101716168335497)) (node (lf 133605092925651) (lf 1062960575552520266) (lf 133605092925651) (lf 133605092925651)) (node (lf 8121147447) (lf 8117477213021594533930) (lf 8121147447) (lf 8121147447))) (node (node (lf 5570207763) (lf 16644333688) (lf 5570207763) (lf 5570207763)) (node (lf 12416606357) (lf 882782499154460684) (lf 12416606357) (lf 12416606357)) (node (lf 104576584825608357357961242) (lf 828737103596027912) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2023615) (lf 7748515317645549535288) (lf 2023615) (lf 2023615))) (node (node (lf 828750302635278484) (lf 10469343260) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 67623924949035) (lf 1004418176631062564) (lf 67623924949035) (lf 67623924949035)) (node (lf 7852630117) (lf 8707745985290935238668) (lf 7852630117) (lf 7852630117)) (lf 3522863))) (node (node (node (lf 10000375941) (lf 3391869) (lf 10000375941) (lf 10000375941)) (node (lf 1351843) (lf 138550143057966) (lf 1351843) (lf 1351843)) (node (lf 1053962173196812426) (lf 891817741928415288) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7449731119) (lf 891802891542118436) (lf 7449731119) (lf 7449731119))) (node (node (lf 1946296333) (lf 1116999921246863400) (lf 1946296333) (lf 1946296333)) (node (lf 32438613270539) (lf 129755190755423) (lf 32438613270539) (lf 32438613270539)) (node (lf 7852433491) (lf 122609640308818) (lf 7852433491) (lf 7852433491)) (node (lf 8121131065) (lf 12348686392) (lf 8121131065) (lf 8121131065))) (node (node (lf 10182981044251920580612) (lf 9150539902853831098384) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 93696104730989123407855638) (lf 122604942688268) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6241869853) (lf 8559955859918876213260) (lf 6241869853) (lf 6241869853)) (node (lf 1157563659344281792) (lf 7453376426261984362564) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 12550627467) (lf 837761893560320040) (lf 12550627467) (lf 12550627467)) (node (lf 16980123805) (lf 1004411579695415334) (lf 16980123805) (lf 16980123805)) (node (lf 6912794663) (lf 8707908114877520871436) (lf 6912794663) (lf 6912794663)) (lf 3408193))) (node (node (node (lf 11208351879) (lf 734172510832263184) (lf 11208351879) (lf 11208351879)) (node (lf 30239724216359) (lf 136351656640566) (lf 30239724216359) (lf 30239724216359)) (node (lf 6241787917) (lf 1004418178778546244) (lf 6241787917) (lf 6241787917)) (node (lf 111225898279995991999184976) (lf 97867675353126) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 5301723147) (lf 864791194952532022) (lf 5301723147) (lf 5301723147)) (node (lf 1351104630041640972) (lf 882780300131205128) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 121510330785941) (lf 6051198663690790535176) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980599003) (lf 129755660517446) (lf 16980599003) (lf 16980599003))) (node (node (lf 117108525670533) (lf 819738698689380376) (lf 117108525670533) (lf 117108525670533)) (node (lf 1515577) (lf 909832138022010900) (lf 1515577) (lf 1515577)) (node (lf 778331) (lf 93467883945996) (lf 778331) (lf 778331)) (node (lf 3408145) (lf 8117513257211776352326) (lf 3408145) (lf 3408145))) (node (node (lf 10805813389) (lf 102265856147496) (lf 10805813389) (lf 10805813389)) (node (lf 1153027620231119008) (lf 14966734898) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 13282196226605860044840) (lf 9932767252) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3408207)))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 1204357) (lf 1204357)) (node (lf 1269911) (lf 864791188308672556) (lf 1269911) (lf 1269911)) (node (lf 12027736550504384708614) (lf 14764728412) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906726059) (lf 8707610890496253411364) (lf 15906726059) (lf 15906726059))) (node (node (lf 10268778631) (lf 878307490654584856) (lf 10268778631) (lf 10268778631)) (node (lf 31338833174537) (lf 9150666030031676768320) (lf 31338833174537) (lf 31338833174537)) (node (lf 62127843434513) (lf 1062958370959122502) (lf 62127843434513) (lf 62127843434513)) (node (lf 16846315731) (lf 97867943788586) (lf 16846315731) (lf 16846315731))) (node (node (lf 79724190736521) (lf 13826023502) (lf 79724190736521) (lf 79724190736521)) (node (lf 63225878470707) (lf 1004384090159480844) (lf 63225878470707) (lf 63225878470707)) (node (lf 5839167513) (lf 108860778528776) (lf 5839167513) (lf 5839167513)) (node (lf 909407) (lf 7231952437086679138354) (lf 909407) (lf 909407))) (node (node (lf 1677893641) (lf 7896134288639582126104) (lf 1677893641) (lf 1677893641)) (node (lf 136901614297241) (lf 1004403882979688484) (lf 136901614297241) (lf 136901614297241)) (node (lf 1892515) (lf 7231952416195958210572) (lf 1892515) (lf 1892515)) (lf 3309861))) (node (node (node (lf 2483101701) (lf 3482023) (lf 2483101701) (lf 2483101701)) (node (lf 10805813401) (lf 7822239238048180518958) (lf 10805813401) (lf 10805813401)) (node (lf 15570878600) (lf 1004411580500721714) (lf 15570878600) (lf 15570878600)) (node (lf 8389500973) (lf 7748434241857140441124) (lf 8389500973) (lf 8389500973))) (node (node (lf 9597722763) (lf 92369915838504) (lf 9597722763) (lf 9597722763)) (node (lf 128105521160357) (lf 9150566962934502342742) (lf 128105521160357) (lf 128105521160357)) (node (lf 133604958691475) (lf 122609640030288) (lf 133604958691475) (lf 133604958691475)) (node (lf 16712130775) (lf 107764085456946) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013707411) (lf 1135043458626453624) (lf 12013707411) (lf 12013707411)) (node (lf 1515685) (lf 909832137485139980) (lf 1515685) (lf 1515685)) (node (lf 121510733439131) (lf 828737106011947016) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105473) (lf 8707755016679445807160) (lf 2105473) (lf 2105473))) (node (node (lf 1269787) (lf 102265050841116) (lf 1269787) (lf 1269787)) (node (lf 16845856947) (lf 1062954526426628132) (lf 16845856947) (lf 16845856947)) (node (lf 7852564517) (lf 8707754992490189996044) (lf 7852564517) (lf 7852564517)) (lf 3359031))) (node (node (node (lf 13221666949) (lf 3383707) (lf 13221666949) (lf 13221666949)) (node (lf 1351717) (lf 7822284278442500816950) (lf 1351717) (lf 1351717)) (node (lf 7315529803) (lf 122607895183416) (lf 7315529803) (lf 7315529803)) (node (lf 16175194287) (lf 909817292467552292) (lf 16175194287) (lf 16175194287))) (node (node (lf 86321394720907) (lf 105564055535660) (lf 86321394720907) (lf 86321394720907)) (node (lf 102816082649227) (lf 1004384089891045384) (lf 102816082649227) (lf 102816082649227)) (node (lf 64327135158293) (lf 1062972122370768988) (lf 64327135158293) (lf 64327135158293)) (node (lf 140754200477928) (lf 129754720993336) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 10268876947) (lf 136349106503696) (lf 10268876947) (lf 10268876947)) (node (lf 101717107957911) (lf 1004393986301149204) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725718556701) (lf 6789140486433576091660) (lf 68725718556701) (lf 68725718556701)) (node (lf 3219847) (lf 7748542345840383574084) (lf 3219847) (lf 3219847))) (node (node (lf 1286173) (lf 11274649640) (lf 1286173) (lf 1286173)) (node (lf 516155) (lf 1044926379995160614) (lf 516155) (lf 516155)) (node (lf 15638257831) (lf 6789140490831622602772) (lf 15638257831) (lf 15638257831)) (lf 3522881))) (node (node (node (lf 13356032135) (lf 837759150552727568) (lf 13356032135) (lf 13356032135)) (node (lf 88859811120682653817520134) (lf 9150449853951027707962) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7315431437) (lf 1044942872669577284) (lf 7315431437) (lf 7315431437)) (node (lf 132507192107241) (lf 111061815083046) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9731956875) (lf 13087719478) (lf 9731956875) (lf 9731956875)) (node (lf 1433647) (lf 909832137216704520) (lf 1433647) (lf 1433647)) (node (lf 120960574963860) (lf 6272631650169745866760) (lf 120960574963860) (lf 120960574963860)) (node (lf 16846250203) (lf 127556905664586) (lf 16846250203) (lf 16846250203))) (node (node (lf 1237015) (lf 7084333434206809341976) (lf 1237015) (lf 1237015)) (node (lf 31339772715033) (lf 945837291984273428) (lf 31339772715033) (lf 31339772715033)) (node (lf 1827031) (lf 8707628891700623392780) (lf 1827031) (lf 1827031)) (node (lf 3178773) (lf 8707854105766852788298) (lf 3178773) (lf 3178773))) (node (node (lf 121506572181645) (lf 9150449844055423057960) (lf 121506572181645) (lf 121506572181645)) (node (lf 614467) (lf 13154115652) (lf 614467) (lf 614467)) (node (lf 15638257833) (lf 9933062164) (lf 15638257833) (lf 15638257833)) (lf 3211601)))) (node (node (node (node (lf 1204359) (lf 3260771) (lf 1204359) (lf 1204359)) (node (lf 1564823) (lf 12482723884) (lf 1564823) (lf 1564823)) (node (lf 15503909063) (lf 15571083368) (lf 15503909063) (lf 15503909063)) (node (lf 16846250155) (lf 97867541135396) (lf 16846250155) (lf 16846250155))) (node (node (lf 10268778629) (lf 756694358065217564) (lf 10268778629) (lf 10268778629)) (node (lf 57728185999397) (lf 9150548944137946316878) (lf 57728185999397) (lf 57728185999397)) (node (lf 50033618231379) (lf 122609103142986) (lf 50033618231379) (lf 50033618231379)) (node (lf 66528306159701) (lf 111062083518506) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 79724123619464) (lf 14228676692) (lf 79724123619464) (lf 79724123619464)) (node (lf 12282388627) (lf 860280996711710732) (lf 12282388627) (lf 12282388627)) (node (lf 189121772027928) (lf 127552476479496) (lf 189121772027928) (lf 189121772027928)) (node (lf 2105583) (lf 8707691962986127622194) (lf 2105583) (lf 2105583))) (node (node (lf 3825410057) (lf 117657945423896) (lf 3825410057) (lf 3825410057)) (node (lf 12416524441) (lf 891817740586237988) (lf 12416524441) (lf 12416524441)) (node (lf 1990851) (lf 8560117989505461846028) (lf 1990851) (lf 1990851)) (lf 3424553))) (node (node (node (lf 4630618117) (lf 3195253) (lf 4630618117) (lf 4630618117)) (node (lf 12953329817) (lf 113261375242286) (lf 12953329817) (lf 12953329817)) (node (lf 7181295691) (lf 945860937054306354) (lf 7181295691) (lf 7181295691)) (node (lf 1135039063399416036) (lf 8560118002699601379364) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 11476787339) (lf 878307491728326696) (lf 11476787339) (lf 11476787339)) (node (lf 1044936279962468516) (lf 131956025983066) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 8929206034056162730178) (lf 990907373118521426) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577781975) (lf 115460666966066) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013756563) (lf 9150269686876188377104) (lf 12013756563) (lf 12013756563)) (node (lf 101167016476820) (lf 945832893937762316) (lf 101167016476820) (lf 101167016476820)) (node (lf 8191345281055680184474) (lf 1062924286098538504) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8658034801) (lf 990893079265935416) (lf 8658034801) (lf 8658034801))) (node (node (lf 3959644171) (lf 116558702215196) (lf 3959644171) (lf 3959644171)) (node (lf 1581243) (lf 122606553301028) (lf 1581243) (lf 1581243)) (node (lf 15638241445) (lf 8707773006888699510796) (lf 15638241445) (lf 15638241445)) (lf 3277113))) (node (node (node (lf 2617319431) (lf 89619861889040) (lf 2617319431) (lf 2617319431)) (node (lf 10773348923201055662114) (lf 9298023804341949300790) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 5033730061) (lf 1044936275599810616) (lf 5033730061) (lf 5033730061)) (node (lf 16040911023) (lf 90167738761252) (lf 16040911023) (lf 16040911023))) (node (node (lf 79174300680324) (lf 1335340) (lf 79174300680324) (lf 79174300680324)) (node (lf 1053944579064422562) (lf 1004393985495842824) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 7852433477) (lf 129755190820972) (lf 7852433477) (lf 7852433477)) (node (lf 1153058410315186360) (lf 13153992772) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14295408787) (lf 9150287705672744402968) (lf 14295408787) (lf 14295408787)) (node (lf 100617327796375) (lf 1004400583371014164) (lf 100617327796375) (lf 100617327796375)) (node (lf 139103053766813) (lf 8560027917512914272268) (lf 139103053766813) (lf 139103053766813)) (node (lf 3318163) (lf 1062957271447371844) (lf 3318163) (lf 3318163))) (node (node (lf 10478164982626875818004) (lf 95668786282536) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1564859) (lf 12819185706) (lf 1564859) (lf 1564859)) (node (lf 16577781927) (lf 91269397528596) (lf 16577781927) (lf 16577781927)) (lf 3260741))) (node (node (node (lf 13745036271621) (lf 981874338628845584) (lf 13745036271621) (lf 13745036271621)) (node (lf 127005875314855) (lf 119859250413626) (lf 127005875314855) (lf 127005875314855)) (node (lf 44535523106831) (lf 909835982755938374) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507124990184) (lf 127554489745446) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 11745222795) (lf 12483584058) (lf 11745222795) (lf 11745222795)) (node (lf 11142328850567594852366) (lf 1004418174752014344) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 5839151175) (lf 8560027915313891016712) (lf 5839151175) (lf 5839151175)) (node (lf 68727329366109) (lf 14764703824) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10268893331) (lf 7084369463003828371480) (lf 10268893331) (lf 10268893331)) (node (lf 66524816023593) (lf 1044916484390510612) (lf 66524816023593) (lf 66524816023593)) (node (lf 827427) (lf 108861046964236) (lf 827427) (lf 827427)) (node (lf 3326229) (lf 120954064437328) (lf 3326229) (lf 3326229))) (node (node (lf 270363) (lf 116559507521576) (lf 270363) (lf 270363)) (node (lf 1663171) (lf 14966898758) (lf 1663171) (lf 1663171)) (node (lf 16712081641) (lf 8707691946493453205524) (lf 16712081641) (lf 16712081641)) (lf 3293523))))) (node (node (node (node (node (lf 286725) (lf 3277145) (lf 286725) (lf 286725)) (node (lf 188431) (lf 131952670539816) (lf 188431) (lf 188431)) (node (lf 14295801989) (lf 1564752) (lf 14295801989) (lf 14295801989)) (node (lf 1925227) (lf 8707773011286746021908) (lf 1925227) (lf 1925227))) (node (node (lf 9740061023700435124228) (lf 878287699444989976) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8486285992611741450374) (lf 116561118134336) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1071978770998051014) (lf 1004418178912763974) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7986913395) (lf 8707691956389057855526) (lf 7986913395) (lf 7986913395))) (node (node (lf 7600842263877932630150) (lf 981890282822516800) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 855780147877691534) (lf 1044909887320743944) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 135804116164759) (lf 8707610875103090622472) (lf 135804116164759) (lf 135804116164759)) (node (lf 17249050845) (lf 14093811794) (lf 17249050845) (lf 17249050845))) (node (node (lf 14429642899) (lf 7084387477402337886232) (lf 14429642899) (lf 14429642899)) (node (lf 12953526455) (lf 1004393987374891044) (lf 12953526455) (lf 12953526455)) (node (lf 1925349) (lf 127552744914956) (lf 1925349) (lf 1925349)) (lf 3359007))) (node (node (node (lf 1597579) (lf 3260777) (lf 1597579) (lf 1597579)) (node (lf 1318945) (lf 14227767340) (lf 1318945) (lf 1318945)) (node (lf 13356277897) (lf 950367) (lf 13356277897) (lf 13356277897)) (node (lf 7584194667) (lf 11006509092) (lf 7584194667) (lf 7584194667))) (node (node (lf 11342651529) (lf 864780749122306076) (lf 11342651529) (lf 11342651529)) (node (lf 101716168335525) (lf 117661971955796) (lf 101716168335525) (lf 101716168335525)) (node (lf 102158438002440724053245970) (lf 990902975072010314) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13724936101522781798484) (lf 11409457194) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1543675923) (lf 1135026963804553306) (lf 1543675923) (lf 1543675923)) (node (lf 8929061901273685835922) (lf 860285394758287372) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51133398278219) (lf 8707664918298619166728) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056383) (lf 945853786067976242) (lf 2056383) (lf 2056383))) (node (node (lf 101715631349897) (lf 9150666008041444212760) (lf 101715631349897) (lf 101715631349897)) (node (lf 9150449853405433495704) (lf 122606553006116) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 7852597349) (lf 7748515293456293724172) (lf 7852597349) (lf 7852597349)) (lf 3359023))) (node (node (node (lf 10000343173) (lf 3187075) (lf 10000343173) (lf 10000343173)) (node (lf 319523) (lf 119858445107246) (lf 319523) (lf 319523)) (node (lf 1053962173398212802) (lf 105015306780722) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1957999) (lf 8707745998485074772004) (lf 1957999) (lf 1957999))) (node (node (lf 7453250302387237781643) (lf 1080956280485314600) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1400875) (lf 138555109113976) (lf 1400875) (lf 1400875)) (node (lf 1744981) (lf 1062964968028889170) (lf 1744981) (lf 1744981)) (node (lf 8121147497) (lf 107764488110136) (lf 8121147497) (lf 8121147497))) (node (node (lf 46731190542357) (lf 105562780467216) (lf 46731190542357) (lf 46731190542357)) (node (lf 30239992635415) (lf 1062926485121916940) (lf 30239992635415) (lf 30239992635415)) (node (lf 6241869909) (lf 81373255860236) (lf 6241869909) (lf 6241869909)) (node (lf 17249018097) (lf 8707854095871248138296) (lf 17249018097) (lf 17249018097))) (node (node (lf 14698127515) (lf 138548935098396) (lf 14698127515) (lf 14698127515)) (node (lf 16980074653) (lf 1004403883113906214) (lf 16980074653) (lf 16980074653)) (node (lf 1892455) (lf 8707809035685718540300) (lf 1892455) (lf 1892455)) (lf 3522875))) (node (node (node (lf 10134560903) (lf 119857706909763) (lf 10134560903) (lf 10134560903)) (node (lf 15369314469) (lf 8855401025763917086774) (lf 15369314469) (lf 15369314469)) (node (lf 7315529797) (lf 1004411581708681284) (lf 7315529797) (lf 7315529797)) (node (lf 62129856913489) (lf 93469628776486) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3154255887) (lf 11678277678) (lf 3154255887) (lf 3154255887)) (node (lf 59926403964965) (lf 1004400582565707784) (lf 59926403964965) (lf 59926403964965)) (node (lf 64327672045589) (lf 6789032397843495747592) (lf 64327672045589) (lf 64327672045589)) (node (lf 8255135803) (lf 13154287684) (lf 8255135803) (lf 8255135803))) (node (node (lf 117108257235077) (lf 8855193843688383250456) (lf 117108257235077) (lf 117108257235077)) (node (lf 9076653869361651925142) (lf 891817739512496148) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138553297944732) (lf 747674509326467084) (lf 138553297944732) (lf 138553297944732)) (node (lf 3293449) (lf 1044942873474957380) (lf 3293449) (lf 3293449))) (node (node (lf 10537361549) (lf 8855256902879259574312) (lf 10537361549) (lf 10537361549)) (node (lf 1441222253865320504) (lf 1062972119015325738) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 13282196226605860044900) (lf 107762072190996) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3260743)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473755) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1319055) (lf 9298239969427482083368) (lf 1319055) (lf 1319055)) (node (lf 12027736550504854511682) (lf 14093639762) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040960235) (lf 7453232293481722200100) (lf 16040960235) (lf 16040960235))) (node (node (lf 84122371432583) (lf 107212584615960) (lf 84122371432583) (lf 84122371432583)) (node (lf 31338833174565) (lf 131954281152576) (lf 31338833174565) (lf 31338833174565)) (node (lf 8781650092016033906830) (lf 1044943978019749958) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7718199347) (lf 891803991053746214) (lf 7718199347) (lf 7718199347))) (node (node (lf 10035172900632860393480) (lf 1135012670153392192) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 8781505959233624260750) (lf 122604674252808) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1108007568553853078) (lf 97865662087176) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1056879) (lf 129757942218856) (lf 1056879) (lf 1056879))) (node (node (lf 7896026202252887867526) (lf 8855301930079440338968) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 106115288719529) (lf 860285396368900132) (lf 106115288719529) (lf 106115288719529)) (node (lf 1925351) (lf 7305712370893166362636) (lf 1925351) (lf 1925351)) (lf 3178789))) (node (node (node (lf 1089541) (lf 3375473) (lf 1089541) (lf 1089541)) (node (lf 2214797329) (lf 16107044908) (lf 2214797329) (lf 2214797329)) (node (lf 13289160840) (lf 1004410480989077554) (lf 13289160840) (lf 13289160840)) (node (lf 68727060930605) (lf 129753378816036) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5033271307) (lf 1080953531236483100) (lf 5033271307) (lf 5033271307)) (node (lf 128105521160359) (lf 138552693194836) (lf 128105521160359) (lf 128105521160359)) (node (lf 118211795902611) (lf 1062960569982378058) (lf 118211795902611) (lf 118211795902611)) (node (lf 7986667575) (lf 8707908131370195288106) (lf 7986667575) (lf 7986667575))) (node (node (lf 5570453523) (lf 16644595832) (lf 5570453523) (lf 5570453523)) (node (lf 1466533) (lf 891817738975625228) (lf 1466533) (lf 1466533)) (node (lf 104576584825608357357895706) (lf 7748461248061741924360) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1958111) (lf 8117450199120411656248) (lf 1958111) (lf 1958111))) (node (node (lf 828746454143238280) (lf 95667980976156) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 11585104751532957909018) (lf 990882084351082532) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7315693637) (lf 882782500563746828) (lf 7315693637) (lf 7315693637)) (lf 3162419))) (node (node (node (lf 11074117765) (lf 3416479) (lf 11074117765) (lf 11074117765)) (node (lf 1368227) (lf 7084387493895012302902) (lf 1368227) (lf 1368227)) (node (lf 8634058124478159274122) (lf 1004411580903374904) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194347) (lf 909817290051633188) (lf 16175194347) (lf 16175194347))) (node (node (lf 3020038157) (lf 1134999476013858856) (lf 3020038157) (lf 3020038157)) (node (lf 58827831877675) (lf 860264503768612872) (lf 58827831877675) (lf 58827831877675)) (node (lf 5704933397) (lf 1044956066809110620) (lf 5704933397) (lf 5704933397)) (node (lf 8121032761) (lf 115461069619256) (lf 8121032761) (lf 8121032761))) (node (node (lf 10182981046450943836164) (lf 117657408552976) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 93696104730989123407757334) (lf 860277698713649172) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725718605853) (lf 8707529812508821061644) (lf 68725718605853) (lf 68725718605853)) (node (lf 3162371) (lf 8707755023276515573828) (lf 3162371) (lf 3162371))) (node (node (lf 14698111115) (lf 864783491727196200) (lf 14698111115) (lf 14698111115)) (node (lf 2072733) (lf 1004413778718703654) (lf 2072733) (lf 2072733)) (node (lf 16040927463) (lf 1044912087149379596) (lf 16040927463) (lf 16040927463)) (lf 3440961))) (node (node (node (lf 13355835527) (lf 756694357259911184) (lf 13355835527) (lf 13355835527)) (node (lf 56628003282983) (lf 138550679928886) (lf 56628003282983) (lf 56628003282983)) (node (lf 7315529741) (lf 990899676537126980) (lf 7315529741) (lf 7315529741)) (node (lf 13577380161132323242088) (lf 101166210285606) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 3154239495) (lf 878307492667850806) (lf 3154239495) (lf 3154239495)) (node (lf 1351139264859291684) (lf 1004410478170505224) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 117112149942421) (lf 81372987424776) (lf 117112149942421) (lf 117112149942421)) (node (lf 16980598971) (lf 13288505414) (lf 16980598971) (lf 16980598971))) (node (node (lf 14295474325) (lf 864774695634173976) (lf 14295474325) (lf 14295474325)) (node (lf 35737953558569) (lf 909808494965243924) (lf 35737953558569) (lf 35737953558569)) (node (lf 778327) (lf 6567806579146423091212) (lf 778327) (lf 778327)) (node (lf 3457297) (lf 1044946171204337738) (lf 3457297) (lf 3457297))) (node (node (lf 121506840682637) (lf 7822284270745919422504) (lf 121506840682637) (lf 121506840682637)) (node (lf 1597507) (lf 12819300408) (lf 1597507) (lf 1597507)) (node (lf 13282196226605860028456) (lf 120956211920916) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3457359)))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 1335429) (lf 1335429)) (node (lf 1269903) (lf 954863182198259756) (lf 1269903) (lf 1269903)) (node (lf 14430101703) (lf 14967079004) (lf 14430101703) (lf 14430101703)) (node (lf 16040943819) (lf 93469494558756) (lf 16040943819) (lf 16040943819))) (node (node (lf 11342520455) (lf 10939990040) (lf 11342520455) (lf 11342520455)) (node (lf 57728185999399) (lf 116562057658446) (lf 57728185999399) (lf 57728185999399)) (node (lf 7583965201) (lf 1062972120894373958) (lf 7583965201) (lf 7583965201)) (node (lf 16846315699) (lf 101166478721066) (lf 16846315699) (lf 16846315699))) (node (node (lf 88520417976457) (lf 1135020366734786638) (lf 88520417976457) (lf 88520417976457)) (node (lf 11289920813158002606098) (lf 860277698176778252) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 8120885273) (lf 111059801817096) (lf 8120885273) (lf 8120885273)) (node (lf 115457138689183988937637950) (lf 7305739413381651562546) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 3825410069) (lf 113259898847256) (lf 3825410069) (lf 3825410069)) (node (lf 12953526441) (lf 882810541331480612) (lf 12953526441) (lf 12953526441)) (node (lf 1990891) (lf 7453313345080875483148) (lf 1990891) (lf 1990891)) (lf 3326245))) (node (node (node (lf 4630585349) (lf 3506545) (lf 4630585349) (lf 4630585349)) (node (lf 10805813393) (lf 7822257252446690033710) (lf 10805813393) (lf 10805813393)) (node (lf 15570862216) (lf 909832140035276850) (lf 15570862216) (lf 15570862216)) (node (lf 139104396091627) (lf 801730901410463780) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10403029131) (lf 819747502097350696) (lf 10403029131) (lf 10403029131)) (node (lf 128104447385737) (lf 131955757547606) (lf 128104447385737) (lf 128104447385737)) (node (lf 133605361377491) (lf 129757338239056) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130743) (lf 108863597101106) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161191059) (lf 5756068777307456864272) (lf 14161191059) (lf 14161191059)) (node (lf 1515669) (lf 909804096918732812) (lf 1515669) (lf 1515669)) (node (lf 121510733373595) (lf 7453367386077380771848) (lf 121510733373595) (lf 121510733373595)) (node (lf 8658067577) (lf 909828285167910968) (lf 8658067577) (lf 8658067577))) (node (node (lf 3959660571) (lf 105563585773596) (lf 3959660571) (lf 3959660571)) (node (lf 12550758555) (lf 1062939679261450276) (lf 12550758555) (lf 12550758555)) (node (lf 6778560549) (lf 909804095912099852) (lf 6778560549) (lf 6778560549)) (lf 3424567))) (node (node (node (lf 13221798021) (lf 3408255) (lf 13221798021) (lf 13221798021)) (node (lf 24741763391493) (lf 105565330604086) (lf 24741763391493) (lf 24741763391493)) (node (lf 5436432397) (lf 945860937456959544) (lf 5436432397) (lf 5436432397)) (node (lf 16040943823) (lf 945846087204864036) (lf 16040943823) (lf 16040943823))) (node (node (lf 86321394720901) (lf 113260637044780) (lf 86321394720901) (lf 86321394720901)) (node (lf 129205167055019) (lf 860277697908342792) (lf 129205167055019) (lf 129205167055019)) (node (lf 6241820741) (lf 122610311397468) (lf 6241820741) (lf 6241820741)) (node (lf 1153058410315186360) (lf 12348981304) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 117108257235091) (lf 6715317487938654404632) (lf 117108257235091) (lf 117108257235091)) (node (lf 101717107859607) (lf 1004396185324437524) (lf 101717107859607) (lf 101717107859607)) (node (lf 8389369885) (lf 7231862344203410636812) (lf 8389369885) (lf 8389369885)) (node (lf 3260675) (lf 8117477227315245695044) (lf 3260675) (lf 3260675))) (node (node (lf 51129237020685) (lf 1080956277062205480) (lf 51129237020685) (lf 51129237020685)) (node (lf 516151) (lf 1062940778773078054) (lf 516151) (lf 516151)) (node (lf 16040911047) (lf 7453223277486374420500) (lf 16040911047) (lf 16040911047)) (lf 3547567))) (node (node (node (lf 7305658333200028598407) (lf 864780748316999696) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 100617059377319) (lf 113262180548666) (lf 100617059377319) (lf 100617059377319)) (node (lf 7315628045) (lf 107764958265412) (lf 7315628045) (lf 7315628045)) (node (lf 141303419347177) (lf 11140726822) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 9731956871) (lf 1116999922186387510) (lf 9731956871) (lf 9731956871)) (node (lf 25841409253391) (lf 909801897895477256) (lf 25841409253391) (lf 25841409253391)) (node (lf 117112082825364) (lf 90169080578056) (lf 117112082825364) (lf 117112082825364)) (node (lf 16846250171) (lf 129755928952906) (lf 16846250171) (lf 16846250171))) (node (node (lf 3691192343) (lf 7600842268271616311320) (lf 3691192343) (lf 3691192343)) (node (lf 66524279136297) (lf 1004418175557320724) (lf 66524279136297) (lf 66524279136297)) (node (lf 1827023) (lf 765688910251900940) (lf 1827023) (lf 1827023)) (node (lf 3195157) (lf 1062960570519355466) (lf 3195157) (lf 3195157))) (node (node (lf 14832345237) (lf 9298023796645367906344) (lf 14832345237) (lf 14832345237)) (node (lf 680003) (lf 14966882372) (lf 680003) (lf 680003)) (node (lf 16175145189) (lf 7231952420594004721684) (lf 16175145189) (lf 16175145189)) (lf 3162451)))) (node (node (node (node (lf 1335431) (lf 3309923) (lf 1335431) (lf 1335431)) (node (lf 1826967) (lf 954868679756480556) (lf 1826967) (lf 1826967)) (node (lf 14430036103) (lf 15839256684) (lf 14430036103) (lf 14430036103)) (node (lf 15772246187) (lf 101166076067876) (lf 15772246187) (lf 15772246187))) (node (node (lf 11342520453) (lf 89620667007004) (lf 11342520453) (lf 11342520453)) (node (lf 57727112224777) (lf 119860592590926) (lf 57727112224777) (lf 57727112224777)) (node (lf 63227757764691) (lf 945866985240674378) (lf 63227757764691) (lf 63227757764691)) (node (lf 68727597867093) (lf 11409162282) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 87970662170764) (lf 14362632278) (lf 87970662170764) (lf 87970662170764)) (node (lf 16308953267) (lf 765688908842614796) (lf 16308953267) (lf 16308953267)) (node (lf 1549304248285167640) (lf 129751499767816) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 2105567) (lf 7305793456577180106802) (lf 2105567) (lf 2105567))) (node (node (lf 84122774184073) (lf 119856968712216) (lf 84122774184073) (lf 84122774184073)) (node (lf 16711622825) (lf 891802892548751396) (lf 16711622825) (lf 16711622825)) (node (lf 1990819) (lf 8707691942095406694412) (lf 1990819) (lf 1990819)) (lf 3162411))) (node (node (node (lf 2483200005) (lf 3277173) (lf 2483200005) (lf 2483200005)) (node (lf 12953329809) (lf 9150512897748741242926) (lf 12953329809) (lf 12953329809)) (node (lf 129207314800843) (lf 1004418177570586674) (lf 129207314800843) (lf 129207314800843)) (node (lf 131957302051044) (lf 8707691955289546227748) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 13624270987) (lf 954855490918711336) (lf 13624270987) (lf 13624270987)) (node (lf 1044928033423917192) (lf 136354072559706) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8043744303020015894674) (lf 1004423677276291154) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577781943) (lf 120958225186866) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161240211) (lf 756683905188560912) (lf 14161240211) (lf 14161240211)) (node (lf 1499191) (lf 1004418175020449804) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675162) (lf 8707809033486695284744) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8658034753) (lf 1062950674377605176) (lf 8658034753) (lf 8658034753))) (node (node (lf 6107389979) (lf 117658213859356) (lf 6107389979) (lf 6107389979)) (node (lf 12953542813) (lf 765703202493775910) (lf 12953542813) (lf 12953542813)) (node (lf 15906676933) (lf 909804098328018956) (lf 15906676933) (lf 15906676933)) (lf 3309881))) (node (node (node (lf 4764803079) (lf 89620667195420) (lf 4764803079) (lf 4764803079)) (node (lf 88255274378863047984037892) (lf 113261912113206) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7315628107) (lf 1062954527768805432) (lf 7315628107) (lf 7315628107)) (node (lf 16040714415) (lf 990882085760368676) (lf 16040714415) (lf 16040714415))) (node (node (lf 85771571798154) (lf 1597484) (lf 85771571798154) (lf 85771571798154)) (node (lf 1053937981793255562) (lf 860280996443275272) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 5704818709) (lf 129757338304620) (lf 5704818709) (lf 5704818709)) (node (lf 140754200363192) (lf 115461874925636) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 86321931657349) (lf 756688303235072024) (lf 86321931657349) (lf 86321931657349)) (node (lf 135801968418983) (lf 860288693830090772) (lf 135801968418983) (lf 135801968418983)) (node (lf 139103053717661) (lf 8707601870102859120652) (lf 139103053717661) (lf 139103053717661)) (node (lf 3326211) (lf 8117513256112264724548) (lf 3326211) (lf 3326211))) (node (node (lf 10478164982626875817996) (lf 8855220874082240544808) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1564855) (lf 860285396771553322) (lf 1564855) (lf 1564855)) (node (lf 15503777959) (lf 7231871355800711905300) (lf 15503777959) (lf 15503777959)) (lf 3293509))) (node (node (node (lf 22541666164741) (lf 10939924496) (lf 22541666164741) (lf 22541666164741)) (node (lf 100617059360903) (lf 9150566947541339553850) (lf 100617059360903) (lf 100617059360903)) (node (lf 100949364644900102929465358) (lf 1004413780866187334) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140753663541484) (lf 129753513033766) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 13892706443) (lf 13087752250) (lf 13892706443) (lf 13892706443)) (node (lf 11142328850567594819598) (lf 990896930509520904) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7986667591) (lf 8707601867903835865096) (lf 7986667591) (lf 7986667591)) (node (lf 14020102025499227553884) (lf 15570108496) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 10268893319) (lf 100065759117336) (lf 10268893319) (lf 10268893319)) (node (lf 66524816023577) (lf 1062954525352886292) (lf 66524816023577) (lf 66524816023577)) (node (lf 942183) (lf 111060070252556) (lf 942183) (lf 942183)) (node (lf 3391773) (lf 990907374527807570) (lf 3391773) (lf 3391773))) (node (node (lf 270351) (lf 9150539916047970631720) (lf 270351) (lf 270351)) (node (lf 1728707) (lf 13557555274) (lf 1728707) (lf 1728707)) (node (lf 136905372803241) (lf 828743703081713684) (lf 136905372803241) (lf 136905372803241)) (lf 3342675))))) (node (node (node (node (node (lf 155655) (lf 3342681) (lf 155655) (lf 155655)) (node (lf 86441664369572614215221262) (lf 136350717116456) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15369543813) (lf 778320) (lf 15369543813) (lf 15369543813)) (node (lf 7315742795) (lf 8117513229723985657876) (lf 7315742795) (lf 7315742795))) (node (node (lf 9740061028098481635332) (lf 756694357796782104) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 8486322021408760414342) (lf 9150539929242110165056) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 999912930287337614) (lf 990900782491205702) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7852679251) (lf 7453367402570055188518) (lf 7852679251) (lf 7852679251))) (node (node (lf 1187857) (lf 12886237248) (lf 1187857) (lf 1187857)) (node (lf 1071961176664260774) (lf 1062954524547579912) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1108007568553951430) (lf 93467615510536) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980484317) (lf 127558113624156) (lf 16980484317) (lf 16980484317))) (node (node (lf 12282159239) (lf 102264782405656) (lf 12282159239) (lf 12282159239)) (node (lf 12416639145) (lf 860280998322323492) (lf 12416639145) (lf 12416639145)) (node (lf 1990885) (lf 129751768203276) (lf 1990885) (lf 1990885)) (lf 3408159))) (node (node (node (lf 1335443) (lf 3309929) (lf 1335443) (lf 1335443)) (node (lf 2214830105) (lf 1117009263874179116) (lf 2214830105) (lf 2214830105)) (node (lf 15637995657) (lf 1826932) (lf 15637995657) (lf 15637995657)) (node (lf 8389501035) (lf 115459727441956) (lf 8389501035) (lf 8389501035))) (node (node (lf 6198790635083801870468) (lf 954870333855924252) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 92919941079177) (lf 119860995244116) (lf 92919941079177) (lf 92919941079177)) (node (lf 102158438020455122562727954) (lf 1004423676739420234) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13724936103172250566740) (lf 6789203553321033809962) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1812111379) (lf 16107462768) (lf 1812111379) (lf 1812111379)) (node (lf 1515699) (lf 801717705861644300) (lf 1515699) (lf 1515699)) (node (lf 51133398212635) (lf 7231952413996934955016) (lf 51133398212635) (lf 51133398212635)) (node (lf 2023663) (lf 7453367412465659838520) (lf 2023663) (lf 2023663))) (node (node (lf 6789122479188201341064) (lf 756690502258327580) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1531963) (lf 945860936114782244) (lf 1531963) (lf 1531963)) (node (lf 7047258181) (lf 8117450174931155845132) (lf 7047258181) (lf 7047258181)) (lf 3408175))) (node (node (node (lf 11074084997) (lf 3219847) (lf 11074084997) (lf 11074084997)) (node (lf 352291) (lf 131953073193006) (lf 352291) (lf 352291)) (node (lf 981897982089117834) (lf 882806688410271800) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7584211023) (lf 882795694703280164) (lf 7584211023) (lf 7584211023))) (node (node (lf 1155085) (lf 1080956277062393896) (lf 1155085) (lf 1155085)) (node (lf 32438747504683) (lf 122604673818632) (lf 32438747504683) (lf 32438747504683)) (node (lf 6241820755) (lf 1062972121699680338) (lf 6241820755) (lf 6241820755)) (node (lf 8121131113) (lf 108863999754296) (lf 8121131113) (lf 8121131113))) (node (node (lf 10182728842672787832836) (lf 113259361976336) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 65424633258023) (lf 1062972117002059788) (lf 65424633258023) (lf 65424633258023)) (node (lf 51133398294557) (lf 7231790286609372577804) (lf 51133398294557) (lf 51133398294557)) (node (lf 17249018049) (lf 8707908139066776682552) (lf 17249018049) (lf 17249018049))) (node (node (lf 12550627475) (lf 783718697226567720) (lf 12550627475) (lf 12550627475)) (node (lf 1581213) (lf 882796792805621798) (lf 1581213) (lf 1581213)) (node (lf 7047274567) (lf 8560280119092047478796) (lf 7047274567) (lf 7047274567)) (lf 3350935))) (node (node (node (lf 11208302727) (lf 138549404860483) (lf 11208302727) (lf 11208302727)) (node (lf 1026913085091496068) (lf 119858981978166) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5436383245) (lf 909834883244310596) (lf 5436383245) (lf 5436383245)) (node (lf 62129722695761) (lf 6567806593440074252326) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5301739535) (lf 13087653934) (lf 5301739535) (lf 5301739535)) (node (lf 59926403964941) (lf 860288693024784392) (lf 59926403964941) (lf 59926403964941)) (node (lf 64327135043605) (lf 8559919828922833928200) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980599027) (lf 13288210502) (lf 16980599027) (lf 16980599027))) (node (node (lf 14295441557) (lf 9150341748868272947224) (lf 14295441557) (lf 14295441557)) (node (lf 9076653869361651826838) (lf 891794096455729172) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138553297895580) (lf 8560036924712169029644) (lf 138553297895580) (lf 138553297895580)) (node (lf 3326217) (lf 1062957271984472132) (lf 3326217) (lf 3326217))) (node (node (lf 14832345243) (lf 9150404808059149271080) (lf 14832345243) (lf 14832345243)) (node (lf 11806492703664705568800) (lf 105014769909802) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 13282160193960349040680) (lf 108861583835156) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3293511)))) (node (node (node (node (lf 1106053) (lf 3490139) (lf 1106053) (lf 1106053)) (node (lf 1564833) (lf 954858784151683116) (lf 1564833) (lf 1564833)) (node (lf 12027664488512300269574) (lf 14966997074) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16846266603) (lf 747687703466000420) (lf 16846266603) (lf 16846266603))) (node (node (lf 92918464454791) (lf 878301993096364056) (lf 92918464454791) (lf 92918464454791)) (node (lf 22542605918217) (lf 136352327729216) (lf 22542605918217) (lf 22542605918217)) (node (lf 7583965263) (lf 1044943972181205062) (lf 7583965263) (lf 7583965263)) (node (lf 16577880275) (lf 1062940778772955174) (lf 16577880275) (lf 16577880275))) (node (node (lf 10035389081661512728588) (lf 981897979403911246) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 1466419) (lf 860268902083624972) (lf 1466419) (lf 1466419)) (node (lf 9076798001593970114710) (lf 101164197019656) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1007735) (lf 15570206824) (lf 1007735) (lf 1007735))) (node (node (lf 1253401) (lf 9150449835259330035736) (lf 1253401) (lf 1253401)) (node (lf 106115288719513) (lf 1004400584444756004) (lf 106115288719513) (lf 106115288719513)) (node (lf 1990887) (lf 7748434228663000907788) (lf 1990887) (lf 1990887)) (lf 3195173))) (node (node (node (lf 872488965) (lf 3408241) (lf 872488965) (lf 872488965)) (node (lf 4362346521) (lf 16643981356) (lf 4362346521) (lf 4362346521)) (node (lf 127556637982856) (lf 891817741525762098) (lf 127556637982856) (lf 127556637982856)) (node (lf 7584194605) (lf 11006804004) (lf 7584194605) (lf 7584194605))) (node (node (lf 2885804043) (lf 1116982328255512604) (lf 2885804043) (lf 2885804043)) (node (lf 128104447402121) (lf 9150666041026793046100) (lf 128104447402121) (lf 128104447402121)) (node (lf 133605361361107) (lf 111063493148746) (lf 133605361361107) (lf 133605361361107)) (node (lf 16712130803) (lf 1062942978333311018) (lf 16712130803) (lf 16712130803))) (node (node (lf 10134659219) (lf 16912769148) (lf 10134659219) (lf 10134659219)) (node (lf 1466517) (lf 891789698409218060) (lf 1466517) (lf 1466517)) (node (lf 121510733439179) (lf 8560117987306438590472) (lf 121510733439179) (lf 121510733439179)) (node (lf 1958079) (lf 8707746009480191049784) (lf 1958079) (lf 1958079))) (node (node (lf 828750302635278472) (lf 7084369465202851627036) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 11585104751532957843482) (lf 1004423674189283364) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7315693605) (lf 7453376395475658784780) (lf 7315693605) (lf 7315693605)) (lf 3309875))) (node (node (node (lf 13221601413) (lf 3506557) (lf 13221601413) (lf 13221601413)) (node (lf 1400995) (lf 7822257256844736544822) (lf 1400995) (lf 1400995)) (node (lf 5436432453) (lf 909832140437930040) (lf 5436432453) (lf 5436432453)) (node (lf 16175194343) (lf 7748542328248197529636) (lf 16175194343) (lf 16175194343))) (node (node (lf 24740957888517) (lf 100066497314860) (lf 24740957888517) (lf 24740957888517)) (node (lf 90068884478223274941366282) (lf 630578720997998600) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 64327135158341) (lf 1062970471157170268) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905775456441) (lf 120958627840056) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10182981046451145187332) (lf 119856431841296) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 93696104730988573316399126) (lf 738671709124853780) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8389369941) (lf 6272631652368769122316) (lf 8389369941) (lf 8389369941)) (node (lf 3187075) (lf 891820486144081988) (lf 3187075) (lf 3187075))) (node (node (lf 14698373275) (lf 927833887449907240) (lf 14698373275) (lf 14698373275)) (node (lf 138551351525532) (lf 1004418176765280294) (lf 138551351525532) (lf 138551351525532)) (node (lf 16577798375) (lf 1062926485658894348) (lf 16577798375) (lf 16577798375)) (lf 3473729))) (node (node (node (lf 11208417415) (lf 89619861700624) (lf 11208417415) (lf 11208417415)) (node (lf 30239321546759) (lf 9150666024534118629430) (lf 30239321546759) (lf 30239321546759)) (node (lf 7315628101) (lf 1004423676336767044) (lf 7315628101) (lf 7315628101)) (node (lf 13577380161132323242064) (lf 107763280150566) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 5301723143) (lf 981884785264377910) (lf 5301723143) (lf 5301723143)) (node (lf 1351139264859291660) (lf 891817738707189768) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 121510330671253) (lf 8707529810309797806088) (lf 121510330671253) (lf 121510330671253)) (node (lf 16846315739) (lf 13556645962) (lf 16846315739) (lf 16846315739))) (node (node (lf 14295408773) (lf 10200907800) (lf 14295408773) (lf 14295408773)) (node (lf 35737953558553) (lf 1004413777510744084) (lf 35737953558553) (lf 35737953558553)) (node (lf 778319) (lf 6789167508031340363788) (lf 778319) (lf 778319)) (node (lf 3490065) (lf 1062960569982255178) (lf 3490065) (lf 3490065))) (node (node (lf 14832378013) (lf 105564391079976) (lf 14832378013) (lf 14832378013)) (node (lf 565315) (lf 14966784056) (lf 565315) (lf 565315)) (node (lf 16175145191) (lf 127553281785876) (lf 16175145191) (lf 16175145191)) (lf 3490127)))) (node (node (node (node (lf 1597573) (lf 3162467) (lf 1597573) (lf 1597573)) (node (lf 1564827) (lf 12214255660) (lf 1564827) (lf 1564827)) (node (lf 15503843527) (lf 15570821224) (lf 15503843527) (lf 15503843527)) (node (lf 16040943787) (lf 765702101975515172) (lf 16040943787) (lf 16040943787))) (node (node (lf 84122371432581) (lf 13087473688) (lf 84122371432581) (lf 84122371432581)) (node (lf 57727112241161) (lf 9150539936938691559502) (lf 57727112241161) (lf 57727112241161)) (node (lf 1513271052884099088) (lf 108864469893190) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16309182643) (lf 107763548586026) (lf 16309182643) (lf 16309182643))) (node (node (lf 720655664502898824) (lf 963886881576763476) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 11289920815357025861650) (lf 738667311078342668) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8120868889) (lf 9127460872) (lf 8120868889) (lf 8120868889)) (node (lf 2105595) (lf 7453313365971596410930) (lf 2105595) (lf 2105595))) (node (node (lf 31338296188937) (lf 116558433779736) (lf 31338296188937) (lf 31338296188937)) (node (lf 12953526425) (lf 882795693293994020) (lf 12953526425) (lf 12953526425)) (node (lf 1925315) (lf 828739302619283468) (lf 1925315) (lf 1925315)) (lf 3162407))) (node (node (node (lf 1409392645) (lf 3539313) (lf 1409392645) (lf 1409392645)) (node (lf 12953329821) (lf 7600923345159537033262) (lf 12953329821) (lf 12953329821)) (node (lf 1663051) (lf 909824987639660594) (lf 1663051) (lf 1663051)) (node (lf 139104396091621) (lf 7231952429390097743908) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11476770955) (lf 837761900606865448) (lf 11476770955) (lf 11476770955)) (node (lf 128105521160329) (lf 136353804124246) (lf 128105521160329) (lf 128105521160329)) (node (lf 120410953375891) (lf 14966227024) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577880279) (lf 111062620389426) (lf 16577880279) (lf 16577880279))) (node (node (lf 12013723795) (lf 7600743184681767469072) (lf 12013723795) (lf 12013723795)) (node (lf 12416491669) (lf 76972189941772) (lf 12416491669) (lf 12416491669)) (node (lf 120410684874907) (lf 8707745983091911983112) (lf 120410684874907) (lf 120410684874907)) (node (lf 8658067569) (lf 8117477220718175928376) (lf 8658067569) (lf 8658067569))) (node (node (lf 6107144219) (lf 9150449837458353291292) (lf 6107144219) (lf 6107144219)) (node (lf 16845856939) (lf 1062972118612672548) (lf 16845856939) (lf 16845856939)) (node (lf 15906709733) (lf 7748542315054057996300) (lf 15906709733) (lf 15906709733)) (lf 3178809))) (node (node (node (lf 7231862348606289805445) (lf 3506559) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 55528357437477) (lf 8855301946572114755638) (lf 55528357437477) (lf 55528357437477)) (node (lf 6241738821) (lf 1004418177973239864) (lf 6241738821) (lf 6241738821)) (node (lf 16040943791) (lf 990882084149657636) (lf 16040943791) (lf 16040943791))) (node (node (lf 702640716170477700) (lf 117658683621420) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 129204361715851) (lf 738665112055087112) (lf 129204361715851) (lf 129204361715851)) (node (lf 7852499029) (lf 1062977062656868447) (lf 7852499029) (lf 7852499029)) (node (lf 140754200477880) (lf 108864805060676) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 10537312403) (lf 7084252369413516525592) (lf 10537312403) (lf 10537312403)) (node (lf 135802102669479) (lf 12819005460) (lf 135802102669479) (lf 135802102669479)) (node (lf 139103053766869) (lf 7453223273088327909388) (lf 139103053766869) (lf 139103053766869)) (node (lf 3285391) (lf 8707773037675025088580) (lf 3285391) (lf 3285391))) (node (node (lf 10477894764999764770828) (lf 1116985074618040360) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 516143) (lf 1062972118746890278) (lf 516143) (lf 516143)) (node (lf 16040911015) (lf 738671708118220820) (lf 16040911015) (lf 16040911015)) (lf 3178821))) (node (node (node (lf 1122313) (lf 954870333050617872) (lf 1122313) (lf 1122313)) (node (lf 96218610196615) (lf 116560715481146) (lf 96218610196615) (lf 96218610196615)) (node (lf 1695823) (lf 122608700784708) (lf 1695823) (lf 1695823)) (node (lf 1153054011731837160) (lf 115459861659686) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 11745239183) (lf 1135007172595253302) (lf 11745239183) (lf 11745239183)) (node (lf 11142112669538808283150) (lf 945860934235734024) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 120960574849172) (lf 6789140484234552836104) (lf 120960574849172) (lf 120960574849172)) (node (lf 16846119099) (lf 13556940874) (lf 16846119099) (lf 16846119099))) (node (node (lf 5838675991) (lf 95667712540696) (lf 5838675991) (lf 5838675991)) (node (lf 66524279136281) (lf 990873288258060308) (lf 66524279136281) (lf 66524279136281)) (node (lf 843877) (lf 101164465455116) (lf 843877) (lf 843877)) (node (lf 3277077) (lf 1044956066809086032) (lf 3277077) (lf 3277077))) (node (node (lf 14832345229) (lf 113260972589096) (lf 14832345229) (lf 14832345229)) (node (lf 1614019) (lf 13289119814) (lf 1614019) (lf 1614019)) (node (lf 16712016101) (lf 828743700665794580) (lf 16712016101) (lf 16712016101)) (lf 3195219)))) (node (node (node (node (lf 1597575) (lf 3342691) (lf 1597575) (lf 1597575)) (node (lf 1564815) (lf 12885426220) (lf 1564815) (lf 1564815)) (node (lf 118211393151111) (lf 15838576735) (lf 118211393151111) (lf 118211393151111)) (node (lf 9224444023324234301610) (lf 107763145932836) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 92919001391241) (lf 819744752848519196) (lf 92919001391241) (lf 92919001391241)) (node (lf 57728185999369) (lf 131955220676686) (lf 57728185999369) (lf 57728185999369)) (node (lf 50033618214931) (lf 945866978798223434) (lf 50033618214931) (lf 50033618214931)) (node (lf 112434676557187077582389332) (lf 120957688315946) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 87970662170760) (lf 14362894422) (lf 87970662170760) (lf 87970662170760)) (node (lf 16308986035) (lf 12818939916) (lf 16308986035) (lf 16308986035)) (node (lf 189124053745688) (lf 9127755784) (lf 189124053745688) (lf 189124053745688)) (node (lf 2105535) (lf 7748515314347014651954) (lf 2105535) (lf 2105535))) (node (node (lf 101715094462601) (lf 131951596797976) (lf 101715094462601) (lf 101715094462601)) (node (lf 16711622809) (lf 1004411579561197604) (lf 16711622809) (lf 16711622809)) (node (lf 8929278100447367282850) (lf 7305793435686459179020) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3375405))) (node (node (node (lf 4630683653) (lf 3309941) (lf 4630683653) (lf 4630683653)) (node (lf 864779649611399312) (lf 116559910174766) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 120410416439435) (lf 1004423675128807474) (lf 120410416439435) (lf 120410416439435)) (node (lf 138554573168874) (lf 7453367401470543560740) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 11476885643) (lf 963862690173468712) (lf 11476885643) (lf 11476885643)) (node (lf 8560118005452542083208) (lf 138553095848026) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8929188018558074372242) (lf 1044950575089516626) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577650871) (lf 127555295051826) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161436819) (lf 92368640737296) (lf 14161436819) (lf 14161436819)) (node (lf 31339772796967) (lf 990868890211549196) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956933029609626) (lf 8707908112678497615880) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8657969217) (lf 101162855039032) (lf 8657969217) (lf 8657969217))) (node (node (lf 10537361555) (lf 119857237147676) (lf 10537361555) (lf 10537361555)) (node (lf 16980123835) (lf 12819152934) (lf 16980123835) (lf 16980123835)) (node (lf 15906676901) (lf 1044912086343876620) (lf 15906676901) (lf 15906676901)) (lf 3359035))) (node (node (node (lf 2617368583) (lf 92369916026920) (lf 2617368583) (lf 2617368583)) (node (lf 10773348921001831055364) (lf 116560447045686) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 6241738765) (lf 105015709433912) (lf 6241738765) (lf 6241738765)) (node (lf 8855513644349823500462) (lf 8707908128071660404772) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 85771370446980) (lf 131952334995500) (lf 85771370446980) (lf 85771370446980)) (node (lf 1053944578863022218) (lf 12818907144) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 7852433429) (lf 6051162634893771505672) (lf 7852433429) (lf 7852433429)) (node (lf 2056315) (lf 120959433146436) (lf 2056315) (lf 2056315))) (node (node (lf 10537345173) (lf 6715371531134182948888) (lf 10537345173) (lf 10537345173)) (node (lf 135801968418967) (lf 1004403881905946644) (lf 135801968418967) (lf 135801968418967)) (node (lf 138553297944788) (lf 6272640659568023879692) (lf 138553297944788) (lf 138553297944788)) (node (lf 3178761) (lf 8707809066472044118084) (lf 3178761) (lf 3178761))) (node (node (lf 10478164980977407000588) (lf 7084369471799921393704) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1564847) (lf 801734198536060970) (lf 1564847) (lf 1564847)) (node (lf 9076870068535266164902) (lf 93468420816916) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3342661))) (node (node (node (lf 22541666230281) (lf 13087408144) (lf 22541666230281) (lf 22541666230281)) (node (lf 127005875364007) (lf 131953878499386) (lf 127005875364007) (lf 127005875364007)) (node (lf 131405532717255) (lf 122608834707526) (lf 131405532717255) (lf 131405532717255)) (node (lf 140753663541480) (lf 11141021734) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 11745222791) (lf 1116999922454822970) (lf 11745222791) (lf 11745222791)) (node (lf 96218744414351) (lf 990866691188293640) (lf 96218744414351) (lf 96218744414351)) (node (lf 103367511432038389123694614) (lf 91268592222216) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16980599021) (lf 15838576720) (lf 16980599021) (lf 16980599021))) (node (node (lf 12282175639) (lf 8855256894083166552088) (lf 12282175639) (lf 12282175639)) (node (lf 66524279021593) (lf 1062930883168428052) (lf 66524279021593) (lf 66524279021593)) (node (lf 942187) (lf 9395896332) (lf 942187) (lf 942187)) (node (lf 3473693) (lf 1044956067614490716) (lf 3473693) (lf 3473693))) (node (node (lf 778273) (lf 117659019165736) (lf 778273) (lf 778273)) (node (lf 1613893) (lf 13556768842) (lf 1613893) (lf 1613893)) (node (lf 16175145129) (lf 7748515297854340235284) (lf 16175145129) (lf 16175145129)) (lf 3424599))))))
set_option maxRecDepth 524288 in
private def p32224 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x141a284c5730a1115062b885408a7b15c429e453b8ae214ea29fc5710a7d425e1fc9096a1270e4c84950bf8b7e404a25dc3fd09754176127905c9f8715cc7e14fcb87ba3f2a340c24d0d0142f6329867ea177047c85cc06b050942de41c86a2a16b0b1c70a430985020a1c2eb8308a1673d4414385d3086142c618280ff01ee029a3c3c787040d42be82284008f37210c3cd47b590861ed2856cfb5062942ae11c811ea1531a8c853c4010fba20fa852c12913cd428e3bc883ea14301ac84a8284a13f16f4204509d8c6a18dc2cf509b839a3ee284cc06700e610c2181c7310606088a84bc0730bba108284ac0ff01f600aa200c3ef0801424e1ee86b502fe0d92848c4cb09be136c6ff4ddd89be136c6ee508f87be03dc7dd508d830241da845c24b008e41b4844c58301c1421e12585d32036003c1435085845606d40ed478383b61f543c150838472069a4efc51113fd25ee28b851113352586327864d0b3d257e1ee817f06c122ee45d897b12c20dc44af497b86fa0ddc4ef48bb86fe0dd41bd897a9113420c444837d1175420e1bf837b112542062e98602a0ff019c02280a6a0fb167c30190031fdd36f622c84731b79410e2e09042a0f71c64390870893cf0fbc01f814b208a10024c7c9e7131d41e61fe83f709e941de2b986bb0836143252ccee51be6134478248cb9196242c1bc889893e70fec30e859e93cf27cc1bc836f13cd27ce4f9837314b141d602a8408931f26044b3836d131d41ce09a84c0a0e341ac836506f8036029a836c067050d12ee2b88573097541ae2ed85d70e610c561248314897f0ff409a84be9fdf1d0c7f7506987fa12fa833c5bf01c141962e3805d0bd2021c413c8270ecb204c3b250639dda3bdc23c8f00a0c309342e98282a0bf039417e505d8c3a030c16f430b87be0c2a82cc5a70bd137261838db98cb6195c2cf4da79b7241646d384591b9141666dc905908ae36aa82dc5a708010a9612582a506ca0a2282cc45d1b7336ec6dc846f1b41415e687810b1aed41566f181931a1d414e39087170db541460c0850a9ec3117c22d8f60a09f082410981a88fbb204c3ee504d8412084c0d7504b825600f42698fc520933efc0a5477990261de2823c37f0d4541163ef877b8f8e1dea821c05501c13d462ee8f50a08316dc2e99002a07f19241eb80e505f520be425884d105d40f607b811ca0771924316866ea0731ce41f342cf8b5e182412380ab1f9a0b3c81bc79d0f1940d634484df0252052c18a90338f5a1dca818d0030e821cc2817c3f90aea15cc210502d8d9e1b44398502b8326137c0a5502981620b3a813c68909be04a43528fb5062d1eb642287ac824318bc3158a3082370484106811aa04b064c6f2502381f20462810d0210b6616bc7b350219c8a16ac72341b19c3e0a3c73741ad835a082c0d8501f827e130a1a5c3d5069540763b087d8a03716ec070501987f201b408184209d53091c1248ea8a02f0d447a850158b76404e02680e0a02302e4223500f8ae6190c01581bf044540363e487a590a61e92805c193201337441478dda8efb21343be5007847640160c081aea0071ba4373859e9f2f08f407b811e9edf389473a828f1a2d099e30a865e81c3092c13340dd81ba00440704285849a0a127adc0b908913d461268f969b833bfc22c8eee9b4737047ad8da31ea137067b7845b08b237027b7cf6f08e636d2800c6190892111401186ef0b3d0fae1ec83ea9fff06dc2964da388c211646d144898aea040c2444ffd8172112a7fdc6ef095e14f27fcc5b70c2218f27fbc23d023d3fd60258fb700553fce0bf823b071e06ba7f8c3db0dea3fbe32687309fdb03dc11e8116829b139c094814c84bf16a412f4feb8b9601842094fe9847206ba7f3c25d1fcb02147f1c78f0ec3211c3b04fe18ca619f27efc2430f1a097a36ec49909e11b6636e87190db13f763a187089fb7090c12f4fd98e0e18fa7ebc6fb09ca1a927e6c24300723f327eac23303553f4e06b81e303d2088a7e8c1eb1f9f045406b47578eae20f43524fcd85d209827e5c6bf03160d920cec1a1033a088a7e4c6750ce61cc27e3c4d3025605327e2c5b304c13f0e35f818b0a153f060a68fbf8f221dde41587769f7b194433e4fbb8ca60c2a7dcc6eb0a793ec605b80d68eb70fec3ad46818ba60ab41aa806f050d19ee33d871b0d011d6e30e80c308911d4e2d287610eca1d4c3ad883b104e1a8c2be85e8800b00140018fb09f6f04c409782229f6b1eb44228838891319742444fb387be0c227d8c68906291f9e2ba84888f331e643f0c8130fcd1d3e3a787e09f5f1f8442288208f3b21143ce4fad88ba3b7a7d5c18104451fe63ab87f89f53171c2084fa78bd2208e3a988228fc71d4c3f14fa58d8e3622182c3df06093e8e3d188330efd36a66d48d550b72356a3cbc8450f2d36a62dd85c11b511db6419876c8c8706140c4802a8c7f190c2c2863e9f43061c0c1802a9f3f15c407c80f5005612c429e853b0c3211227cec17d02f600aa7cdc0e502213e6633e85b70cfd3e5e039828690931efc429884887d30f441f44f95819204327c9cd6b05d23a8a7c8cd511c5a0b9c70a4f8f85d236227c6cf8d1e5a116c79b4f8d88be11c47934f8b846605fc0d7425d848609727c4cec10cce3afa7c3c06b00de088a7c2c04f08113e0e26484d51c0d) (ReplayFast.packedGroup 6 0x1fc28c8c53f231f08543f3518d8f021f0a8c5c04b1f61462610a853ea30f208c40c518589523f0a848c1032121460e38886fca303208c3ec517f812200aa8bec04f213d45ee02290cd005545e686680a6a2ef085408f51758832121a6e0cdc11db5437686e847ca2e7106424541d9828a07628b8c3e903ba45be3c087d0a27f44fc20050718c5641c2807c0d5201d06fe0df81c100551fae40487eaa2db1ce48a4516b9b0635e422b8d7ca2d31fa423e51678d6e1cc28b2c43922c7192c23e46918d221cc28b0c64b05f5457e2f4915d90461e3a8add15b08e2117c76c515b9dbe116c7785159846606ba838c0e50c9241c28abc73907d1437686e810ea2ab03940875153836a1b8c1d751518c260b6a7d5c5731f55453e39c914aa29b1d2433f514b87d21bf441e87caa29308c40669128a28f05740a8802aa28b0b1c1d7510781c6080488351438bfe40e28a0c3050616195c16f513f8f2a1f7a89ec0e5058e043c81f913b8f4a1da289cc6e5087214b289bc0a3023544d637b8540a267150429f84a90acd44c611c8116a25f05fc1b250f38c8e43ca896c0e5225144ae02580d8a2530fa487f810ea24f03d408f51258c924414891c8370cdd40a62ff9028a24306f437283aea23f0a3c086511d841a08640d4511b82fe0d9a88cc0670509445e1728e64a22b03e4245867f084e047a889c5d3050944460e2853ea21f085408c510d8f8e213a870c6e31ec21924163882d905a1e943df90e105f5442e0e786f70a7d442620a848b0e4e1432883c3af058a3eca882c22b22071cfc1f45101858e0bea87fc76f0fa143f607b8fb2a1f70fa417890f98f461f3a87bc0f721b543d60bf81aaa1e7039c23e50f1836a0772877cedf08ce360a876c04321d702e406f50e988ca35e2873c6eb0a7d1c2e38583e8906f1f4c41b50e589b63b12871c37907c5438610083aea1bf06dc370849b0a5543763f48768a1b7194c7d950918cba3eca52cd09114b11dc668884db1a3d19c608887710ce143663fc87da8eab20ac3aa50d78dc214aa417c82f0df9435610c81aea1a70a5c71550d18fba1e22867c23707d5433603180650445432e3ac8788a1931744863c5b70c0542ce11d83eaa143081c40e5071821e19bc3b8c771106d417e328848aa0b70064053504b8b6242a2820c82b0b0140ee2db9080a073194433b5035882a1432815c481084140a6328867ea04f387c2d88e2ea003338c68e82e71a0d3ffe01f90a89fdf194c1834fdf8b623f7a7cfc0f31f3d0c0e1ef83029fa7012c7e942a5854a0a12184c24d06113f5e12690b29b930f7c6e44fd1849a41c27e2c249204d3ea612490349f3709348504f95806240aa7b0c7372075263e2d58fd6919708a47ca488988c23d8242cc03520b51ba63748fee90af2224465485587ae417a429c8bb131d21461269040909b0f4481c484b8486412a167c2e9059d211e3059028908b1d2433e48438ad63ffa419c3f11f51205601e8fc484bf090c12f481380863f42407c3fb2001053601f814c84b3090c12c42fb87ae0bea168c24705a11f561188f9a881b0fc4206441387e2104a1a6c3d5069909ce122827285fb0f5c17e42f787ae0bda1a7c3d5069d0be61eb82f884b7090c12d42618486098218bc249062d0f9e1e883e687cb0f441f243e387a20f8a252c3f50949103e1f8840e88230fc420844a187ea1282251c3f5094514a62b585288a5b15ac296447d8ade11f23c2c7d50f091f4e3ea87d28f8b1f543e247ab8faa1eaa3b8c7d50ee1081e40a82068f0320543c047ef902a1fba3e3c815101d1dbe40a876e801b1f1c00647958f8e1e523b3c7c70ecd1ec63e387b08eb3204c3ac47fb90261fea418c83310611fb641987ec8f4720cc3d147ff90861ffa41ec84d1095202642688088f8321343e047a1909a1e8240dc85310351d76429875c8fd3214c3f447bf90a61efa3d9c8530f6520ae415883c900b20ac40247bb90561eea401c84710051fce42387f28f73211c3dc4817908a205a3a6c8450e991fd642287f48e2b216438a481f90aa1c5240ec8570e29206e42887148b03206c2c048199032160240bc8170b011e2e40f85808f1320742c042078f12081a3c2c78b040d1d763c28206801b1d7400647598eb200323aac75500191d463a8800c8e9b1d3400650c580a613bc20443ad87a60eb21d7c3d3075d14ae2b5852a89ff15b427f44a787ea129a7c1c4dd1f05427e1fb909ea13715c484d508b854e422a843c2a9210d3ee62b88fb8a0db09348364f8587ee3e1283ac3f720e941462b9905093e7093c4f9507387fa41ca80bc5dd202d430e11e903ca0230fec808501f8d2e407a7fec3fb1ff93f362d78fcc9eb70fec7ad4feb87e23faa7fdc5711ff53eee1ef8fba860f0f7c183430d87be0c32246c57509190b6612782d885bb093c16e42db849e0b6a860c3fb1f0914e62b8853888130fdc204444d87f61132223c3fb088d11161fd8444890f15d424344858aea1212245c57509150d8e1ee836286cf0f741b3436987ba0da21dcc3db07710a1e1268286850709341414289849a0a2216fc24f05bd130e1fe84c2897b0ff425e4281849a0a02287c5730a1d14362b9850c8a1715cc285436187ba0d821b2c3dd06c90c96128832485c3093c170442187f21082224c3fb0891112e1fd844a89830ff426045078ae6)) (q (ReplayFast.packedGroup 6 0x104c04385150bd102ae5df8c4f07b60f741ef80ab0b0616842c285870b8216e42de828305120a2c02c80190036019c17083251606100c3928c9719b231145dc8cdb17ce0fc42e3824900661824172825d0f1a1d3c40b84130d1a13e48348cc88e4b0f6c1ee832507be0b845878c2f171a31045ee8c4307e2171c12180330c120b9412e878d0e9e205c20986870e492c3e1ed83dd064a086c39582490d1214348348b0f191a483c2658c80991b1b1c1ed83df05c2171c92d85e9170e49744104b0f8d1232345d88cbf006613ec265812d1fb62c3c252525d8b8e0fc43a788171066182c3048477089232aa581cb0b160e2bbc5818ad515ba2b8c30483f10b8e1b1c1218689230e17a292dc5c70bd220a43ca8c34a41f32345cd8c2f192e00cc34486c70d46483c12f4c3b8b520a6c61d5253801e10228afc79504bd32e62c78324994704a458a90a31f292c562d28b14993b104c63cc4a518bf1fe43f24c558b5230ee8af825e986b00cc12f4be38b663f6a5d0c01901b52dae28a894c81572efc0558c0496833f8c12e4b338b4a1b1c8324b2d8ade03c41034b25989e2fda58dc193010d2c56344923c961f1fec3c949938ebe021a392c4f920d230ea055cc4f07b61cbc10f83dd07be122c39290750812003c0088013005a014c024804f05020a24145858d0b1e17cc1708449064a2c3c22a8b6b18f22f8c5798ba1186a0fc412382e301560174094899304b12c3e5a08b0f165a2c945998acd162a2c6c1f8824902520174058825f13271d643c94725989e0f6c1ee83df24a61c944c98c5f20c20aa42e982ad0512006400d84490b2a0c9419d4993932630442288bfc989f0f741ef8b5d8bba01cc14449938e4a494c10d821f041e0f7439583df09d2142c84b8c5f20c210a415686010352047c8e68c230d9631545738c4f18962d7427d819308f2264a62fc71f24a61cac3698433240e028c15591cd18b3316436686cb19b1316662c86c718bd1c96929821b0e4a085c39590c509da14f4285909724ae327465c8c87194613ec23c8a98a4b317ec3694c9d88d6114492c8c9d1665496623484511955495e1ee83df088a111c92ac58d00320a22929c72f043e0f741ef848b082e10641444c9d88a2086c395850b042e1c9429e872f043e494464e87e7212e31e427d8ab10a9607c44de52518c223ff2927c01901b149360cd8086a49716e48625249a27e0982923c5c7081949162978ffca4871e4c3bc923ea4831c1c0fb83cea47f06540a5523d8d8e137c351523b89ce10024b9c19112e548e628a84a4a46f0f6c1ee9235827e1a5c19252338c2218e252bc5b91f091eae549837714ad1c563d5871492e70f6c1ef83d9130a25cc163896ca4630f6c1ef921ea45f0644832522d94420dbc50c522b87b60f7c8a852298d1204a491483150f5e1eb43bc883902960df4351522986e20dbc9125227a146052a823c6890252489c18a87af0f5a1de441c90470295489e1b98375244b052c85186a2a44718741705221814a10d290fc0b705b1487601e814b1f7e3f6a90dc71f0e561b6a90cc5c720b1485e346812d0949485638f872b0dad484e13092118d46483e4158790a41b0124204520b8d121a8a904c71f0e561b4a903c3dd07be4816033828087a70f4c371881a8f671ecc3e451298e7e08c489447d38fa61c5234ac24f049a0c1a348c6950d211bf637186fc84b300f412c5203841a1f9a900c6130c71458e0789162a3ff1c643938678a3fb00cc14c85b323f7021c8fccfe31fb547de3a086d6812f03cc07a802a811b025c046802aa1ff232c87f83e6869b06d437183ac82f31ab40bc834ca3a30b1c8a94f97847a0f6407b90c31f2e3ecc182871b07d60f1c1ca91d0a3eb0eec16f51f3853238aa8f8c5b5080147be1cc874707d547ae716829b1e19479e6878ed1053a38727cbc3c7047a03dc86180b723d60c0412791e7070a03fc1f5871907760b7c2cb91ed00863e5a8f6cfa100560c6c1b251eb877645028f4c6430a19479e8f390c3016e03dc1dd914105be1634143800f01bd479e0518f969feb02dc1278ff4a3cb02dc06f51e38a2a2ae2561cd31032637ea090cac3024228b28f0c37702ea1aac1a651df9b0a0ba471551dd9aee0ba470e4ac3824218cc56151dba3b63d1c3658f80a3b71b1c3668f48a3b303446c34f8f8a2a145c552450f8316143a7aace2f1f1e3c4209ecda711123d542398f72827304f409c8222a3af12a428351d582b600aa8e9c32f035547461c28309239f003c00c80dea39b254c2488aa0a3971ce43708549229547261ed81c3044545ce080865122e5471e38b86f10dea3e642cf51c582c206a28e1cac112a6124c55051c18cba040c24551bf85c62e228dec42508460af2890c2c7224146ee2128423058546e63e087caa36f02dc8d951b581f2028c08f51b38c260b720fec649058e0bbc3cf87a30f4a1f3c17d81fd2205403680682faa3630b1c177879f0f461e943e782fb0e1a0fa28d7c5ff0cf546b64a98495158146ae0648d50a31b0ebc8c681dca0e308a439b80cb20e103fe07f827d061505560aa8165005546a6254850aa34f016c13951958cba46528d2c30504320da28d1c61b05bd468637086fca33f46340ed519d82ee081a8cdc18b0a19466684a830aa32f0ff41fd853aa32b040c18551938912417484847f18f0a) (ReplayFast.packedGroup 6 0x10d25cac02101bd293e2979072946b1e4c3ee8a33808247c2166c5b5177109be58f8b8917e209bc16684f707b60f6492042cd898a307491885b5008244fc5ca826084df09bc5f842cb8b661a247ed83150f5a1e32137cb8915de2c7c62e826e84e308ac8b8426f988a2fa45ab8c23025216d402083ef015609141ed83df0d1244fc40a8fdb146609bc138826b146a0b2c16690ca94670f6c1ee83df149e28cc1638a14965b16d40209248903b2cb440e4c5d89ba2d5a625c6110c8131169188bda98870c5c620c7b10f1502be85386a480bf0914057805f001930be2be831495df2bbc1968b8897ef48e40a54aef95de16d42d98c7497cf133491f4bb980822ee47ed4bdd8042004c06d40d98026008406c4bb9977202aa577c32f16ae02ac5ee828d17e201047ed87930fba48ec26e8aef0156010414692431fb52f761938bec977f016c0c8808097730a345f64bb389b613246644bb18d921a8a5d3d13f04bd2d9602e8b649737171c2f3c6670bcd2e561728bda971b02145c3c8270bcd2df636685e896cb11e42084b4d8b8e179a331c12b02950b860cd91fc81572efc1ee83df01560b8483082a9055e198c5f88b4d008200d456a4b4d87ba0f7c83082a9171216d41ee83df0ba60a2402c906105160abc7ed87930eca493456f4b4983e2037a577c12b15dd2c2e0cd862495df48dc6644ae3806a100480e80848e4b0104392466387ba0f7c83082ad17d90b860558bbf0cc60b823c4c7e10f11198e3318c4f08612b763449186959b0ddc1be8a1290b30f741ef8281001e0f741ef9089050520ce2c686409053003c070469b87b60f741ef82db24aa0b62331c2a7240d0b8605582e10cc616a42d38b948cc731c42da8bb085c30b8460b443b8b1a18e2170cbbf01562e2421d882916920fbc02082e11fb61e343c9878f0e9e1d943ee88230cc6216426284e709c21a6c4199059159a01745f34acd977e313c19a8b649067313c2e38bf68d37313c1ee83df0d3617142e3828918962d94643800f00b2006c8fe818f03ea05c234dcc5920b1198e21d8b8900820b847ed878f10460f741ef8c430cc6019c14485830b1a2c2c2f34663989e2bbc363869a85c301041f7824307b60f741ef828b053a0a0414192070cc6310c00780190b06163457182e10d122b74566878d0e9e205c3058832959b0f6c1ef82e115ba09841718641159a0f3406f4b4981562fc2585c6610c792c1e330863e90532efc0558b8916162c1c41487951fb6010463a4b0b85160a749038b0a960f2c1c0558c74960f2efc6278c970b8e179c5df80ab08762e242e380411fb61e4c3ee84010eca1e343a78b070cc20f741ef8b0b00ce0a24592c5830b1a18f2583c05d0c4a144c2094b0386da298257ec6111eb52bce27390a48d3701045798fda8c4b0174043449d807a064414c91fa88772fc424e869b164a305c3128bb3008210ec583920705560a2c62e8fdb0d922bce3c78823243110ee02085c70d1209241f7805d053a2e34581874f102e100420884e1099e11dc21d8ccf198632ac29792568c4b305c5c4868907b60f741ef862505160a741408283240e2bcc00c858d0c120b8456e469b893a1a6c5d88c41008248dc3318cbf05162bf234dc3ef189e1a6c5cd8c2f1922090c02092370cc632041458687099e3f6c3c687930f221f7441588590d4a310c31388168d372fa491b866305161a6c5d98cc300822bf62678725a27e3f6a34dc663051648dc2e383ef07b60f741ef8625174e1a1c267869b051216342c78325004204cc1708b4d170e00fc123860921a2100234dc3ef07b60f741ef80590032006c033832515aa165442c82e10fae2e1c123925c8cc70f6c1ee83df05020a0c00d8cb88c4b010412185c707de3f6c7ef87930f1e1f7441184012432179c34d8625102d127662783db07ba0f7c3928cd917d2127400d8067064a163c1418c75192e2c2c5dc8cdb051600d43318fda893b2fa45f883db07ba0f7c144858f064a04cc140828b246e313c5a4849d1736320457e8b6496932ecc6618b7d15fb010412f84d1227d12761ed83dd07be0a242c78325004217142c6828105162e241f782430082097c3c687930f1e198c3a787dd1046116420085e717fa18942248bdd102e11dc24e840c8e4b1c9460b4af7801e036a392c72517122fc4627804115ee2c1c648920705560a2c62e825f0f1e208c366921895ef11645fe8b4915ee18245ed4af788b22ff457986830d1a0f741ef8bdd05160a0414192070032163457b844b0a5e11bc57e4bdd969201041ee83df188a2b7457b82e504ba1e4c3ee840108de11cc2628afd17ba2b32622c3dd07be019c144858d181611bc2398c11248a2c7a579c45900820fbc621824910321e2c3f1879510660a2c12f4833989e0f741ef82810506481c02c80190b1a2bbc579844908ee20ca621cc4f07ba0f7c2e285c70512019c57747258e4a0a745dc4725989e1c925f3c4130a2a021a5eec52f01721304225801b0b1a0a22331c03508ca11cc22c8662960700cc58146638b8e01743c687930f1e1d3c3b288231066021c04285e7045a039c33190dc971b00cc3c6825e96930f6c1ef8b0f8c3a030c170472587b60f7c63a8c971772336c020872517ce11cc22c8b49195e02e49114b03a2be1f7a392c5c700ba0b9412e878d0f261e3c3a787651046))) (q (q (ReplayFast.packedGroup 6 0x3f0627d921699ab460482c438f871e06aa646c03d1f823f6a642c2e9191931c60948689215a2c52423c243102a40dc4234c65891e27da621c4dd09be31da61fc2a7208512ee2b9857109752f9e2b98575187d2f662d484dd174d2f3e5fd85750ae6425c5e04b5583e244aa598c3cd01b91f160958be68dbb134c35145259f660a22017c5c70b921494056802f0dba2f3c6268b5517b100be3e285c70b9202b436387290bc21c743698525005e2cc45aa8b5917b226841cd8167034627f414e8ada96631f142e385c9015a1b1c39485e10e3a1b4c01785c50286268410e821103520e6c1c4842520da2f2a3e2c7290bc21c743698525005e171c2e485c50f8a310c632814303262cc427a8adb084a2f2c155806718e13196017833516b1313636385770afa3212621c5c70b9202b436385250aee15f42b9857107fa407c5988b5516b22f6491f8c850db92cc62e385c9015a1b1c29285770afa1a8c41c87ad005e17140c98adb179e1b742128bcb1866310c0948b30979f1b1c2bb857d1ffd2c6601e814a960307cc2b045258b8e172405685c70b92132c26b84df179e495c6378b58805f171c2e48cd5179e00bc26580ac805f17242e38cd5179e2f142f08c6516aa2f6414d8b59005e2c642bb857d0ae22e9c36e902f160202b4626883910821fd43ca8fdb0006129c292925703e648e25d3c041174d33566328b5517b22d642e485c7178a1b342bb857d247e452c05686dd098a321602090a898cb087410881430356171c2e48bc5032a1ca42f0871d0db61b344d04bcf8ae615d45e79097190931362bb857d17612b6e2b9857515e2425c56d4bc58ae615d4626909717892c662b985751631310e155906c98430a4414e8ada97cb16542c3864097b315cc2ba8c6497af02dc16e4bc980b647ea5dbcb75227e2d6a5d7c8210bc92de63a78fea96ab0ce45ac456382da037224fc12d0d1a310a017c02f221e158c5db802f1836127c23a8b78893f2e0c363844d16aa18241238bc90b462f5c2628baf09d22dd41fa8687093d2f5e90c8baf88e62d8a33cc4db0801158e5db8563005e19e45eb8475175d2f5e61084731731188e31185e48cf3031c60d8bd70e521c74369872d0cf208841088575023a470c6044bd7866e2f625dbcb810ac60ce45db4563805e306c2b18cd517ae2f9491e8cc697af15cc2ba85c90b8e2f5a5f2cbe50b52090c2b8857520ea18142224be5889a2f943c69222a0eb0fd440b868719b933565ac802f0ae215d4222858508ea11cc60a90c517e93086277921897cb0ba41718be48ac7443c017c02f16b2329c2b18c0108c230822b1ccd50ae2158a66acc1b098a490401c8bf5184e31bc60785a90d8e1a1c8544cd38b8241d265ec4790d15329e5ac8339171532563638c8ba2a61f625ebcc95212e2f5a63ec61305bd31be275914a98cb17242e38c3f970a425c5cf402f805e2de422f8b6e979315cc2ba85c90b8e2d4c84b8b68805f00bc22f8bc897b31b1c3668c6097a31c7439486d2979311ac64d4b018ae615d42e485c7179a425c63e47f18fe211f236ec5730aea17242e38bc9212e319224fc817216d02b62b9857517b2425c64c402f983615cc2b88ca719aa02b42d28cd3098a00bc24f8c6f0dba32f41fe901f187e1a2436390a88dbb329c0568cd31836335401786dd093f306c66a85a50e3a1ca491f8cbd0da61b1c92b83f30ae615c42ba925d09f6322c84b842517a22c04122805b052e17a4410874d093e2af292ec5730ae215d464ecab308722a6a017c4c524ae0004001803b005e31bc580923f084a32f4645868709f63272669cca719a6496c22d8c6ea4b7014c84f4cd388c2334a92bc5730aea17242e38bd1212e322a911c5a9007209828a9c8230bc940be2b8857520211f1655585731f1d1a2e03085cb082112ee25e84bb0036163c817452b83a6488a02fc6890ef616c41f7814d02521a943518227036e1a2c18b83150a9a14ac0ba880b10221ed43e2878523c2017c8a952558ae615c428a8ab0a49315c40fb85608eaf1d5c3ed48338b0620ca921c5b113cd49062de90c4a47f13b48a5523d8ae615c42ba8447088a008491dc595098548e62778560889b15c42ba80c30c3a1132911c6f90ac924de0858479126d48662b88575088e111400885850811483e2b98571227d428e0a590a30d49461e1b28367063a09ec2cf516181e245828b8c8030fb14036078864b201945ae0f980dca2bf15cc4a685730aea124454c515d844215cc108857515322ad4249894d0142046259ec4c50992452c59e515b826a130a8a5c5730ae204d425e513f87fa407a2b1c70703ea158a598c33d06292c6659890971631443e2b8857521bb184422250d18b6220e441f87ad0fba001420050898e721b848a55033a2b645aa345c68b0dc60c5a1d0c23b07420faa80ec7450db53f7e0948689029640cc18b4fcd8d9a0a542f44d0b8412443a5b5cb6b12a52fde2d2923c8ff71de43fd8bf699b70b8c6854cd98ff61eba667c6c70a31332637585389987184c3204cbf8c2618f265cc6bb0b3d32be308844899571a7c31585e4992f0b742c68284992318742254c8d8b462e6c8ae825c990f157c2b38c81838a150261ac29d186931d602e841096cb171c5b24c7186a20a1a62ec5c70bd131168248fcc9097064c425450f8d7e143a5dcc42100d2) (ReplayFast.packedGroup 6 0x5c29cecac1133e145455a539b8baa1082701c45b1c0529be5378540a73303e424353978e7a2a327f3c48f137129be29f84b10acd01d607a8074859700cc165498d80663f9a4bfc97f06e226323d5ca6f0f554e560379378a47f48fc8f641178416045a9c4c58327114e4e1c39378a7230a9416051e9a45a47a29a6c20b26994e3e4c5822713694e360aa81a8a7172a342478a82a713161432f4a7d836e06d453e53878e461c9c259c59b0d3212cc01553798e5e1c8c396871b26f14e1630a8448a7071cbc3969381816a02cc111537f80a613b4204537d8c2e0b729bdc0bf04454de68358288a6af3e749ab802aa6ef058c0af80dea6eb078c06f409f813e0e6c9b9d0ab04323fa29b8cf85023545de1049176a6df0ff41fb84f0a6db4c8427a536b8c9a4da61e182daa6cf012c06f802102e14d2e105934aa6cb1454521536381e6037a9b0c61705b53dce28b8a8494bb29b452e8f7314cd23b6193832d0585224e449837711d94696127824d04a2469232dc6570cb61c9c1fe93211b7209341b4535f977210aa9aec31d269d4d6e38d872724b14d1e052934682cb08e498080a12156086407991c502ca06a29acc16301bd4d5e0a981a6a62f0e2498b5355896a1a62404c58f0b2a197a0dec56f037a1b9440453538aae3fea9a8d01301c2011c08d534f86ca0d8c0c38284a69b086408f534b843204729a4c4ab0a154c2e517930b14494d1e1cd9326a68b084c7dc449f8492127a9a1c08526831d943d7533f8c1a18ea99ec0a305814cee126825106c5437e30b8bd6903f15b486f86e11013202440f53398b9a180a8cfc34d036a467a99bc60d0c790e361c69292a66b0e149495333882a4c22878c65921e14cc630086d2a65f005c01280dea65b1cbc3968fb702e14c961c3827526494cae391872709561a62994c04b02e14c9e0b381ac82cb059406f5325863a0d8a916c3fd07f2141a566cacd24594c8e0c583691f864c8612883fd0d2e167a98fc39507d52236445888d0b3d237646d88dd0b3d4c761c4912ea6370c741b25319873e1b5a98bc31d225d4c4e98484ab084e4c4c285531587161b5a989c20b023d4c46127824d25154c3e25a8560a61b0c3c34c530b8a2e25ba984c4ab0a0d4c1e2cf84ab1f854c160689074a60707140fc4105820a088a980c0a102354bae28692eb0a0d474605d82dc8fd706f43f591388f0f47440da87c10f0d4bfe0078019046a037a97ec0a308694bee2fa867aa177446485d52f98ab6444297bc3b105b54bd60c58368a5b7028496d52f3872e42ca8a0d29922814bc61e4863ea5df01a424352ed935a19744dc4a6f86fa0dbc53752eb830a1302974c275070e0aea3a8c0850ec21d42973c5b725cb16f421a51f9872a4a4a040d1f901014b8e02e929516994b8609b833aa5bf3edc0c652dd8806170a96dc0f921554b6620a865ea5af0e1c14452d58276088a969c6e510354b460c58366a59f01047ed52cd84660372954d2a9145d4b2e115884ca59320243e552c7827213020f0c4391e69077e0ef81fb03c1406684b901906094b161d8833aa5870dfc4c652c180de0a1a4f2c96513e20dbc4f252bfa16e02dc95ec3c101bd4a9605a92a4a57702e406d4a0192ca282c28a8a009abb010c9504d559aaa39142338d5ca5734ac456052b7839e0ee295ac07305094a8e03792a2a567013c06f43038e461cb438d87270d020c0a94cc0fb25311ece39e822f0f6529960bb817514c94ac64cf851715514abe2dd85c108694ab638d87270db54aae0bf8fe8a49f003c92752a98a2a28a2953c1f101b94a960f280d6a5470d5414352a1816a079406f47b3a3c21ecc1f3529f86e225aa94ec74f08254a6e1bb837f13914a6605b8304a52f07dc27b423787d608dc06e41178432045a94ac82701094a4e11e83eaa52307dc06e528f8272130a7b9c54908723dca946c71b0e4e1b4a945c0f706093dd607b8235023d3556232846d1aa93d9e05b80da9b9f3d9c7ba845b1b9d4a2602180da941b27543198a0ca50f1a2482552858f5a0c5a941c65d212d4a06094901ea4ff006c1924f9f842a3e7a24fc3f5093d311601c8c44a1ff08c487f51c78e46471a934c6b724d12ec62d28bb0990b00e46424ba78b4e2e9a5dfc293177d179e2d185e6a4fb477c7865071892a41c2892c73f224944b6118912c9fa3481c7e8527b89b649ba92bc5cd24ad452e4bd914aa2cb00f47ed4b9b8b462e6a89cc0f122c906f60de9138a1bf151c86f50e3845a438a93cc74907d548fe0c3923ea2af08ac8ab481584862052911c047244549de07c905ea4eb082410a811ca4e7171c2e48e8c8387070c1dc5271809e43aa937c5b1080149b6297844aa4d7450416c52698b3a166c321802b083a1432933c0fd090d466e35f919aa4cb17342e78730a4c315649305263816e02cc7d952618952497e0e2853ca38b08cc8e2525d8e4e1c8c34c8960a4af18342db859e80db01b4111523f84f20d9a8f9c29f23e548e611a80f5044548be1c5839d050532360948c8ca4470ad480d51fb81560a3c56f51c38aea03e41114935845608c41178934a2a715b455b514b9342144c55b50f18caa167a85bc0b705bd42b638d87230e1142a63a086d287431d1c1d04b4b9626137c5a55075845643c282cc37106de268281bc5a50d92411c917501f8d120c527ffc7f50949)) (q (ReplayFast.packedGroup 6 0x1b1636285b908664b9c1e686c5172a100c2c38723009e4a84938871b0e1215842a090690e4e16e4854858b0b12025c6698585078642dc2a183c9082a42ac97652d98cce4ae294fce2d204b388c2298e248d8b1b142dd84348d8b1b142164f8f8aae4e9a670cf111d5e3c02362d2e70b8617dc2c283c90b42160c04f81070e4e4d349d482390d8a4e2495a92d908fe452c53e8335278a0d9c4294a7d94fa33d46e88e1f006a4f6a53eca7d1a3a3abc68b4a7da04a00cc0d8828f27b6376a4e1d39d0e46150427a8ce11ee63e3c4e1873f14fa09c2362d2e70b864ea411c934d0bee16141e190b70e361c8c38483cd0b061c9c179865d20323d6c28593cb0d8a347467a8d1f1a2a341c94f8cec8d8b168408386c527b3374470f8e2f0062137c9ed46c58b0a3d6c1e190b70b42041c01986c5098a4f6420087df0f2a09849ed8df105ca377a9edc4010fbe1d9c0c98083000e279a9eccee31db23b9474b929f1bc91b162c283c3216e4ac438d87230e12150c1e183cd07921b129ebcee509be3792812c0331fb61e4c3b2808b032640929e5c04b09d64e7a812cdf11bd6119481250d3a1a6346c9e58cf4a1a74f5c8698e08a7af0a741478e7aa7ab346c14d8cf4972b004c5ca53cb853a0a4467f53c98d0e1a929e3cd1d19ea0b94683535984724d629e2ced31cda343c70e9371851e4dc29e0ccff19ea0a3468753bf9dfe0b9474e53bb853a3f929d4d34d22ee1cbc08f91c301ee4e229d0c3a5064e4bd2756c6551ffa4e62670cf7320b21f243df93c899bf33841728cde99d30b8c7564cdb99d2336c67e536980b63f9230bc61726d14dc602d9370a6fb0c049be538f8e361c9c36b53718b5e3f960198fe51fb547e601f84e7209539c602e805b1ce13a3634b93a8950316bc7ed48478b5a40820ecc05d00b63a3204fc09f150246ba04fc09f03b1182e71282e91afd0766051871b0e4e4cc41e681d92622197432b82f30e3647e454087230c8a1c9c4d8860b0bc217e49b887090786155c222938f07ee13a42778db902364d3428593d3216e0cb49ce88472716123c9e6862f1445211e77f8e9d1e0238947778deb0c5e211a9c7c1d926e2182c2fc80f726221974393811b277e10b48e78db926264e6a9b8c60b0bf24dc438d872315021c242b0860b0bf20764988865d0cae1c8c08d9177277e10b48e78f5b0a8236e425a939a8c1707649888a810e461c9c9e090ad11da4e3c9d082650c154e869e087230e4e4b74305cdb90c161a629c7ca81215a150c38d91f903b2197432b811b086a334c02792bf07864bb695886c58d8a4e2a969cfa326154ac677f8e9d1c4a0b94985529f85ca211a8c6d3a106753e8e7158ea105ca3c32757c45308ca3b6274cce9705ca387a566ce2105ca3a620ecc0a30e361c9c99883cd03b1197e30b865e936326c49c741d995021c8c38d87091502046c38d90df078647e4145854305da155c0ec86c5a0b21f443e7878110621b149854a47959a25b2176c2ed148d29ee3d2916094e3076c8b79102947306d413849b3935a27044d993c5135519be39f862f279619ba4adcacd253e25c24aac95512b507669c78a71136a28e450f898b151a2a140da80d10c5e0b1c0ec8fa305dd291e1e6938f07862a2c53889b51472287c0db86e501a20b1c8c646c58d8a270c06893ba8d8b4ac439e86450c5e1b149e7866d260a123c36392ed058e3aba362ca770a2e261a176d0590f9e20c43e587a10fa21f1c3c087c9136219143df87a507a24f1c5238a7b0e7e4f5406882ed0cda28ac50d86c50ad64b4a53dd07503ba06dc53d53d58c5e28ac50d86e520ea11844214a47957629fc5169121148d3dce5478f7313154f1631781fc92ab0df44aa52c7802a008c06f505993624f1439e83e894a34164528837d12f923d6397872d258d223e44788f4a7a71c8c393869891fb16dc31e41bd91e6244c45588fd12461aac2a581bca5fb1cfc1f34893951214544c5488f911e0df44494a8195021834329863d0b7a16dc97e53d19dde3b6c22b8efaa79f1cfc33752738e0e0cd427b4a81879a4f3c31b86730c1a1c9c0518a81269a046c131932f01be461c00c937920830ccc160460b89d210d21f9cf0107e6135c77d43f39d3a3c0477e8eef048e182c2d286a524e60fcc82053cf879a183431e82650b6e028c540c2bd0586046c1c391cf26f10be639f866c85db29245178ac113862a0439f866d058e07f417c82ed019e172462a53cd8e7e19b49e5c837220525ee7c7897b132d4f264bb896f133a44844c353c7936626fc4d591211359461e1c3933b230d4d660d3938326b14f164d8910315814f0e9c180dea7830fe41fb8430a77f0fe41fb842c936308bc115895892b726c41b7895aa7434e8419253bda3521592528d05914d526264c4836f14a129be0e48a6ea777270c83a8a8091eb23d444c53b9895e159a9dbc45b1e694b662ea92d89b4f029421948898aae1c2209ecda7027a222423a84711ead4ed60308272a767039c0728a3aa7630b0c1aa82bca75f124454f497586fa25d29d6cf9d035d4eae20a919aa75304fc2604b419682021a9d3c4c309e94e9628b8948a6671c9c99990f0a74713dc2548564930b0c7434c497989da1a624aac95706e22552485c98506e225e2447c89306e2223a47ac90b06de23d29d0c72f0e5a04dc96a539f826a) (q (ReplayFast.packedGroup 6 0x432c46e93d30a5e26ac50f8a171452286c5168a2b220a0f44356856d0cd21b943e9447fa7ae136c26e8df28543099c32e89b3013e059481e80a1066a0ccc39383c9064e10ac854841508fe0e9419e82cf1d5e4faca0042678e4e0594133842921520a8405089b3066a027c1e4832727420e9419e82cf273a18bc2ebd2a912dd099e68086c3066a1be49ff8d010d8626cc2eb85cd07860a8419a86f9280a099ca0280f7060a4174757426784ce3aba680c09f0bae0f241e181650542028499c93e52712082c10c91408baf1c9c85482a102ca028404f85d7130b0f241d245d782ca02449f0818b27f10a8638d8165012202844d990ad066a0ccc04f87230e5a3f447098351067a0e2c15084290bae4b4c95892d9059d175e1fb824d25ba2612167cdf11e1a3b046388f1085431be44d9816501421c6c04f87230e5a3f441a8833d071634041999027084e466c72f83cd0bc202449f482f3070a384c134809906d601dc2eb811505423a746bf82cf1c490a869c584e320b20a843cd87cc9cbf3b047718f1122964fb2680c9b30666027c39181650e361cb47e88351215a0f342e1809f02ca02449f4824d08560fe46804dcb8c2a1112674ce5f19d2372a6ddcdbb08aa119c7ab4dbb9b56113c6dd45d78bae4a8c9e18e90a80b37c477190a71e21500e0cf822293670f244d95401940e27fc28a8962930b13a44c253ff9e023b6c8538deaa7fb38945968edaa7f7145455049b38e0e26ca9fcd39b085537f61488ba693670594050860d013e1c9c4d983a511fa42a24d9c16501420cd41938dfd013e1c9c1c593a10e4e0da40c1833d0432082c10983cd078605940508723266e161c2de85b709ee3af483484e10a7a4fe49a580c71ee63dfc4d953f9878645068a0811c9bfb1c1c6fe53f7a0e6156c9cf4dfd813e1c8c0b2871b0e5a3f441c5835106d60cd404f872302ca1c6c3968fd1067a028404893e90cba09a403b8dfc9d7b3af47834dfd879a188499b85bd09ee37f427b83cd1362138c9c583e30f9a1e6c1508ebd09c24ae49fac5e315553af67858ebd18e237b29f9c045265940f603393e89eff152c5534e91a07a4fa272ecf7f1cba0a4474850a78b6200fc27390a70d4d4fc66c282911ac14fbe23584711db54fb634490d10d49138e6328a0489c3138c6f984e11bc9138e27284e31dc94fae7128efd052239d29f2d3e107494f8e1bd89a0a7c31c9c9edc32706d127861b889e09cef0ca41b44a6b9cee0db41bd8a6aa7b3175c14142f985f24bf29e7ca5506e6262a449c893151d4f162748cd2a6b3144c4ff53159a1e3b4414b8e6ca61f01747f2529f939a275c1b889c8a20727344ae837d13ad3a162dd93389c270c0430b4d059a0a38f47098cfc9a0b3a14709828d1a093a16698828f1d09384e14c82931c25432e7c882e51f2533ce7868d1d053a38b2622c1291889337e66f82e705d233ca84dc48f154120de08b81a885f320dc17c4df99bf2440a73bca8f06ea2952703c9ef13c60dc45034dfd8c8a4ae47b990591bf320dc9e74df58b664bb26eec4cd09b23df2697c4df09ae132c7034d03a13632ba0b2c165023533862de933680c301848654a7d8b623982176cdf51bfa133c6fc416585da340c8bb934d14fa34bc1fb867b0bf6027c97d90130792041c391871b079a1c247c292c702ca13a44b0925d063a0c9c6704d2f8ca6027c6974a7d85da340c33d85fb013e4bec809934d0792041c3938ddd14fa4f141b3885322b24d62708c37b06ea284a705c29919fd29f66ee82ed1a06027c97d90130ca219340838f5b066a29f26eec09f05da4d348bb86531a5f34bc9f44d0385da194c327809f020e1c9c85f8673079245dc9a68d2f1bba4fa41fb917d10964d6c0b28d029bbb19cc21a4d039a060e944298ed10b523872697c72f0e5a48e48e74d03874a214c6878e6d25da3872425c36904a20c7484e4771825613444f346c58066020c7f1826085db1dc41e69271009e0fdc9f186c5013e404c37c81070e461c6c39387091f0a473c96380df218a131427480a9016e261417686c321521b5c211832710964a7a67dc4531c45212e121884b1a3e344c67f8ced1a1a16cc35383f100c200f409487549097212c976937119e316cc788484b9cfe39f46ed8e651cee0b9442542ed813e1b1499c877107ee0f3438d872327c61c248e792c71f0a13a44c2804f172a025c2ab80df0a860f241e1901319f642ac9f28cf105d933ee04f9299130b1c8c39385d7050e4fa44c28db899c3214c9e247718d8a33ec38d809f20261c9c21a85cd0c061b0c36b8327066a041c8138d0319c21dc2681d3d919e9338681393e100664bb473f8ddb1bba4f6a53ed02714fa4f5c26d8ce09a031c8c393865d1b724e6c34c932b261d33ee2eb809f079a33ec2eb809f0e361c9c21a93150c0533ee8e7828699e3382c6808cfb19e20a5467b4d019a020a6c1468d029a0334046974e0b9c160a7c14982991c213a0e1498e089c77006c1434e0b9d06382c14b8e3a9d070a741478e82a7d3175c14253e79e22139c6f853e5864e1c9c1d2934d06d14f8e36293368ee334443b88d1f1a1a010494353e19c3e4bb47374d01852234029efc5c927bb0a4462a53a9806a412a813d0270b6616d477253a78d0e412a9b4d36909ce13447a153699e62134c795518d874a4632976c28f26d1) (ReplayFast.packedGroup 6 0x10c7fe8481017214d47e78222a81b30ac80b8bc6a81702e401544a38ada064c266851b094650263fa8800a80f20143f25405816602e43f352478ade15b492353ff85364592251c56b0ada04ac25153f9826a00aa9fac16d01bd4fce0f890eaa6c31a3418a4b0fa6c22c3c3f353ed87ba1ad43984c918186324236ac6b30da94f9600a802301b53e1e7c38288a7c31aec28653d787fa12b484a51a3876e468a909c5b324254f2e00c80fb050e3eea9e1c75b271211229d0cf091de211846c153978d261a3c398538d995e1d6c9c4c0fb1f6521262e98286875f21241d7536b845203240ee4cd98d1204b480f8cd909494d7648f891d00ee01fc9c6899aa693192c135885483b7076c99cc77d0f960f8a996c6b10d5e167a992c7470732433a338c23101ce1cfc32384930ce14c8e1c9911aa6371acc98bc415206a4c2610c848aa5f3105421952d98be24b6296ec559227d4b662fb9002a5a71d0438452d1882a470295fc2350e0e07e288ac6510e8608d488a52b58d661432045c7490ca203e47cc867d18961f9a044c08b00020222133cf0b09aa3b920b2c16504ce0a6c14a8e088a5b191c29652b18bb21cc20e0d04f03f105460ae815107be425411181c1228d4aa634a802b212a019c1855283849a0c3293dc2311bf11c5611883e885fb15bc1eb864b0e2a0bf28c6c17f034d450601e8fdb1f7f3efc0a344e189c23b7c78584e71bd910ee2c1843a82cb3b440b28e1ca24714345b550ad8c1e18ea83ec5ef0bea400a82cc7170e421b4a3e3c7230e2e19f2335d16122c61fbc3d4452d8e7e448c1f2414f8e8a19fa0a4c5b509a204ac90e4003829e000c0a4447d8b6e1634307902d0c05080621c86470e6e18ac2a486e10cd620d43e387ef0a5a080423e4f7387f23dca7e8c37906da25f27c9c4e716593e466c282e31d412efe0188bbe9f1f07cc9e548478c42211a7abc6b726913af639d93969d231ae498d4e138d724c925dcc6b7261126ce01a927a90af1ae498b47fb8dd64be23f8c6bf25a11b962ee92b48d5b15bc3f8465b82561fea133ce7b051a38aa0b2c2911cd9027e393826702ca4e3c04f83c901421ab4429933b0cb61734821842907ee1b94048934b06ce4c6c9f48e131b72185c96e930a8d5b196c2e6816504ce4e3c21284290dca0284393934b0cf63b2c7698ed10a1a199c9ce465b8b9a027c821816504ce4e3c21284290dca026405083c90226045433d865b11ea26ca32dc7230e361c9c7658ed31da2199c95c939d2612466c2838f570e1117360b28267271e027c1e480a11d7a214c04887270d5a1734196836306ca082c74845cd8e4e099c0b2938f013e0f240508ebd10a64cec42b86e501221cbc396865b0b9a3e440b28267271e027c1e480a11d7a214c04886e510ae196c213919b0d5a0264393933b23da00841e1871b0e46161c3848da320ba4d2c1b2832f1f1e185c985465b8e4e170c5dc92d11f963f0c0c593e9063a196a356c16504ce4e3c0488099013e02841e48ebd10ae1c9c429933b23da04549c1818b0d5a0cb480d836308564a0c9f446ad84ce0f240b280a1271e3af404f80910132215c3938853267647b408a9383031602e405b86e50e5e1cb45dc85cd084e4e643568f91a67241f4329935c8d5b062c19e938f0df216842fa938921620d6c3564bb98e4e4cec21585c30baa2ee432e935d21e13dce2ea859e9eaf0f0c1e6918d09d64cb275ec2670dca397e7698ecb1b7711947624da39b4636766dd846508da114c6d04d019a023674232846d1b2536766cb84731e51340679e8f2f08ce36724e1c4531e4d26ce5478a0706f22682372c09f02ca1b94329903d0c6e19cc328864f04ce4e3c1f9860d012202841e489b310a63b547688e1d1cda1b1c1488a068dcb099c9c7809f0dca173486349b38e4e4cec991836327360c7421583f70b3d1b960b287070dca027c1f98621266e16f44d981650142099c1e4809f0e4e270c429934b06cd270e76a8ec51da238747678e6d09ae37f24d9c2670792059405083cd013e1c8c396871b0e4e3f444d9832f26960d924d9c9b10c8a13dc95c847f1ee64f349fa89fa909711c42318d968dcb059408a8113013e0264050826707921c8c99b85870b7a10ac37283cd21d6037c5ca9383016a1c1c42548f58d961b34787484b89e214fc28184c28dcb4cdc2de8587018e0fcc306872f0e461cb41e18707079a4a8495f90eb27e6088c29f833b231a0d6c47a818b21624f4433489c287e7011c833426787e61b9413347d39256225428a891c84cf099c0b280a1013e194c81e83c90cf64d2c2fd93e48dcb0fcc19382670ca60ccc0b280a1013e40f41e486510c9a1be43938f5b0cf617ec21483a52742409c19e86ad9cbe3abc6e043f382ca026404882670142027c329903d07921944327864d0df21c9c339863726d642a41d2833d26464e6c21583f70812212c1e68353269643ac963925d213a13a427686831d7a0fcc2288ef71bd23bcc6388eb68cd3118c2288ed88c2f3e448658f9305c6361a150c2911cf9074629981d084cf1c9c0b282670cba0a8421490a9084a4e6404f903d013202841e683c921d64d2c9f242a1813e0594133865d207a196432a8099014226cc19a8333215a1be432287270c2e0a8421383cd27320f0c1e4832721d64d2c9f293e1206a1b0c2fb940527fe))))) (q (q (q (ReplayFast.packedGroup 6 0x253c9cc80f909161c9c30a8ead0a1a112c08b93950022028c2048a0304d6136c5e34abd898a2b2c2b7856b153a15b4558865120be121498d8219017a112c55e90350c221a7455f907b16430f342b04ad195a231a42738b7295a3133c5684b17890a121c39182150a812bfe2b68ab50ada4e6456bc49512992b462698b60959f1214243872323112b2629c853b0e46463a379c1cf226905162b789b9098a2654379814518ce2d8422a817100962caa3ecc541042a121a3a9cca9089e31ca379c463099e119c22784e7194a2cd45b68f8f193d1a5e37786f30b3d19e632887e68bcb03e424545a18182112a29ac015004e05c228fc5cf0d6e167a098cc250262119428f85e50b4211a429a45e58ada31a436384cb15fe14622d0c51f092e30942d084df099643145b945a1984a1b1c09886670b4a2b5c4028803104a20ec2f2857d0d4514d665d84cb1641147e098866708a6309436384650b4a11a4236851f18ce31b4595852f248a165433c9073100a200c5b088251076137c2d085e5162a2e5c2be8c2b17620ca4623451f826211b42348667184a169428f8b3f09d2334c564451f826211a424b804f081213a46094131984a169424b851f183e14d4098840919a645f492d802d00922c5c5888acf053a1b1c26f81930ea6021c003921c826330942d28497098a04c42a190c509d22d3c3638ad71002201440187f5104a20ec2508b3b16e610943ec8ad1217e0a2c2f4857d17ed04c661284c50262125c2128b7700920fdc56b880110061d3c5bf883b248e13b45978b67162a30c4128813f0d2e2c9c5d484a924a2114463d4b27a1e2121424580b9121f04040154131898a0fdc24b8c2515ae20043fa84a1121e13cc59d8b7f00a62b2c5a28b270832105420b8ba30b3e1bbc7fd8539026203040154b2797523d6c29c853b0e42084c285490f984a131456b88010e9e491c401883b07ee178424b84ed121e2cfc5888b2f162a2c9c22882510d2e2cd4308859f0836105c5d4490f87ee013c219890f159612c425784a917521064878940500552ea62b7856d1531243e2b7856b17461054254890e974715b448e45358a3e2e8c29a8ba908d6304a5d4ccd3098a30942748ad710021fd42508c0c9747125c612804908121094262846b16ee13a45a7cb4f16ff1d3c3fa92470942320a5bbcc89248e501c56b45358a3e307c24b8c250a6a431492d84c509da11ac5904b458c1e184429c4b21964232ea57fd409094114d628f8c2508d614d426287d915ae2b462628801100e1fd43ca84a115a213a461a8bac95a330d45d447d9898a2bfc56b84e910021f6457c45358a3e307c29a8497184a1024568856d168a10545524b458ade2a52568c45500222b440858b45195e137c5b64b45818e15b420a894d204608d44de80d114512b4626f8ad08fe7137c5bb45358bc210ca28fcbf308ce2fcc3f98c25168a14d426784a10fee200c28f45358a6a113c656453588c610dc66285a519a23ff4297859520e62dfc01f8534964312843fb880315ad1fce612849708ce118c2278b210fe6136c2d28baf0a6a010401f8ba306622db25d7c5a5186e1a243638ad70d46200c41d47f38b4a15a41fd861124a23d6c31e8641175e0054016804d00963f3c13787f3176a49146094bb58ada32ec5b9855709ce2a925d7d0eb01723d6c88a80da959715bc2b5856d1562105454e47f38c7a190432887430dd61cc435b8cb88b43169426f803d15ae200440388030e9e1e5441d924727fe3f6c58a8c63188e0a2c148940c892f125c2dc85bd0cf62b2c24b8baf0cce16e42b7856d0b422ad497c8a9e8b4330942c28497159616845d786670b161624234845317fe304c05c804f248a15b455a84250fe52ebe2de8c1e973b20144124b09803605c228fc6c70ada2b5c28f84d70996137c0c78cd1198a3e3c5bf4ad78ada333a564cac9162d16862de85c10b422ed42368b168b4316f42d08ad716112d3e2b68801199d2c265a2866715932c245678033053a2b245404b09884a2cbc2e392470d8e1d3c5d74ad78b7a11b460f4acb892e16e460c4ac98f1e208c36385ec949f105493b47f38c86142233cc56d0d8e146426284df09962d845278c688b87012c9f9449797e6309466684970b86118c33c47d98fea128233cc46519a1170e2d085bf08c62eb402085358ada136c36386790801125e2338497199a30942c585890b0a16842b485c30fb2133c7e784a1005a00d401f87f70fc6491c232844f0fe616fc5bf8c9315962c2465681f321b214d23f9c58b0b1216142b48ac915ae2d3c5ce8ba300d207cc29ac0b91eb600ac09785348fb3125c2e185850fb216fc5d49245089e2e8a3ecc5430b0a11942278ffc8cf345c428c45c3962e16fc2328b44892f33342f08c2504a6170c233844f0b4201047e785850e0e18fc33084970fb203740f994110082139c33c47d98b4201047e785870b0a2cec59a926d0a5e008426084c50cf310046268c94892f19842d080410ade041c24b87f30fb219e2a08cb6d248a2dca666cccd1849503e034842aa0e713ac83950d98ade15b402c8069081e324a7e7c4cf21b1333626d85a108ce118c232844f1f9e333486cc40121b21282666c5851ffa16dc5a18ccd195249146604ffd99a22d146569245198912862b5856d0d0e12827e7c041183216dc2dd8bb48a6b) (ReplayFast.packedGroup 6 0x1a6424a813322fe25320aac0450ada247448f80f9020225340aa9071014e17fc55a4443808a43c4242848b087a10fc07c81010b3e05542f980a6881b06140a2894f092e15a42b683fd081a10b4221891d154a12c425790f1090a122c21f85370a5e083410f917b09ed10361fe8185028a253c09884970ada105420c8417123a2a9434b84af21e2167c21e84890fce290c10a820d043203e407e853f0e12155c2ac8ab9137a41c43a98ab5084e17fc4ff935d15ea113c5754185828a253c24b856d07ee061420684a1082a106448e8aa5096212bc202802b21e210fc07e87e689430fdc2b68443123a2a9425884af080a13a48788acf091610fc4874443896a12a448c8abc881b15b40a284970262253c0c28c25081a110c2118aa7154a10142b784a30fee128457c8c8300ba103c3f288050a36064c5b984ef159232ec21f846b27ea2cea251c56d028a125c098894f030a3094206844308462a9c55287e31006146428d86c3094619642e785ef09162ad410c80f9092a448a251c56d123a108c1fb86970fb210142b6891d08460fdc2b7843d087e167c2518059081e2fe2251c56d123a0fdc01581c91ff613bc190938726120502221c3f70ada10cc5828cc10946105420c841716f62474552869709de014c564853d087e12da206c56f0ada109421491c1191e330425087f70fc6200c2068feb0a3217145e986cb22320aac62d4185830a309424b894f028a110c1fb81310fe62a8c21184852732121c3938709043240d40a286510ada125455a4aa389be2dea3f9c4c516211c262b6887d129a105425a8abc830b309424b894f028a110c0c290c51591110e262840900a6135c3f9852f030b137c2658b72828b15bc24b8131129e15b454c8911122606140a284430e122a5461284df09ae2a8c3f98b1180a61022551c56f1226244424b856d1532253c0988145088606143848f85218a2c4422a8b6c8e1312a42028acb0836108c34b8b05198214e425184ef16f5110e0a281850ade244c488856d1532253c098849708862a5425484051596107420d84230d2e2c1466084a316f6431429e80c1096f07240154443828a06142b78913122215b454c894f0262125c61284b70866132c20e841b0886330225bc497028a13142b78913122215b454c894f184a1c2425b9253088512de2b6856f153242342f884b68e130514211856f0ada2a64284850703021acc25bcb351329110e25b84b50a5e167c221802b00a6135c3f94145830a15b42b78a99129e125c6128435085a174420e8709152a0514538c4db09ae132c636852f18d105162b78497129e061421a842d0ba215b454c841d0e122a540a2847e8ab70e7c0d641458ade244c0c2842d086a174448884970ada2a644a7855b096a167c2808503096e309420e87090d2e04c40a28011039a14fc5388aa327ee0cd42b78569035e3fa410789470dd22cba593c741263129c62a181430ade2a542b68a99040607fc34e8aa10bf6180454f89f7164e057c1cf89b9200e29c45414b278e2615bc0ff899502e24c94541862b06f20be20a2c56f1226061421684350ba2244424b856d1532253c2ad84b7184a10743848a950056058c0b481448ab715bc6128497129e061421a842d0ba215b454c841d0e122a5448889130d2e2b4429c8541042607340e4850b00561acc550869d1546058c2ad47098ade244448986970ada2a6425484f109ea49842ab87090a8229bc0e6816f00551c262b785571546150c384816f0ade244c48891d48e1315bc48889130d2e15b454c92611372050c25481ff0886167c28f8699061e0c7c8cf8a74830b15bc48989110ada2a644a78131092e2cac0c284a909ea0114565842718e61d4c232846719ae2bf45a14185984a125c098894f165615bc48989110ada2a642b48a95148a109c59387090a12141c56882130416086c0c2851f0a82110c8bd47098ada15bc54c894f096e2a546128497165610ac3848099013601144a384d70fe614bc2ad8aa30d3a2a842fd8b2f892a2a7a384cc25092e253c2b78a95165610ac593856d153212d448989110e12084c0c08643132a2cbc29f84430b3e17c459ac51715412c9e2b7891312221bac34b8aa30be22c9a597c56d0ade2a644898911152a1c243218181031208641098c25092e253c595842b096a12dc297855b15461a7455085f10c02167c0538b2f01a6368c30980c4965f15bc54a81451849156e4a78c250ab60512384cc25092e253c595842b0ada15bc54c84b71226244428692b520ee1c6439087270a3e2a8434e8aa30e1214bc2ad81450142029430186351b3a3ec430f47098ade253c612849716562a8434e8aa30ada2a6425a84b71226244438483cd0c22427486380a502892cae2b78913122215b454c842500922b2c2044b278d3a2a82565c4a91772475c28487210d76084c321859f0886150255ed0f1090a122c21e821927c2167a558c215090215024a7c56f0ad615b44a78ab1153a2b2c553c5090a0e0864393848a94cf45bc1f34a4589b631ca4a7c56b124215bc54e856d15620ff424b8acb233647045338a45157a2a9c2569333090a122c10c80f9017a04049f09035129e112c01582890e3212543088405157619dc2ff8a0304d62f1c2328bd4957b15ac2b78a9d15964704522856d1562466c5338497184a131455e8abb092a)) (q (ReplayFast.packedGroup 6 0xf240b8c899126623fc113919e80530cbc19a869f07f23aec27d8e311e2a3c8c02086cb274d005e014801707f20ff40b888a7065e0cd478c8f31122e1a7c69080a110ee363427d8e331a46363a6c6ce311b1a348e0648b2c9a43348434fc3f707f20ff434f8f1e9a430fe41fe8d2309f638c48918d209a4738cc691912385321c9278cc3f907fa3c5478c84fb1e62245a1a6d1b906993c9683c862312353aee1fe8eba8c47188c26d84c907ee0ff452c832f1e49188e1fb83fd14b20cbc1fb83fd0c463c7a86cc5b5259d432e7da86a2a15f1ad41b1507b8f2e40d283bc16709e941ce04f90fc87231ad41c850498e421c5c36b50358b964ed2811c0c712131884865482f83ea13d22cdc5fb0855165e4178f60804b00947cb8908804b009445583c7121116261ab8286804b408c012859b0b12165c2c888dc804b21fc0e98025002e035c06485890b2e0fdc1fd8d7d1af2190422c8d86a0470f244844ffd8666185a39dc92d0e7624a27e7c2df1f653f361fd83fd19913ec6455855312353eb632e83f907f6040c2464f8183461b6279ac6b324593cc61fc83fd1e5706042844f278ca2121278ec1c5232d3ab61c990f49cb33d448ca4e3f84664c0a705c37f06f626426fcd3bd0acd36863a492f29b2f0c641b44d638e8620ca6abd1330ac9354e6a98d57007638fa6a9c0390082368266bc60d0c1e1cc2082d381020933463298c0c999f464c84b4ccd9b72167c3098fb2998b18445a14cc186320f3a65dc1bf046a088c08e80d31f4132e635a91f68db71d0436d4cad8c1a184c87e4cab92c6281c28b89fa8ea712243a94947892a123c4a34ca988ca114c71f4c9fa32a4e1464f4ca588b23cd264fc75b060d325626e8724888303f42204c9382a606aa0a8c23302a206aa647c20d035532268ca875a990712b427a4c7b9e56132c7984c7388da358a636c52f0ac931a63a28c67a6b619fa631c5670aca316e29784f4989b29bc2b24c4789222a0a61bc5b115e530c61fc841b260d30ae18d8fca984b12444fb4c1f81f203cc2244c198d120c5a609cd5308ce38e2606c7430cfd2ffe93180de97f31c64393867e8cb7133432d444188821f9a5f9d26325511c962da872497ab1d2485e4bd38ca24e6a5e3cf0109b63b6a5dac0f706152ebe07c86788403123c1004bad8e8a17ec85e4ba982fe4b0225bc689096d2e8e8578002972f1afc97a4b7f882a17925bdcf111b120b9c75248198dea0ee23fbc5c91f991f9602d87e48ea71d4c84b47e5852649323f1cc912122111a34fc4fb1e39188e2658f2088270a1c830806b1f65002e27d85c707e21b1c26586870fee002c00384130fca1d3c3f1882b10422064311869e8fef1a1c2e385ab09f61b1c25287f70fea208c41c8caa96ef0fd402e84fb001a1ff42524b738a5e13025b6c6b52645107e328841f09152c3e16c80fd161d2d9e2b9916696c31a441924b4f8b0e18e25a4c4931bf109c60688270968713dc93684f4967f1a1c095922496771eac4d24b35808a4fe2597c4d909ae37ca595c99f091e265258bc20f043606a2582c739036e15341384aff8d720c741b4470f88b23eb21d6c70f07592be63a4929295eb0b6405d937a95d70a341478d0e95af382c73642eda6d20bb2568cee51b12119c7804acf825a4d82564c61108952af696f8222956f16642c586409563291c6c98d97089e3652523ca471e5211547934a4788ce4eda2e6c5cd148d2a962d685a70b623e0253ec5a714f92a8e20484250b0e4baa549c46708e63962538c5b712b618e2522c37b2585290e4d283791525256e2c685850c05253e2c9858b0c0524762cc858b0c71243e2cb85890c711f6612792828ea73f0c7a84709a3361b943f843918bfa1d141c886da8de70f740c192d50d3b1ad41b2469986360d8232cc0a5035917361f0895a8ad308bc11889388a6f0db41358e6c896f172419f82950bd220843cb87ad04e6001c18a44b580a2406a030c24500c1128e0258b48894304ac2698687094d125e35985068907258433f4443839a12da21ec043281510360c082330351096634b859f087a14fa101c20d24f107fe12c803d025241220e4c42b241a10ca0c2c93f092a28120aac71b0e324c5a0a2c423090d04c64a78497184a15b40a2818502aa29c40e483fd081a105409887e70ca22ad40ff8ab70d3a2ae42e684950e1107fe38d87270dae076e19a847e8263110c0a280fd0ada103420a891d03920ff420c81350056120c2b4821f02aa131425f93970286125c4a784170d2e30940c28a71042a14fc2a18131148a080c0ff816902c626f44cd84a122a618043a389ff15120de40ed44a18a2e0552221c155030a11fa206c145184a253c0c2815514e2121424387270ca2086481a8afe839330944a7818502aa29c40a28b17184a253c0c2815514e205145688131148a125c2b683f9082a106420b8427123a1a5c55885410fce07340e4865100562ad40258d0b15ad05560c28145129e125c2b6840d02aa0fe420a8419082e2474552869709e213d455885430aae15640a18ab9137a110c21f816f23a9110e2b6891d03fe1bcc3f38a790e4e43c4986919e82ab10340a2894f0ada2a9c5528155087e499a0aac94f092e05140c2842b085a15b4553891f123a13d422186ef09e215644de8557157201148e08a4302aa122c82f8727156a) (ReplayFast.packedGroup 6 0x4a125a4c24d049e3a841488e64966f37441488dee95d700f4551c689242529f61e488e2875b1d141d6488d8b3a162c2cc8593119e219444649df84a209341c590ae90cb0944126838912bd218e1a382c711d2218c1e0859b0776227c47789df11d5218e47483c311ed217642e8863160a21924efc22b0a9a2c14173908892ab0e9442980ee926b07dc31149338d664072498c7230cfd244e2c38912911f11a444746fd8e721bf2444c6eb111124b68fd8b88883f040420f49298e923f8234cc1830d31110632a8440924704c4603491f82622cda2b5c00d05e60d1c84a405f8ad6017a48dc6b72625245e2ce93869227163c9b6490f89d64fda47fc3e112a9210e2a88f7e8f67137c6ee47a386de1eca1f2d09120310ef646d83cd0496093c42188db079a0a2c1a3824f018e2adc497863311fe1e8c3e783e5120e0ef475182c711f50f9639c83e491ff0d1c17782c7078223ea479c48d1c1238741498cf491cf4efc71248e5878e234a458c4dd174522ae125824f1c29229e07c87e682ef0944126817502ee22d45cb88be90ab23e40da88a483f71b8c39c86fd03f6453a3ecc8a90a9a24821a4c7c90f4a1f441eb80e5046221541a4820687d317fc15e43e584a209341f483e5045e0dac46187d911292286115914e910b228c064887287fb4f9455b83fc8fb30db44af88f08d2b09441268b9712be42bc3e946718c76185a1d5c38706c10d1e47287d9122219c446188a1124e191c2b78251049a093c9888695060a21f444287270e361c8c0718215041a46941dc88f111f60d1c98f8906868f0f54128824d049e1cfc1188eb91d3a39d41d483ab068a0d1c85048a1849a093c7f7467191ca09341278fef0ce1226639c8714912f23ec2cd89208ce32394988828b0fb2092c126824f002a2444493887d110a3dbc7128e7527d601dc8588291129e0e843388906911f117423a8db4910b21f447287d90926244243fc4c309e5070e128824f03850ff6125824f07f906f611881bc8fb3040c32e87d890ef16642c5863d0496093c9f28616875b17ec81c434b875a0d2a421cab70c2d166e0e7859a905b0124551481f858e1924416866c903b3224945480d8ba60abc836480b8d12434435147ed807e16c482347b983e602e4895478593be27ea39dc5b514f91ac65978dec8d5b231431588cc8d3f205401e8fbe8cd31ac42ef4623a7a219a4778844f1dbd166e128824f0dee0ee22c8c22b045221d22a3c93507c514a62db86388a2f1d1492c450f8f9e0f8a27ec60105811366064849b858e35aa246caeb15ad01862e5812b00c10ff666f8cda87f71ee43c743f99f1a36621fbcf090e1e3bc21f6c1b70a9609c21d7cdcf1b7a3d642308dac83f707ec1d740258ade00920b8ce951c3a0b9476940ef9d2a38741718d7681d71d2486740258c962072006c3fd004a00347988f3507ee225c496851709e2246a012c1710b2203bc49880eb004a24a2075c48d02e20fb448d80ef12623ec426c85fb01d503be006891b091a22ac48f83f707fa3f34491849b0a8e143a012c00d02e20fb4077891b091a0fec1fe8fb10e6e0e7c0128923209214e2012c00d004a1234455891f07f20ff424d881f09fa3daa1f6c1710b220fb2287cf5d09b63df226cc00d07ee0ff426c448d82e2123448f44d99f0638042668f5c891b057c0068f1d07ee0ff42468f831246126c6ff84d91eb91236450891a87db247c44c891a837b191c5a44171923e00349b7888e801b05c40fb800c82e34cbc006402998f6136c2648f42802f5024252400d802e00341fb83fd067213d200bc91b0052005c48f402992360fdc1fe869f1e0a136c76e400d801a00a40b8888f12361444496870707f60ff448785670abe17ec640839f20a505c600683f707fa13d40b8892d0a2a059c44b4171801a00a438383f7001a00a41fc859b121d00961e883d7004a239a077c6470c92244c7d688e681d70fdc1fc8f81086100a61fb83f907fa03ac01480ef08c205c46d240eb87f20ff4075887708b6371427d8db282e313ec6cf40ef87ee0fe41fd83fd0c4500a62398459005103ae1fb83f907fa3d7c27d8f4c80530fe41fd83fd1b5e13ec6db400d87f2247c916872707f60ff42848219091a084c390854102e20f5479a850f001a1cec00b888503a6159449681d307f60ff42a089131252191c1e181bc802f3cc4014400d802e247c45381d307f248b439383fb07fa142410c848d04261c842a081711e623cd42a18561098a225c496817307ee0fec49189130872354c0068491269621fa006c1b70ad6089c1ea83ed001a202c40688110f6a1fb43c291e122c6039c13488e7211e21fa006c1b70492210c2948711025a485c35687fd01d603bc00648a79e622214014c029112d221644288aa9143058483c48998a2224b2447c91b0a26225a442c91b02da41e243bc3f907f60ff47b884fb1ed11a7e1fb83f90992132c27d8f4e8c473d4c27d8f4a8b230fdc1fe907682e30fe41fe850f11e500a679a85171259007e1478d0c802f3c943118029123e3c9431181f5002e150c0b38335065e050c1fb83f907f60ff42878f35003e22c444288a106ee3c4c6c5845b1e2d007e79a83f907fa143c34f8eb1003e164444783e107760f24012828902e21b2c71a8e81051a1c9234fcf3507f20ff428783f71e263c8444786cb0776))) (q (q (ReplayFast.packedGroup 6 0x5ce087807b11060f3443583c310e606d41e4886f037621d4115834707ae09441268b9706c221e40b9856d040d043e03d834701ca01e40878023002a0d241e483c3079a035c11483ab077e227445182c7086e1c543e487a5207e22b43a180cd236218848a14437879a1cfc39e88ad115e0e742fe86d883870b1c07287a90fa2070a1dfc3bf0b3a162c2cc859311b90efe1a483c311f603241a483cd0046005406b8347049e126a1d5c229068e03941eb8251049a093c0dc8855114a23e406482c703762c746b68d5f040e0d140b983ab11d508a6118822911490d2603d892e83870bec386871483770d1c16387a90f860bec3889144837329f4469407b90fa4f9403d86f9156e0d1c12788db077e241c3198d730462472c163889680f71be455b810f00f605de3a48fbc80f70d1c0e19071092a0f1c03d83bb068e227487088a280f721dc4698349113901e60bb807b00f223320bbc8b3068e0944125824f031e05dc44d83c102be22dc1638ddf1c2a3a4c09491410b663a920bbc865116a01ec46688b310da0d1c1288023049a093c00a81d30192035c21b83bb072e22dc1638d6d1abe0cfc6b7407b916621b41a38023049e00541e183cd116e035c26c889a80f321b4443822d02ee007400a80a711660d1c072885f07ae092c120824f0a4e226c1e383c1117222dc4918899058e1f443e58d071d3a385410387a1021601e403d81bb03720bbc3ac87931501149e436822d02ee22cc1a380e507ae008c00a81d30192035c48f843707761e1c45b443783a61be445c83cf160a166c46043d3868e21b41358870879711d477143bf819a236a1a4c73f068e1254065912c857f222c03f88b2838721dc46f410f922221f4248810f03860afc1a483bf11aa238c37e88d2877f198443b410f857e070c08783c70cc2092c2c580230b32093c00a80d70ce2227215fc10f057e0f2c45442bf868e0d2407281c30c92092c12782bf120649ec894902311a90afe1a3834901ca070c0878649057e0efc45242bf8df20d1c07281c30c920afc1dfc73f24f644a438a87d10fde118487943498386198443b886e821f21f41a481c30452043c1df80c910690efe08781c3068e41c4471410f83860d241df8229068e0394065810f0ed21e9481f83c911a60b1c47c43bf868e03942934349868e070c1a483d301ca10dc47183bf11a6149e0659128886f070c1a483d304520d1c2cd80c922aa1da43f483c3122a44e449243d383a60d1c1258023049e005444183bf01ae21bc43a890922490d262cd81c306920d1c83881c286931cdc1a3887b10de1b842a6862d0b2d070e43e83490386244446d88fb120e166c7408920838721f41a481c3068e236c47d88a90192166c1df822922aa2484497876b036e1f643be936a878b23442cd88d8869321f40e183471222236c45482c7045203248b0913b22a9070e1e3892710fa0d1c0e1892f12220f1447d88db058e19ac8b084370f4e1fec3e0912112410afe1a38903121a0f1447c88d3058e19ac8b084370f4e1fec3e091211209070e0e183470496093448387390e2a1f443b787d500ee3dbc12688f100ee092c46185ff070e0afa0e1c34707ae241c48887390ade192c89687150fa21f243e5876f0fde1e9441e87d522c645849a4807711860f4c47d81c30b36236c36f892105ce206c8d0852706910f4e125824d07a61aac49585fd05791bf61a38739225a1c543e887cb0fde20f489c916311b2118422f859b0dfa234241ac34722aa44f43b78901106a3d82377cc7b035112e637784b924bd3c16512896f0a2628a24bdc97b22962aaa036c07100d93b762fb85f10b3d3aee0df81f89d47030c30e82dc9d03039c11880cd229210e4087870d22d21da2337c6470cdd38d6080802a9c670e2487a4e318466057c0d44e018772088c17f90b8902312a48d4855726891e0e0db90d71c0220440ca87829c0306dc86b92c9259537fe249893e8f1302e402780db24e216f43088641222a18f2000c001000e052a208c78908212c6e05a93748bdb13ac25f45eb8bda15dc2f545d580622c6a0a8c5d5256100360068150999b00346664cbb801a32ea6f6c00d23312cd60068b34887b003421e4259801a096234bc00d0d2d2b2e0068aca8a3f003428f4443801a110a241c00d0905377600692a89b9f003480741bf801a06fa6e4c00d25b13716006932c9b7b003483e4db9801a4eb26dbc00d230d36d600693329b67003491f4daf801a4d5a6d6c00d21e13696006925c9b3f003492b408d801a023204bc00d012d363e00691ec9b1b00348a34d8b801a3fd26b5c00d1b71354e00691c69a4700347cd4d21801a42724b0c00d12c1337e0068dc890a300344284cdb801a40c2644c00d200532060068fa098f700347ce4c71801a3e7a321c00d0c8500ae006802a8b3f00342cf434b8f9a1f243da87bf0695301e3ad87e31b964e225f9d27501892cde006809917e60472349c6930a62130a3f0c7e1049609340b28c07066a2cda603c24b049a059419a8dda8fc3092c12690d3068e0944603826b18e200f41488c7b1d7e3c3c94085b30f5e1f843ee8feb08023ba42128ee098e309441258e2b1c3631c47174c7b807a0a4475f8f0f0d123ea494085b30a2a432a603c34704a2092c126824f1c1239ec7358e651cfe00f43448129162a1b1c5518839058e) (ReplayFast.packedGroup 6 0x13ec1fe8c5f242d126e931802a8927163488c4475807e2e8a21bcb53051e2b4a1fec4fb1fd50f4e343868907a62eaa1f0c5730ae230e489f8ca087a7483c5c7431186222faa1e2c02109850efe1488b8a87570dec58143a983260654574417382e62a521a5c26918420a5c56c4349999612ec64c4345807a4f721a1c6d712f50d0661e84fb18650c4e0b684f2862344fc607426d8b2a161c31e41fb83f609b460041fba21e07ea17dc21d042215d40a1819303522caa164c5bd0c790afe02d805d179d09b62288c0884ab003c5d042418d0e1a24635920f185907ee2b88575202207ec5a3846b196907ee23484751671070e97482751c26098c13286991ad637b20ddc48f0a5906e60088019017e029c0d2940282e7124c5544147808645e2098d0bb25fe0a12088c1670ab5043e1b58af910a50436372919a81d32a644ca85fb27f5033e1599042815f04ac26884a480f716d402084cf015d01e6276925a802b033c03c81110496008c126824f002a043408780e900f60eec1e388911146035c44283972356358414680ee81d3043c086807904a2092c126824f1cca3854749828f16920a3412b8d071d2a10a419a8e971d4a2bcc6ef407b821a0444066810d01d20d1c164810f019e01ec0988173028e06e2074c079068e0a2c128801d0496093400a8e6b1c3609ac00f80e910c506e6087810d019e01e41a3824b0046093412780150372035c0f883c11bb62244135886510c506e66a88d611a8a0a3419a80ee82e7043c0678079004600540b983c101ae36220b9c347049a224443288e904d639fa0a3c12900f20d1c12580230482093400a8689062e1ebc3d8877902e6035c0fb81d3028e000c12a84e51c5105ce6a88d6104ae09b43c5413190c2219c2cd83c110b9043e0868079022201ec145801d002a063c03f80a707f90436067811100f6238c46883c507820eec44e88d301962c12067c079068e044403d828b0496008c126824f002a0e9c06781d3079e035c26c810d00ee01fc15f888d072e09ac2468e08821b093c1a380790222033c011801503a6035c26c807b074e0f3c145801d049a04341358cff014e0e5c1d08e6d06ea2382086c24f068e01e408880cf004600540e980d709b201ec1d383cf05160074125824d111a233c0c78385014e4f02067c079068e0444145801d0496093412780150262033c08682c71cca3854683826b051a029c74a8865072e23aa086c8e51139033e03c811102620d1c0728231021e031c086876d0ede1f3c0e180ce82630d1c125824f00ee01fc098826b051e42d44464131868e0944125824d049e39947358e0915ae0b1c19a8130821f01ec1d383e1079e01e41a3828b04a20074125824d049e00540878e651cd6382467f82c7014e063c0af813182622232087c079068e0a2c00e824b049e0054135810f1c2a33d416380a7031e2232087c079068e09ac088823100f60a2c128801d049e005414683e30fa21f243df8173014e341c68682c70752043a0b9c3a707c20f3c1a3824b049e063c432815f111a23dc1638909224207ec47785431c7d04c673f8ddb06221a7a088c11100f6220c1a3824b0046093c00a886f058e21cc2cd83c1077621ec43580d710ea1b842a689091141044603c828b003a092c126824f002a04c203dc07b00f20a2c1a3801d04960934127801507860f3444e88a3058e399470a826b051e044444f40e990ca029a03dc0790496008c126801503a60f241e180d70b2201ec0da885510e6234444280e9235635843b6828d0a1d01ee03c828b068e0074125824d049e00541e1807b10de21cc16381319cca38541e9828f022321940538d0680f71be41e483c300f61dbc01181d3002a035c03c83470496093407280cb01d9043e1a380e50ede0f5c128824d04d60a3c44688cf02222e5c098919d11ad03b66a8911f1ac103a61a380e50046074c00a80d700f2092c12688d1110a46ac465828f1ac101ee01181d3002a035c03c8347049609343e8807b01ca03a48d580c90376358447c828d07c503a60dc80cfa1c60f8c1b6888c80f71f443e1834710de21d4067887280f30d1c03d810f11060f241e183cd10ea21cc435886f045606d403c87c30fa2033e385914480f3043c03d8883078621cc128824d0f02033c03c831110e22e5c43289df10f221a428a8880819f043c03d888310de0d1c1e18873058e09441278e9280f30904087807b110621bc1e6886b0496094442d83c910ea08ac1a383c310e606d40b980ed01d201e417d80cf0e9a1e341898be3021e01ec441886f068e0f0c43982c7049e3a92189c10f00f6220c4378347078621cc16388aa85f7075c114c143067501e61a3817301d203b4102810f00f6220c1e4886f079a21ac1e18873036a0b1c43a822b0046005406b885b00f2092c120824f06d60e1c1f188710f960d2c3d08311062608a46a781dd03ae35d4177803d0eaa263a114c10f00f6220c43783cd01a221aa0b9c10f00f6220c1e4886f079a21ac1e18873036a0d1c1638875045601e41eb81bb02e60dac1cd838707c621a443887c902ea1e94103871305f505ce087807b11060f3443583c310e606d41e4886f03760d1c163887504560f5c128824d049e05cc43882291cce2f7c7538343040d08a61a383d7049a093c1148207068a0d047344229849a093c5de833f17c1)) (q (ReplayFast.packedGroup 6 0x2b210ec1fb182a2fd40178049057e427c2748425043a3262056c71d0e522fd40fd8c15005e0afc21486d31836012484f84e90aea15c486e872d0ae619fc1a084e3077e303c5e784fb22be02849ce85e301590d0638e872917ea00bc21486d30b350bee38e872917ea00bc15f84290da61cb485f867f0b350afe5fa802f084a10a460d82bf196e31fc65a82fb1966002e2d2800a85f72fd40fd8c150ae213a4590855e857f2fd401784290e3a1ca43698c1b0aea0afc3338cdd0d8e426a15fcbf5005e10a438e87290da61cb433b8c1b084a15cc9ce8ac10d8e326466e8453196240bc91e915d043b13ec66540ad8ae615c42ba8a9b1566123c21c8c9a81073ebc65e402f815a020c0178aec810702b4041836b043a08440d781fb182a1c742b9872907fe2c3436b86cb12f60afc63782fa805f02b4041836b043a08440d7871d0ae61ca458686d7005e25ea15fc0ad161a2bec2678687068102b6041836b043a08440d7834305321b7c0fd8c150ae60d24262819b0e4a0afc63b84ef015a266a15fc08306860afc8fe43498e52020c1b5871d0dae1a7a03dc68700f50d0e36f834316a22b64041836b043a08440d781fb182a1c742b987290dae2eec4bd914b07a61b2c27793a917310d0e36f8ad902860d0c1a4920f0ada2eea1a4c6df15b2020c0cd834318862e6401881431756149c09587710b5a1dcc2bc852d1ffd0d0e36f8ad90062020c0cd836b043a08440d78343175613343e287750ec2200c3f2856e8107020c57043418dbe2b6457680410ce10bee36f8ad9098a00bc576804123e21f6c41587d70f5a1f7c5638ad309ea12643318689186e19c402fc05f24a900be36f8ad90b6613140fd8c1509de13a45698afb007a1a1c09582fb094a13ec5788adb0846306c01786c70696315217dc4c503f630542b887fd0fea1dec41c8fc70a564f22041c083184d02b60fd8c1509d2332c5dd8b83025613ec0198193029602b43ba87610b21090621685d10c05020e04183350692090417d86df044208742b982110352452c4bd84f506a200cc2d9834105163f6c3c8882b0d461b1c60d85ff023e165c604434185f615cc10e8211035250041a0871307490d465a88bab0062064c09585270ee61de43fa883f094a2fdc27d866a86831b7c17d82410692087410881a90ae625ec27a840f22960d045a88bab171e00c40c983510a4e2e143b9834b0e9e306c1fe8423173d0d0636f82fb04820d2410e8211035215cc4bd84f5081e452c14e828f18361134211843702563e543b987f5094a13ec1a08351179510de5ad8351086d103e2b9914b0e161c4c20785b3006615cc8a5870d0eaa0e941458be30f261d943128bce8eab0c3c10e85730e5215d419e83691f52425c5ba8b690e7b13ec66c471383f630542b883c707921592385cb51175600c40c985270ee61de43fa883f1f822fdc335cb9f0846306a2b6cb8f16a22e641d4c193186d0d2617d834903f630546378573043a08440d4897b09d20ea4207c19316b10ea65ac8c3717e90d269078bea8623161c301424185f607ec60a821d0ae608442b885790d061a24343831103520d248a5897b0326113426184e90246279c12042fb8dbe1c74394838b073a0bec1d486d30af21a0c1e986890d0e17c4188834903261c34207844d864e30f2207c5730ae2483c2618e3b17850d262b98571176d0c460fd8c1518de0cac61e42fb8d861b7c0fd8c150e3a1ca41a482fb16b21b4c5dd85f7218a0c4217dcbd10bf60bec65b4349898a07ec60a83490cd648649208cb71962114c66e4349898a0e7c0fd8c1516b2064c2668c4324922d2c0fd8c152492486411082110aea0d246588cb7023224da1d4c6c30e3a15cc39485710da6145c385840f098a132c26f921907522dd45b88b6f097a114c009909f17010ea60fd83a91829103e21185f10dbe103c5d2856d05f62d42207c39d07161b0c0fd8c150e5a08842b98571006616cc351883910821d3c3ca8fdb051e2fec6048bc100ba48bc1438fb3003611346008479081e13ec60784e909791c2e36f866b27522e64188c033062119ae0fd8c15188619ac63b8b83099231bc665466b988607ec60a84db09962d8c6378c6a875331bc9208cb3198e114c65043118ae615c4613866b0d121a1c1884083842208743858143034e2ba436f8b93075200cc3898c4901061d8c3bb834318ae04ac266814a868707ec60a871d0ae61ca42748342810700cc0fd8c150b222f1402e862501060a740838c1b0b72314c0858b291f0a457c27484fb18ad1c4e2da877118ae483c6308c3718511c2e3858b5e8e1b00cc1478bc88b27164c61a470b843a1c742b982110e5206bc1a181fb182a31bc62b86df172615c42778c6118921a1c03d86f902da159236fc33317de2b840cd86df06661ca438e86d7184e1b2c4d046fd9f4e20ea370c689067e4a047da8bb08dbf0ccc10e8211035d1a7e10e857304221a7a267cb0d15f6133c576469f835e25ea2d6c5710aea1f943b187670eee1f7c3e284010b5a2e045b890dd089e2dba338caed20962c32335cbf52096309a331c5730ae22b9489f8afa8c9702944bd459b814602942cbc575165646b428a915e8b273f8c2c8c03300b60a3c043456f8a5a146a2b6c1fb24963052296cbab09f62f9a293cbab0cc62d42287c19513cd13662e884208977) (q (ReplayFast.packedGroup 6 0x147a544c15b0055292e3908a4a817f46cc05f922b01e6088a06bcb5501ad0e4615d806707212a060698ab71b9d0e4615d901d0e560e4231dc5910c7529f60698dce94cf1b3493e43b78c360eda525c61f0d7927a637b92b693cf46cc30991d10371277e29680de93370f741098219269615d48db893691570064455498f83ca14b457b810492ff426414443b7876e0b6a49bc3b9079d24c63a1809f0cfd24be38b893092571d1c292492589c6239a490c9ad0aaa292a3c2c785140d233637482808e031c0446649158d36083448a491f870e0b0a48ad1d10b1a149a488d0410579243631a87430c6e1bfc484c6bd06810ece39083b306c900be18c802e920f0f7c1838fb300d6238a482c06b050d240e13f82f3068e0f7c1d882d3076a3204017487d803221f2480d043086923ee06a8880916300fc45848f9879e0ec498e48f7a7b60d9a36dc6b507161b6a478c7410a4923be179834707be03dc11a908f04461ba41438c8101aa4d2a475cf51085523a61b789e891cb2dfc57e913291c70f4c14348e1864e0ee243ec00f10f9237e5b386bb0b3d236646c8a848bbf106c2ef48d99316144c54448a194aa228454748d78b7a330a46ac87b08691bd637a859e8bd714645ce85ea91a7066c0ca8cee91a310544bd48cf85ae167a460c69726a9116631788c108b11b563a086d4919b1c141a048cb806240da460ce031c0911666a38d4d08b2352235ec6bd0d72167a45ccb6b127122de221853e915f1b041a048ad8c26167a455c02103190c06179834707be184c1808890817f0ed405f8c7c915314ac2cf48a58dfe1c0c1a048a38b7e1902450c3771315227e04f933e913b083c10f811e8dcf1904373859e896f1b2425b489b8eb6368a44cc0c1195d225e7a8842e8b13176c2c4489190ce18ea446c2690156126c1ae85910b3d222e35f818b0a5a363a218cb5d086122161be938a910701348f24881850e06fc640822290fb006c6ee487b809e194c931887981b63dd406f487790ca32b416448758ec61ddc0014873855a4202437c0b710de44aa438c3a718f921be05b83e103d201bc21b486d831a088a435c2331f5521a62de864090cf37141a84865809e036a431c2bd10b7216c2194861834a067c296485f834a067c111485d847a047242dc38716b9215602d85c9171920f60218f66906b1d14956867e872317f43a290530722206e1e982888ff714b406d47ef837e088a3f4c06325dd035e00a80d70fcb31ec7ea460b8c163bfa3ecc0c104451f56221853c8f9f027c1a847c5841e087c08e45398d2e14e23b5c76b24691f0e38c87270cf91dc60ca8770825704ac3e284fb1ffe1dca3e0c13703191eae3d5897f16751ec65668eea8f5f38a474f82e51e111ea62d991648f4f4774769478b8c8614223c4c61325ed1e1e28f8506833b030405e819c863f0c7c04f83ce8efb35fc71282e31d391dc619f8fa88edb1a5c29f449f8c0e127a3b5d10b227d0ff67278e531c1a392427d812b0d0e31e41fe41cb8396071c01547698b6e48ca3b3c4cf239d1d666bc8edb08aa3b623aac2650c811cc66e08eaf1dea113c771472d83060502394c55918e11c760a981630ad51c4e11c80f704451c2e1c491588a9b06dc39b854d2342443486b46fd8b7a3332379c56b06191ba6037806b04451b7e02e829f032200c404344b78b4a12da369c5b521491a7e27387248d23123c511414d89ce0534822926e8cef040c82f4671817e088a335c39d0db1198e7178f0f053a347a2d6c3871b65166e2d9803d2416411c420879522c9165e2cb819b0326374a2cbccf7032a33aa12dc5af04b500be0178e0080db00bc0364147805e051a0a8c02f02a106e601781b8820b00bc0824591805e335a006c02f001915d60178cba8ae700bc55e4571805e2bd22b7c02f16c115b601786f28a5b00bc9c0452b805e4e5a293c02f1f0d11f6017847c8a4b00bc9f6419d805e0672267c02f247112960179264893700bc348444d805e472221bc02f1b1504e60178138881f00bc86643e1805e3f4a1eac02f0dd10f4e017906a877f00bc8164351805e336a1a5c02f1f910d260178ff0868700bc7db4341805e1cc2111c02f04450bee8f993d4857f08ac5339084844300bc9cb928e843b02e43c48cae83f7258c9ac89fa8267371436b40af8b4a1bf435140ad87620c64292405f8d96412a017c0ad1812119c02f80ad005e02bc59e8b12815f131402f81fb182a15c45808b58805f2c8c0178c1b015e02b410e8221179d00be099802f084e2fea099c0af015a01048f887d70f5a1d3c0fd8c15205e0afc63782fb194204cc1fe8bcc826707ec60a8c6f205e328401780430e5a0934033880d04220cf45678c390266126a17dc0ad089e302215fc05f16b102be653805f984e302405680af089e0bec1f080ad0b6200fc27384010fb620ac3eb87ad0fbe1a2461b8129203e47e41ea805e815f02b42d8803f09ce10043eb87f50d0e1dc415f80ae85f702b4604846708ca443c8178b4680c31a1c03042bf8a2a47e2110c40b07fe10aa10ecdfd0159084603382af222502b601781fb182a1c742b987290ae215d45fa842500920afc86e909f085213a460d86d3015a32dc63f8c9b19661b1c27d8c9c815b08741108211015a047210ec71d0e522fd401784290da6306c2ba915f043a1b1c8e640ad85f6) (ReplayFast.packedGroup 6 0x35411a85b70c822bdc01581e50c2207c40fb80c7022610a4566893706361cb2282c061017e14f42829177079e16dc3aa810711da19044198cc311c20ee465681310632043c6878e1d1cda37d476a450580c2010c87586750ce610a408a83cf07b616dc42388ed1986473c4ef832306820ee41af87c1126e14142b3453d87920f3405f80610e0e211c37f86350ce619d42db92c7239e1f149a6889d094a0d045a38d210a3e1a3c29e9251175e108449b823913be013c21649378eaa0e940878ecf1d96114476447c5817e01849638b95239e10a4383843d0c4502fe030934b0f8a430c11e80bf023610a43be885d084e49dc0798b3a8f8b1f1449b8b5f13e52da647b895496bf018411a811d01e61df408d842724ee10a459dccaf16a527ce030875502361f1449b927513e60f3a578cd791c3e0b8c74b49f38b6e23b405083b90632255249bc0610b6e330a3e2c0610f8a046c33986750e0e1bfc25283410142109c93b83c900c21f1433986750eaa24dc4aa86bf0fa62d1a49bc11b08521d6c819406180c219ea040c03301010c8e0f8832280e301c40c08420920716a497648fb8e023f721b3ce7706cd21e61a1813909e921561e7884586320ee23e3d1171c1118c617282e91ae102b62d480ac8c53084c47080d301aa18a2056c033015918a66408c7b0749117614b885486470cbc49b41c783960f3a056c29d25c501862fd806080eb2bc46dc40618eaa02b480a80611c5a071c2138755084601842fa85ef00ea09343728f5121ee3b8c68e934d0e62417430e89f306463b0459d83351be211fc0c986d280eb423c22e8ea3015a071c2138755202a01d432888450eaa1f0c9a692db16bd01d60e3842300e911760e38423175e01d20e3d27700c217d42f78755015a405477f8c1d0f8638b47758075009e10a42048d1d269a14341fe80e9280211e41478ef51cfa071c93843fd847247144ef407580c21d5405690151c5a3bfc2f781071dc61cc42da84630eb63c2487b81f7026243b45b4406180c21d5403a86e51fc21d0c21380ad0ca6498c87b84230c661cc443c861d009611fc5a18aac80eb01842f78755015a01d487b813080eb018403a80ad016e10a4056804f0bde1d5406f81c79eea04c203ac0610bde10b405680b726fa211413480ab049a1d54021811502260844406887d0f8e19f448188fb0e860f3a030c5f50eaa02b480a81c7009e10a4211927700ea2e4c204806124e202e47ad8447046a1664394811e80c3013c20484c500c2114c2348e51218a13a41fe8dd480c3013c20486290c622e147258e0f1c2e39341f880b108ba395c86284e91cb6375c72a803100c12e4e8478755202a3a8c81240758eaa071c056804f202a0b9403a88e708d2114c74f8e9b171f07dc8754075815a071c02785f508121d542118429211e405412780b71d46037c3e1934d23d201d48e2802b171a2e3c2298e73051e50025c7cf6f16052e3668a84531a2d2e1e3218b8e838f1d540569015170e071c5c64b8f99022d825c6c46516dd071e5c3908f0eaa02b480a8ea3038e32a25c5c41d0055071e5c3824f015a48c405b908f243e437c75181c7020e11942298d3526e23a1a0e3cbaf108a02b43aa8043022a044c21380a101221f0c8f4802b038e088c64083a510a63b24763847901d12e1e3aa80ad202a239c8478ea30e6127a61e7832713d12d7e47b8b5e970b34241728cf8970731ec0158343035512ce1ee859f0d7a126c9a742d5a7c6262a056c5fb0236488c30b824f0f8a4d2c3e38b83084e0284048809925f617bc8cd897b170a1c6438d87490e8623dc10880f70aea0f3c05682d505a612cc2cf4b859fc219f410887270c9a4bdc1b44b838236488c30b860b101a423c75184291b390b9e6ad82e71c312e0658f8c1d05d22e22414c58310512dd62228b75088d0b6e16d82d916eb161400880e096e30cb4199836496df3a647714b6b9dc23afc61b8dee96d338b473e92ed1a39141628284f496c72f6c60e82e517111a4e34984f496c3173c3604b5f90a60e940b84ae584722b948414b5b8bfe0b0a1a2c5c906892d669158b58968f18d431b8c89121123b637f860f0c811d5689b8b4721ee028c5ad824b009a17fc950889d269a19ec3b385bf066623b449887551066165459c871909052d6e0519137168e43dc2ff82c3057a45dc9a6867b126209a4055876710664b5a5accbdb237e2c7a5a9c75908ce113c6be4b51970e02225a5c5a71693168c7714b47a35e44dc8db908f01462d1c15688d4968f44dc8d791b70146184c2ff82c319a21d5259ec03f1ba1020e0418b4c96770d9459087190e4e3e6259cd39105852ca62d78cf0964706540cd8cec96431af41b24b1d8d7a44ba58dc219191d2c4e2db8640961b086c107826f0666488c0d342378e9208da582cae90571238647083ce9607500465584ad0a112c069a681a895f74ee42b24af78122449a524c97726ca292257ac1ad15e7059c3c24af1809606b2423cd5d22ed0236046809721551bd62d885b5108e398a378c3b90de21bd2576c4f514b2265a574c5d30a4d2b960b18dae95c3184c9008dc50e061b5a56dc04b163505260c8814895b3234c5614ad783e24d9a569c0b7257a487a567c327066a05022a6c62d0a992b3659a826f02712b1e35f85ac957b17449f04ab38e56086c2864a9b8c3e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4f6237fce8319e9045e80a901b022e1bfa3e2c11720ce1bfe02890828c53028404c453786760f0c19245178e42237a1dec0c1088d0d9e50a8a1d0a6e283a17ecdd10522376a04cc2fd01321d0c1ee809f0cfe19f41b385ef0b3a2d1a1b3c74300c219fc33e8f990bde18d446e40998a2e194c04c811b269a193c17e828b0262193c326872706d20d9c57f825121a617d42cf40998a2e1c6c17e93350a2e18a49a586510c9a3d6c04c867308521cc204cc6292696026428b8653051640f43918727077a21b2314c5170ca60a2c81e872711ee0bf206ac0d301aa00aa28bc6ff0c520bf428b84232336020a314c6290f8a43dc28b8083149e1d6c39847c58c521f0c37f85ef0f8a4d3408d82fd07ba45dc3b3828b050a23da314c5170dfe17d417e83dd0cea19042c886bf01050ef628b828b211e0bf447b8ad3108e18a41de88e08f8b0bf428b86ff00c2109c51047a38cf642fc08d46ff85161bfc33d811b217e434c219843510f61b9237fc67b1066018446d851705fa0a2c37f809901220f7488c80f70aea19ec87b914d079e0b4c0158cc30cf632b449785bd0f464f0c3e247a380c24b442eb46ff8cf6453404c809117f224bc17e83dd11ee086437f934a8a2f0bf435a851685fb018454087a31f2e0f2404583bb145e285c5188a231422286c355873501e209ac37182fc8f471e8c0308a1e956f4c4407b908f1ea22ee455b85f50bde3334566d2c10f86143255bcbb901ee4c4433d842b10661bf23d1ca810f4511362c1858527964b0422682de90db0a2c33d886d02c92a6e2fd883492d70de41b6896a8f4701844b78a2f142e1e8c134826b211e2842540c7450bf6319a52dc41704b1291e0af855a94531c8454d4a25874a28868cd85d693e7289451785111451266e0b18153005523be05588ef05260a3456a40bf8d6602fa49bce1114420db450c48ef81562b9c1478b9091cb2394510837912e123961bd837f12d9071e0df81c68ae702fc111857325c122f64e6895d06de27221e9c0ab07a50d262c685950d820d22086c10d172d1d5621980710351020e2eb806180c21d54041886d8b7e4d42422d4050841110e22185a08e5b1f8445e453393ea0dcc52d432392c627bc1b789e2842f13dc27a81e70a66159205fc40f10d9020e05f8c690105043e1e783192639020e0878da100c2020c05f821725ca23b210bc0bf0106043c030872d02362114063821707b6086c9158323079e09bc8e2917c908b01849a683fd886a45f402783fc8d77280c2a589a885f70bec8f3410f821e020c05f86bb07ba046c5fc9177269a21ec3b388f700c21d549f481311ac619fa35dc083017e10d21d9c3cf07662112087c083017e043c03086bb0e922f9455b92e50905235e2aa89a8821f1d541d2810f010602fc33081071a1e3b4470e85a9006602b422e8ec71ea239b235dc3c9010602fc3aa83a50e861d540878661020e343c7688e1d0b5200cc22e8cd10cfe4f6473645df9772167c35d85de905f1594417855e9097212c79d84671b312176329903c8a7b362471782e31d490b2e6bb8ecb08ce3b12041c0a10a7a211c05f892f0226045402180610eaa198404882cb084a16f493b8afd0e5a2adc41988d70c8243dc2ca864d0262120c8a6871f04461bfc314810f02ca3b2c7368ed11c3a3b2476385a901050b2e030853d10ba194457e8115108e044c397864f012202fc497872d11ca108454091330595239605f842a90bb14f40488847017e24bc0898115008601843aa914d0cfe1c7c3a18223156e1bfc08783a51d963b1422784631d922e3c76746ff990215d493183cf0632266a29ed30100c214f432680bf0dfe16f449886408dff14f49a586530eaa40f439388f70a7a193432986ff10ba474460f8b530ef91bfe29e864d00c21cb4320864f0dfd1cb605f89308a7b01845ac80bf0eaa24bc5fc934b229a19fc3a18ab710664c0404880990a7a16142de872d0dfe23dc88c90f701ee15d41e782d31b1e00ac19a87c5271a2d0c46847c5989a188a37fc0610b7a1d540878955074a1bfc6bb80c3148d1cb60308755017e2fe49a5914d0cfe1d0c980853d0b7a10aa385cd7f1db611c477d46ff80c21d544aa906d211e46ca29ec8330c82330c656911916d114169f88d50817f17ec05f43859c4a3b6c6f58c9501d3389473a828d1d9502fe05f8da101d102fe07483c7017e018429e80e90dfe4d3411e83d913be013c2db86410b2a23b41a58675106645dc0458afd252619cc1c285050d811bfe11e83d900c216dc02181130dfe034c0f288ed0c822adc111834b0b2a2e1a37fc0610cea022c57e823d25260f64214804300c219cc2db884711da277c06f834b06b222ac282c8e50597159431140e98a7a02fc03085b701d202849a6889d059607c44768641106610341a585950e161b02165c061017e14f407480a122ee22749a68713215603d48db82390a5a16dc4768ab711c22b92074c53d017e018433986750b6e1d54083850501a6035411a81e503ee07c44768641156e20cc477861102622ebc57b802b02461bfc9a6889d068224dc19e86bf08420c6c16587c101d238a42288e2281d300cc58180e92016095c14790630e5a3ea473547c19a32114468a42cb9c4a345c7b78f0105963ae20d8c1b11a211cb66768dd125da376a37fc0bf0a0a034c29e8061156e) (ReplayFast.packedGroup 6 0x23ae40688ea8623163c1884bb7895e14e2597ced51bc6139c7624267965e099a5d8d0e51da918e68548638965f136c26b8ede8d632cbc35884df1e152ebe73c8f07052238a25c2cb851dc12eae47a8ed10d8e3b525d2c0ef26152e8e7708ebf1e1e05346f74ba1940a37fc4fb4b9f9b5a122a185cd6b061500ee01d8d50973b1df45ccd3eb13a52e4e06b92f0972332b487e809f0c71282e1be8a0a971f178c7684b879db63ae4780814d1bd52e1673782911c3d2da60a68e1a96cf113c7644309a40e019c90280f7061111f623e88fc969f16545a74b5f802641ba5a9c09f11492cfe38384f69677169c645840093b32bc44ec486f8bae22e4a0080cd0a090236046897a8d371a6c437466f891e19ba0e1c38703852ce657b8ccc964307c494b491585fe245257fc025113d053601f814c8fdb139c3f649138b2a244a57ccaf719bd216e42d8bec906f20dc5f64af7a6220052573c52f09d2161422580210b0e1302572c6370c6a009400a859e87a709a41e9460d89a62cfa0e0c233038111f6306847c95b74cec6c74ad589121b92569cdd11bbe0b8c6a240d7804a287494484b317f2035c1f98025143a005456984250092029c8f4917300ce31a40128a9895a7009450e8ad30ca24e143ac4ad38966035c0128a1d0cfe1d142158069014e011433bc759195e331446844b3804a28749448025143a035c213842909662b4c33b8673090a18441e48b1295a717bc2fd86730b6e009400a83a50116190455bc6110eb112ce0128a1d2512009421380d70cea12cc1f5820d20be10a450e8677995e1d62259c0250852109c06b8a1d0bde17ec33985b70cea009400a8759195e184433b84b310a60b2a54cd40111724fac4b7c491239a25bc4ca47678ece26ea3accb530eb23bbc22d8d7e84ff3f2c13f9320943b004482d452d82ce27ca06bc67b1532287404d8429004a035c0d2819f0a5a036a06bc02501ae285605c8730919f285442b88ce953319ec547c42912b9294670f8ee305d235e2527cba9001a043a50ec025143a28c60218ba1014d23964729102943b19ec91184270bea17ec0128015143a185c5188a250e9219f44b085d717724c2a518c67b2446287430b8429084e17ec3e18a310e920fac105850d0bad28c630b867b0bf6175c8cd85cd1a01287633d8429084e287433b889a943b3a8c6d148df91be119465248df9e72113c79e486d91be21b250ac3891b1d14b69c1852d141f1c7c33e43ab8756294c1ba8a8693db1d2485941b9817606e24f0cfbb0e3b1c7458d49d99dca3acc70f8aeb1bc9272e2378efa92630d9499d8c8085ab0b5449849c7964209341b0453f8a8214fc4d6c4e90acd2646015809717e525be28a8a9892bb25746c390e91afd25764ae8edb08e63bfa4aec46d08ce3b8a46fc8df08c611a479742d585aa0de41bf8a8e926327bc503837d12c523be6098e368edb15042f6876c91d31504274876c91bf3cf4794846f1e7523766dd8ed28f47212c3d1846b1b25142e295850a9143294445048db8ece27142a789ba91ab27f44f089ec90cf4854433486d9e8a3cb42328f3a827704ec111485b81560a4c56f483781560a345c447a390963cb2299c53313211e0e47489688ecf15442aa8aac8e6b15544de46fda6562582349cf570b3d03c64d680f1137114c62ca861b16c20d0228bc6430a150ff628b9050842f085c6ab84f68133346473c828f1c51023634984f68107159c29884f4804b02641fe809912620092030c6370e8634846448b66804b02645408025211e03dc988808d00c219ec5f288330dfa020c13a89d2810700940308083261610d40518ab682eb25bc517837d143d00960128099811a01842ff89d2804b1cd45fc817504d202ac1268a81004a2be43b380a304f609e49a682c302362ce4026831b0b5a0354296822501311d9e33d81750ece046c41981308ecf19ec0ba883322311cd60ba867b04d202ac39a80a3269a046c8bb88330ece0a2239ac833050505d6012933d02e91aae18e90ae8c53237c1a04025804a05d415582ad02362354012844d855a0aac42d43fd81424d3444e930107fa19ea012c025073605d2045c3dd0e862d1c33e4025889a022c84785ff011a01844e385fb0049022e226808a81332fe4030896f00c2020c98591a90a16126450f8a31135628ac2aa87828117423c04c89110115026604c844d870e05d208ec3dd023a0f5e2ba89de82eb023403089d2822f37148544099a11e028c045c08d00c2271c6348025811a01841d280250792022c4e7402580c202344ae89c902ea0f5c4eb83a50d560eec1e483c7139627644d386e30e6a089c0da8024811b0a2c04c82390c5211343d1811711de20dc2e9808d231a1c4c56d8d0a8e272ea411c86e90e260a1241bc6290f460a2c04c844d022e2be454080610f8a4aac49b47c5891a3872046c24d089a02641458849001e006400d808c8f47113404c82390c520a2c3d19015066e20da3d1c629125a4d3404c8239260214b411c937703511136314809904720a2c3d1886d05f61f1422691ff02fe46341988364889b0a2c3148099047220a487b865301ee44c48099263009a1132414c28310520a02436c09907120264314886d01ee42aa226c44d01bd21b63d1828b04d202ac04c82390c5245dc46647a38c520a2c3d190d28f8b42fc3e248478ca6)) (q (ReplayFast.packedGroup 6 0x244021857511ba227c032811502260d7c1ee8343012210f4012863f0e0e188a459c33506bd221e94d8373143104ee45988c9110e22d41bb8170826f04dc09d435f86be019402183c7117e2642506cbb927d5264650a80de92db140c21548bf86be227c1e48881804a18fa1afc8bf113e0244440806506be214c76289519d96010c8758b66928f176c452843a86bf22fc44f809111020d7c46ec065172a4b1c21e873086bf24840328115008642fc01289df0c7e2d4c1af833a917f227c04883a500ca010c08a83dd110200945ca89df258e10f41ac8a450e61047612683550239220603280430226251c49080d303a6045401283cd078218fc44088dd117e214c7688ecb1da6199c50648bf8fe222fc2ba48dd82ca0cb45c38b6b11b9220612688810aea163416f8308928f0e941ee8575049a09445cb81f709c21f8445fc8c9110e145445f492187ba214c5f648e39426237244fc06500862f02447ca3100c90fe67c683f915a2115c6ca486f977a2aa2407d26d0b2a2dca3ffc3092515186627a84f7168614bc91d43cb8c3235e41e58ede8c33186423784711b0d186678484731b05185630a8619077e256a354ce411526356233bcc5b09ed19a69c2880e897b14bc25e46659db638947808f931bd518e61488e7e8a8f149447144ff954639aa230cafb09e90c2e4ad88fc81db0f7435a859081af42a431f40658cee410c06b867700ca03b423084290616030c30b89d30db20e2c18493eb0a0a11b41508f0c8617035c33b842500ca4d2c95a80ed08c2012427f84090b0a0c2c8e0844889ff019404880d70cee109407684610d86012421486d907164a342f2875b0892185c184859913a600ac9f5815b177611b4282446181da09aa06bc46101da035c1354461a08619da06bc06501da19dc212842901ae11849a583d10c2e175c516850d173a1c9c2478b7f1445118603280ed0cee10941e8861714420c221e8c96d1d45019606b86770092109421480ed014e019c0318065208609ac946848b0eb60e6430b8b988617161420182dd0c2e3c12135c26b07a20c2c6c343d188da114c6be426b9afe3bbc2308efe80cb19dc02480a700c6019c0328a1d002a03b4212842901ae0f441359043039205945e2940122122b2c3f88509088e214c27483c70d764e82135c677084a10a406b80ed0092029c032806700c60f445af8a1d208609aa185c4551de909ae135910910dd09ae0e48015153249a4565919b0a120c2c22383a509d24e841e483c7111e248435d8e7d04d629721e8c5c108064ae4655897b27d644248e68b2b092a4e92076c677208603b21ccc947275e2542102c8b9092a4e72078c58d195a4462076c677084a035c2de80f12696024421480ed0db2012465f863d172216342cc8611223226440b28b0281e319dc02480a700c6019c21284290b7a03b406b8165266e32fc2458ba1173903b633b8425085216f40e4804901ae227c07680910c724a343348bb526964ad42f2927520b20e641c586c306d616f431f8cbf0c7a42a41e185990c221aa44c888e902b64afc1938acf07a212642a389b127160f8c3e687ff040a123c39f80f1144611ee1f68a9c840b081455a8a9f08f613fa1e8c92306d60c9c2a389b117924e2c59583d107c61f443e487a514ca123c3328a231476440453a4a6594ca081c53f81b5138118e61c592050b1232b431c476f88aa388a076c67701ae012444f8399084a10a42de928d143a029c031848b00ce2d7c6ee86c30c7e32fc1e6836b064e0cd407685478efa2baa076c9b12716138c2a387d10ede251c4a88a2d019a4ecc076489f81ae4bc433b84251726035c2de889f0bca10a41d2919b197e18f43088a2528024e745e5877c88bf35fc777845f1df52f2e5e4848f0bc62a825c9c677084a10a402480d7014e019c03192f10b7a0e948cd8b929793361422a8ef297274cdc2458a9895a33e346c94a0b8e22453a4f8c75b0c2d27669f38ee28cef25745c9895d07e619da484c3dd1211260e1bc836d130519de33b895c8db73b1470e8bb1165919de06b86770eb23fe431f89d90596030c36d49d98c7e1d641658caf1ff227648d986db93e2239436d88bc93e32bc43be846708c61c1c6c149d98786464a33bc6771726257233bca0b0ced203e40783408cef257419a867713e2035c1c58b2520da2762522cb530c7d276619390270d8611fc31f86f9013e0f0c38383cd176a454481984f713b23fe401d840121521f6c359882b1e0a26ec35380d11b1127c64ae83f3143a19dc1c580d712ba1d646578a43066a1d644ae86c30c7e3a8c37c832708fe276456889f1214e2b4a521ce59238119de33b8a0b87e625724f8cb2d1aa2119c712467792ba19dc06b863f074a0f7419a8b530e0e1afc27b897a8cef257406b83a507ba11f41d28a1d16be005433b802b00d2019c8cd886e8cef011450e8677085525ae9d5897a8f071e0c29948bd92d622f201dc041007525965218965141627c2521ca4514852f167698d771d963b447638c851c392dae5b582950fd92dae6f78f0f032a2daa3f6ce6b1cde376c3f68e7e94272cac9c5837909c525b68e0875a92d725ac509837312d92f0e660833a9783503c0534bbd933e144c55a4aeb9bd638947808eb909be2baa391c723013e23825ddcf0d1be238b41a28e7c9773199c150c2a11c59) (ReplayFast.packedGroup 6 0xdcc4698a9114aa05b48c28fc3136a07ec54542579a6217940c984231bf613b424b407d8c7e04842f885f7271e4124361807d06f2066c1b988d31a86056c0b7901b19fa341412b8d2305f234dc21184ed1a72122c69d8d3d271613ec3a3852514c50be6262880b065e349203ec63f024234c403e81931bf605b439a842309da43147998f411e8a13ec17c47359e921314797904b0d120cbc78d45e59a623d244d98f2e8b2f2a444958a6c89332b5484b40518932014424fcbab140d12664b180511956500424f84990a9b0f2416a449980a2256c50288c312c632aca00830b0c5e126224fc95b140a230c5038a71141218b424c86cb0336350a24cc4c51a62064c6fd816f203638f43928f2f0b72108c276878680a31b6402889630336230c24f938f0792372424c449f940a18bc31f8d1c893323c4191405180a21b620fdc4990a9901460288107030a3b2a028ca0512c617c42fb893f0c5e0144211849f18ca34ac0c981fa893f4e3c2f241fb91863cf46fb8ff924b6490403c816d0a721aec79d4051940a258c2fb842d0e6a1d4c9ac81fb0e4a4e3c24f80e12026004400980510c322ac224fc5971c7223bc0b7816d093d1d4e359841523ee319431f8f3c8e6b3ca479784e31ff24cdc453472d82de2a22356c70920c11aae3378aa08d5318b476945df9b5a229a2c5c6e9222515d67a892c1256915ce02890548a7f3f0c7a885070a12176c96045358e120a04372828303124f8225cc0f723a112ce3d1884b1e5110de6d6848487cf4bf41f38ebd15810d4e6238944868b25bc45c42f98e6a2ae20a3c843137504e64de851312b104760e388e0822b16dc2f8889081e31b1c1a240d790de0be446c40d39aaa1aa205ac0d105dd0246244909680cb07bc0f382228047035c0328427085240540788023016a024405f847f123102fe0f88534816b087c397821b17e248c424592b51e0a30145b1844f15fa2ff2048c065022a03c4447809100ca047406b80230be217dc2148043016a2e544ef843d0426034c6e4809f0f9e23c405f40d38ace188a05ac0f1111e0244032811d01ae17c42fb9015096610a402181bf14fa03542ba857303ee11f405a86150e6102d6069859f0972112c398402380ca045426280f101ae019480a8429008604e405a8023028d0c0e3e38e7c828f037c251929682731b0c5f88aef17120104611928717d102d6032888f0226024407880b501ae12cc214804310f200ac21e80d5016e17c42fb81391dba051c21b86b507161f3c824938f0c7e187a0a3c6b30f9e22fa09cc91b086e0e2c35540b581ae10a40328043049a481c0338211023a029c43c802b166e02d4181938e81e301940788115822a28c2078c0651462024406b84b301e20474214804312b623f4078894f0272051c39880b906130f1c06f4147874a214c72f41398aea264208ec2150226051a078c3d907ba0e9449040d780ca03c4447811523de03c436c833506a603c4361904301ae02ac5ab8c17068a2e2206bc0f1071610944478065022604540488025023a010c94690590272277c93880df258e10dc10980b70d66035c854861f0a7e20b420185de8273410c01286c3027216642c5863d08120f345dd84c50fc21ab209cc0d32086009453e80d502720f0493581f7079a13cc31f8f0506123e8a24fc0df280a138a1ebc6671e110d4e07886d9066a0ccc03280c704de03c41c58353111e045402183d7086f037c45589de87af010c35990a920b2037c05a80b711c10d4e078835306bf0ccc36c435380ca223c06984a300ca223c08a8113012204745908353018e09bc0e9802508fe1cb406a813717460f3431f830886a710ac063826f14fa10542cc8f5b12690c260fd8a0d10dd0b3e0f581e5044504ee3a986e4823b03c436c80650086019c0538113022a0474184906d016e163495e82de81e30b3c09d80f100ca223c089842500860f241e380250c7e410c93880df090e02dc1a9892513a50d4e31f93eb06a62ee4786835988a63bca1a9c63f145a3e8c09082a0859f04ec12680f107b20194447811501220d4c1f583c90e320b3c0328113084a410c08a8043233622041ac802b026e24c21acc025016e50042eb939d1f46239c0b8866723d50d4e07883d900ca223c08981150122010c1af82cf9f2e4812078c065111e044c09d8425059e03c4012904302ca0d4c4298ed11d963b1c73683d706b23b4a1ebc6671736280441084f916f10d6610e848709c50d4e8cd904302ca5002078c24d059e2484032888f0226045404880250276010c82180f110a64814184906d1da2387452180b70b1a17142d4802b10ee0b7c7ad8139026e3b4c1d38ec91d9a127c75840f180ca223c089813b084a09340488043059e24842ba9271090e466c821802501be02dc07885d711ce284c0b840f1804a16f4078863c859f04ec21283a52336019444781150122010c1eb83a507ba277c1ac8437074a0d4c19e8025066a0b3c1d2919b144a1a56317939c886f0f740128a4487af0e941ee80650226010c3e9857486bf09341aa83d686871c9c525413b8d2a019444f809106be1ffc90288b30226045401288b507b20f2421b834306720594464891d027523260328025087a22fe31f8730916b214c45a47ff822604541ef84370ffd22d60328ec503e2254234ac8b30d2a019444f811307ba))) (q (q (ReplayFast.packedGroup 6 0x77e32986750c1e184c2c886bf120d02a66878025002a17d42f781df0b3e07ec0548dbd17c907ee10081708153009400a859f0d06131470e8033048619cc33a849b0a5618a419d8eb11d9a07ec5aa812d1d8e02a45bb41df804a095c0b881df016e2194138d29109ed095e32685950bde17d476a8e1d0b66343c01280150cea03745ee816d07820cec82a83250e1a223473642419c3a343c5f681bb0052009400a87a701de19cc33a85b70c263b2c82b88b925da18a473683b72346174c29f827f2795080685b80b716aa4b120fdc16d16aa493c42241df804a158a0e8ce29053234620ddca9b005105461a081510d8106d600c801b03a201b20ccc48d0dfd05a680082930fd904e69a790608233347467a82e919c500ee7aa8a5109b600ec82586891c360a6468640d7865a01f66f18ec51daa30dc758407ba33615d2028c13b086500b609b832480530144014802d01ae01f416a8119027226841e4807b23b504e61bf8ad9158218b41e48ac482330b5419c811906fe066c56083c9158a18b469f829b19f901f606b802d0052014403e899f1342178c3178f4680fb415419c807c81af00a406b92f105a904664cf89a10d96178c73082991a81035e016805101ae267c0148b8f1341035e03e857320cd01f601682fb00a100b6014802d208616ec120407b933e18b44d1402d805a00a4028807d133e268403d89a30c5a035c3658d430532398a06bc02d00fa267c03d86a9134501ee014807d00a201ec06b854d1762265a06bc0290a9a13140288029005a01ec03e899f01ae13e428d88050fb618bc2f240d7823205b44ac814307860f244c589b107ce45bc06b411989ea0cec27b8557227d035e4c381b501a2075a03ec07d005a00a402880d706fe066c56081bb1589035e03e802d02423b4a03fd1e3158901f6028802900f60f2416a83c300a210b403e87c51ea23f2c197905480fb01443e28ccf0dc901ee1e485b921020b543e2402d861600a636c807d00f600b44cb807f0052268c4cf862d00a204e44ec89a30e6e18b444a85e110b6410c2118d0501ae4c944c58fd10782261c371881f12ee09f48e089950c8e06f49e68939044a03dc2b680d50231035e4d1862d0bc225642a981990e8e41249c786d70676035c29285470d5e49fa09cc99f0c5a050c09c81692036077a09cc5e1027225620efcd1d053238b20ccc98b1362282c9e640d787820eec0ef402d80fa4e3c262807f005201ec4d1899f0c5a178436180510bee17c42908807100a1dec3ed80d703f613d401686b309521b5c4ce87470402262c4ca93ab1fa100b627b84f5098a268c316819901c2404c0088013005a186422c83af000649bc0688daa8333216c682833b25ba06620fdc4c510b6410c682819903a6000c67782991bb106669c7904912b203440ef874703321b5a0efc98b17863f420ccc7190a8e473c6c340d7898a148440287db133e18b4028816d02b605bc4ac901b1a0a348c06b8d1d0532398c4d98e4482731cdc31680d10aaa077c3bf87811062213c8c1866c81af108c277848b165615547bc407f805201ec4d1899f0c5a18fc769407d805218fa03dc07d0052014403d837906e618fc03f86b320924e3c36b85970e8e2a3452a862d1f960cbc469407f86e60de4824938f11b21d1c292813880f741540cc807d005201ec03f84f901ae2ec455440d78d862ec455685190c5a20143ed85e480ff1b0c437807f0a262ae43168f4909b63cba03fcaad0c5a34c47a48f2f065e4ea43448f1a80f717dc03e8b10805301ec8fb86b500a200a47e883c9131500a68fb807b133e1c8401492d30a860f341e183c912b2261c4c581b50e7e09c2014c07b112a47dc3578edd0bee1ad4359861103f6265c014807f05da035c834801301c100a692d84bf005107ee03d889523ee1abc76e8611271e1be436184c5092e14842118803090a20ec59586a11e7d066631f807b80fa01448fb86b30d6a01ec1b9813994be144c531407b80fa47dc359886f0e421784028807b25a6150c1e683c3079226c446c873f25fa1f343cd81390286064c5618d330546137c17489bb147229da09cc13913760afc53b41398a2604e415f8a7880f747dc35986af00fa014403d905481af1c1c1fc83cd172a14da03fd0430812004c29b407b8c421be42fb85e1097e496c01489191dba184403f8d331a5a34a4693807b08b633dc8098ce480ff2464437819900fe25241e485df01ae191c54a41bb8c5a347203ec051037607ec26286c3024218fc03e84f90d66146436b88050e8e1f6c546837904ad07ee0dd904900a232e4534837303f64b4c2a1855d07860f244e08a7f151a26c499c930483f747dc35789270bee17c49c7886719723fe424b9043084610dc54f83ed02da492c03c89c1168a2aec21c854b1e6d06ee02881fb197206ec1bc8373079229520ddd0490bee07ec31791f70d5e32e417c88fd1ff2166424b9043084610dc0dd83ed86761c1c1e181e1a46a13ca0ddc16d249601e41e48b4503c206ec1f689b883c32a2c9c581e115050fb639f83ed03762a72350c6a70af21a8224bcb3f23ee1acc35785f10bee056c0b78707209213c4261876d25420fe217cc6f925a634c47a481931bf605bc487924b06723d04797807b1c7907ee26286c300a2048431f807d09f21acc28c86d7100a1d1c3ed825706f2) (ReplayFast.packedGroup 6 0x174c5d4824d0bea00ec32989611d220a0a01dc13d005203fc03981ad007610b40b3925a807700a407f85d3175206bc119904d10b61c4c09e924f00e609340d6807b0076466c29684b50232185a01dc13d005203fc2e98ba9035e08cc826885b0e26493c0398019001e09340d684b500f600ec3e191e90a5900ee3d38167065e0eac7aa84d70d960744925803a827b00a407f85d3175206bc10681ad1092444c09e85f7271e1ad42e9824d1f66058c467413d81fe00a42e98ba9035e08cc826885b0e2604f481d8169037703744ae41838f4e3d543658130827b03fc88988490052174c5d481af041a17d409e86530ba6093433a8b39111a1ae4897413d805203fc2e98ba9035e083488986531f662124119824d00f60462098c32f007504663e1808b11f103fe01481ad096a23ca03dc0a9005208ec0d7817d1fe606b425a884911e500a603d802913a602a648082fa80f701ec2db80a926a202a4014807b004a0c2c2f885b715fe046c44e81bb21fa274c09888f2815301ec01480a901fe04f482184b502323c147ec84f6827b02a407f807b005204f47fc842313a607ec9c78485073104663598118827b03fc03d842d04023d4435a8119a3ee18fa07fc30b00f502a603d80290bf617bc2eb930b13a6216c05488f3208642fc83384b50022077a054c5b70a6a046429f407b80f64054821895c80f702a403d80291e0a274c479813d271e17c42fd842d080a060c35a80ff023609ac1e881fb07324244104c48b0407040488941fb9c4a345c14c8eca81ff04c407f926315b504c6889813104a9060e0cc83d104d6418442481831eea473a09ec5f100e610843728f512122464c35a82d303f64b1203dc0a90be200a4101807b0279080e05486b30bee17c42fd80290846107420a8201049a313c29a85750a7e3f2c13f865704063a3434b83410e8e25749318adb0096238c33242038a6a14fc2fb85f10aea09fc32b8415083a108c35991f7230a412436b8747180e187c16b8adb02de08dc02b4201805204f647989d2815300a42eb930b0152256c4a7813d2086405480d85bb0022180c28f85d123ae112c6d1413d8152256c01489d32616175c47981690ba614d429f84a90402466c7eb92c1001e006428687190e421c9c48382df258a05b427587e301be04f2100c5d7082a301c39840a98052274c2eb85ef0152410c21188f323362b32054c42d005217d42f789d310b6175c20a87c30152405480d80111a02368c47287490cd102a6012802901521b9449488e51a024a4443640a98fe202a43e241fb82de2b6a054c887015225c20ddd38f049e184c08a41698b724202017c65d005d040e01280dc805f040c1864029805e240401440d789ea13dc2808df8805300bc0dd82fb280232ac014853f086a13b45d58967011b2c8c82a4029805e0bec0dd80291956500401280150fe2023406e867b01ae100c0b48be50c822584309914d12a905a61e48bab10a625040668d7681af00bc21a408d878e05b44298e6d1a1e387482a85931da100be0dd8029005e410c80d9015096a003c008808d02d217bc06b82012225035e4bd80d703bf33143ac4169805e12d480a9043037600a40b49087065a3f2a0b4c7f108fe0b2c591885301d60f244cb93a315d9035e06b8b7b16460cb4365816912cd023601481bb005e07ec2f7940110b6009445c901b002612d480a85bb20860054046820303be257433986750c262422101d0571d95077e12b81de83f7406c00790150b76410c0fd88590ba6444c29f811912b907ee25a904301ae1fc410181df90a60eec16d40d7a0aa035a0ccc5d30825060e7a88849085a006443240a986fe0dd44be402f837600a405481fb005e32ac4bd885b033217d42f7853f0d5a046430b818304fe08220c1c6170332090c35641198ca6009400a867503be22a2017c1fb015206ec0148025002a0464a00885b033217d42f7802f0ca6090412b827d04e2167c35e831d1d220cec105818302da05bc93c802b05a60f3c3a18b471b7a23ea138c6130c3a09aa12bc65310a61d24298820884834244120402f8bde17d4012801520c20a1400c806f22e63a442cf824105b2186c1e083bb076a08fc0174241804a0d143be420990a64f2c8fa411983f602a40dd80290bea17bc104824104ae080c29f82ff09562ce47aa86cb12ce066c08c42038fe23eec101885284af17d42f78241004a00540cc853f05fe12ac2cf8b3904870b5c1218fcb0d7e466c13e832f15b6108c02b42439252214a120c65307be009400a86171f66077c10c8692841300a42f785f503f602a40dd8025002a1ab4384819910a61d2486783c907d60eec104820b1eae25842cf824122a219f2120c6170c22183c3be91330aca1f040cd896283f702a40dd8029004a07ec655897b10b606642fa85ef0a7e1ab4329926304820bfc34d833b23464b1491a835b06ba4c841a082cf07aa1d245e142418ca63ecc106927905a907ee05481bb005200940fd940103320954889865324c6219412082ff0d3609c2120c0250ca6498c43285ef04030f9421641fb804a17d4100885312423f0c38486bf23361fc413f827d07aa108c0fd8237a52e2f0a100c025046d07ee00a816d02de08fc44540a9837600a45f68e1d1daa16cc12080a9195625ec3e286ad0ca6498c76a802516aa41546f184df132d)) (q (ReplayFast.packedGroup 6 0x3bf4712829b1d950fb604986ee82a305448e643e58ace0fb4626415187ca03fc72e86c71e0d020e2b2856718c61184041821702a1151607e905e8a830d1477d453f91ae28221bbc377138a15244df446188c2159a29ac94909222a521dac3b51df514ce2528b1c8a633f449e74417882e2e7a296c42f0dca046228fc0c50a11021e3b28007010d146e30086d883872bdc0e14101820245d2289cb591701144610a891484ab0e1c12a450f802a009446240838dd6020a1c8c5fd072110461f884108a171c9c51444b58d2e23a2258d22b13cd04ae266812a894b0944446449b89ba143a24bc025166112365a790ad0e9622ba190c437090e0c84180417382e6252220cc419076503161098219018905ae51b8975147905660b58159005511662a589aa8887008c21a4257855a0aac21a40bd84ae02f45644439833e026c3fd42efa1f20bba209c943092a28b21fec56b07f735ac7d943f98d7a36da1bbc55506ed0fb601081410962112a1f3c2150886121a1f2cf7b0d8e3dda1b7c4890dca0dba1f0c3011b5a1f9a1e8cdeb1e02345c7128e750b66064c38640f19bd63c047128efd01e239d21ddcef708a23c2a1dbc39918090dce0c98372876b34640858d82875f3e946c2437188fe0b2c1b883af165a0ed2165c2cb0e76391c2d28e42876b11d46e84271873a09c21d9c30109150ebe7708ee51c3e03c46f243ab9f72051a1c1c301087a121a051c0a306ff028401143799c5e39fc1478d1e86ef152c55f437582da25ea1b9c875010d0dc67048b2d1cdd0246048842e857f12241cc4147857e051a1b7c487090a04049f4436d86da43bc77d436da7de35e42318d7e829b33b46888d0d029a347a1a8c26901550cae7128efd053a345a18ec56b1f650c367148f07053a3462180c0fd1c690bfe035848a85f70cac48942f99a064372176c435219210b2062c0c50c850b7e36393de85b7129486342d599020da2165c73b0b6616a47b2427f8e3209fa15fc5450aa226fa151c00f161109fe39087270c5109f63cc903484e30e7c01142578c22168212ac3890045093e03285668487184458942418d2e150211bc3ab11a90806072916c83bf18cc35241d18d7a446a05dc0bb0ce1060e1bb8a4c82fb0b04014415d94c20dbc543414586ee0df4529413d804a005437e413191fe26bc4ab8377136d02f605e8222823300a42ff82c081af13d428180d6822b2af42cf851f0a15043e4a4894d0a22254a07fcc25127d03be46f8f2f13863ca2065c937253d02a61c183fb1fb501ee29989830f0501d62dc84088077115c77a402980ea00ec03d8029035a496c21a4075a64e00a201dc07b0db202a403d803b00ea2eac4eb4075802a00a40d6833900f6016401d80cb140e03bc03a8a6681df1b347d140cb8f4e04640b840a9805200ec07f81ac80eb01640d68119016e08e403a407b805203bc96d802900f602a406580ef0116016400a938f0fce184408a40ef819602a403d8029035a016401d80ef074244c400a810f1742188425a877d13aa24f44e781bd1399043e2db8ae081df00a402c90ab019600a40d6808b00b2413406e823310d605840d7917d02fa136421640cb8052032c0d684b50076060c0148059215600a495381ac819701ec01481ad00b2093c09e8119019608cc0b0815d1b72030c2fb84091b45032e03d85f7005206b402c813d023201ec1d0824f019603bc751861d232a19746e285d310ce043c52140ef805206b409e80590232032c0a28da281971d6c13540a98bf601ea045c20f043606ba03dc0cb0616032c054807b005241340128673002a03bc0bf8f8b076617bc04540ef805206b401d8af3004a01ec0548029035a12d401d9005046603744e98e0701dd032e01481ad0076032c07fcfe903022bca065c0a9005206b425a803b01963e2c06e81828197032c01481ad007603fc0988af2819702a401481ad096a00ec06581838c2e274a065c02901963e2c08140cb804a01ec0548029035a12d401d8af3200a060c1198617134e275c4e689c9127a0dc40658d76830700a40128131a59a4012054c029035a00ec054813d0262431c8468af2827b093c02c81ad22623fa402580b718f504c6014803b00b206b425a80a90232274c0c2860a81ff01ec01481ad096a00ec07f908d0c0616e409889d7139a27241b88d0082631e9c5288f550d96136c0b389fc815302a407f4119849e012c05b923118f60f8207fc03b15ea00a2054c025005206b402c9005041e08cc8c580a90bea17bc12786130cea19cc2cf852b07f902a60c091090f861434211889a80f700a40d6803b200e2bca02cc20d21a900ee054885b01fe00ec2fd85f700b201ec35a938f114a18fa03dc5d320c24e3c180819880b301ec014885b01fe174c01d8ba90bee06bc119824d00b21ad49c78351021d016603d8029209a216c07f85d30e262ea40d78233027a493c02c81ad096a063c08c81fb143e285c1b68ed31c3a343c76a90570b561b1208cc0ff0052413442d85d30e2600ec09e8ba90bee1b0c0d78233249e003c0d684b50f4e059c2048130807700a407f85d3175206bc119904d10b61c4c09e924f00e600640d684b50076256c81d811904fa466c16e86170a59046607f813d007605a42e9807b0052413442d871320762ea40d78233249e06b425a8183126e1b6a01dc02901fe) (q (ReplayFast.packedGroup 6 0xd5c141443b81ba05b48be808288733544671829d1b090b76042882718b909de30d82dc84af0d041ab881a824310e49c540df866a035e08d8257055a037c04f8bb507860f341ca839d070e0acc1b580a1004a0484216847f07a209dc06b897b082a10ea06bc4f709ea035c2274121813e2ed41e1921f079a4b1c5ca80c70516028401281070b72108c027840924e245dc9a683b30be612d44d883d105f64e2c2b183e308720eec3e5850d0a161e8431082f10b661f047388fe481bf046c12b85f30bf20c9c1ca82ad05660a2c012863f01be110c8bb847f01da074c1e792c70de2154c39840df804a18fc2f985f90142013c8bb934d07a2037c11a8f75078246d42b8823f16564f1c0c981211be1037e1e792c701be02dc378447b8c7a18442ef4439814200949ce8439091e11ea21dca3f08760b1c53b42fb804a08fc17d4563814226c42a1802527160f8c3e8878108724c1453a848f14fd11ee39f847a84ef0284012823f082a175a12bc2570666218a12bc333057a09dc7ba811b15ee0e545ca8563009e095a2b4c4e9081112669bc894705110bee5088a2314560bec3f58a1a81af035c27a849909ed158e95080d500562ffc05b87228933126438045558d621d9a110c2211381154e40e8ea28a9b00c4832454b87e201743a845298b56168c78744b18b9209ca24cc5010bb21a3c3604493a52a17a2246cd8d035508e60bd8c92814302849b98239066a2c021b3c36713a112062f8865f077d116684d8ac0889f1c14380852b16c1112e58282c288871bd48104073849a01cc015443b950a2a5455489bb147e403488240c18182112221ccfe713810f6e5528b491eca16ac7b143d586c20d942ed90ba878b47ac76943978b621d5a1b4c95f0926271a183cb291c5a168c71542fb88b228aa173cce905ce18c4674422d860e08b211fc691145908b699f843b091908862a58aba83cf152c5458a9d145608ac33741bb8ad20da41168944836b3b8c3928e2c83472814086c62b141103962548697115d01b60728167027a020c0d1806d244610e4041895c80db17bc1198015223a413c58b842d238a1034036810d18f601c45e9940512b9061e8048cec827b020c0dd410d801e004400984d90c3219e2072c13d0106005433d85ff0bf617d401183a5085a0f74086816d09ee13d4072818b0666061a072c16d09ee156427a83a507ba005489f83c12522079c0f785d700da13640728c911ff9039624c80e509122c3a086c335064e0ccc09e80830cf617ec2ff83a507ba008c21685f50bde005406e8057036a1afc086841d1862320c1ea802b079e071c16b86f0836b0cd427a84f7027a020c33d85fb0bfe0e941ee8023085a0bec33b823f18c61d0c1e181b509b22f4c240822085f703740418da2827b0f140418749072e0e5400a81a30bea008c33e842d0c9a04f417d8f72878b0f1c0418749072e0e54011867d085a2f4c927895c86d315a44c541bd88c63b8a0d1c0830cf5061e193929100ca043402b93d681cb0d0c1b48219030e19e426c40838106068c15b82b1059603241558077051618841b58395073a0c9c19a847f078a03b41ed86c70886289c543894b155e1cfc87f81bd01ca2a5c8ca8a4088870324939863e83b7153476d40c98346020c14582b70562032433081db09f20f6c1e286c70bd50fbe7c88e2a87cb0084256851687b738ac3928ee0878b3b943928e2e8193020c1ce81a30192192c04140c9a4e6020c0d18095056e0324215863f0e8a0d22064c08303460ac415b82cb098a02941458327066a13dc94885d701da22e40648d851aa22e9c6bc437181ba07b43fd4307964a09b499b86c11149068e18380830736068c1ce8335066610b412b847f07a223440b94307a4e6068c31f42ed878a112a0d1c0830bfe10d20a8d111098503b60768e1f1bca323475940ed8e4a154c7174083810605442fd80ed0046068c1f984391ff21d62076c08302a217ec00a86cf0da203b46e485b71ff24cdc1df8bf117fa113c60240ed8bf616dc3618529169e18ec900861101da0f6c0558bf1048a0fbc6118adf17b62ff426d85b100b626cc01a80b10fae1f6c3a6882b02460c949058be882a3020c1cf8442822b436c48283068107020c1f98023022a1c1c0d1843906d9020e04182ec822b18fc041c0830e0e125c1b640838106008c12183f30872063c12a88eb022a074c1e08371245605421b8c3f3204e11fc2aa8371156e2c4a0a8c1b918f90456041825511d60c9c41981150046090c1f98439002a026c04981c7033e0f3c1ed8d5311c2184c0dc84b1162600ac5218c9f07ca29bc385837702a10d265e9867e8487068c011411581060e5c011408381060e5c21a8243066a060433986750b6e00542068b17209e0454309860f11c1090e19a8083072e10d41c4842d0bde44741a48233035201c41218678869319d41e783491625020e21a86730cea17bc00a8335064e15ac2b18b97074a0f1c1ec8b1301ba18442168083206515ae21a8335162618444bd84f725221d622b1c5b704d24a8c2b180ab0229158e13480ab0c2616441ab81988aab2b4c23a8af088730694063826f0871154e3928b691ba1153626e8dea84bb38946bf8f011d963b9c2d980390d9609743c9878f0eca208c5858d170852317477e4547978e4ff2299cfcb12f5074629981d088c3) (ReplayFast.packedGroup 6 0x19340128869019111ee051861311fa4b9465f445f80c219fa22bc2331d75113e2de8c4a889b0cec962923487bf095419d43bfa2fa039431f42b3809a16ec15980e0870b0efc014432980864aea085c10b131909763838117004a020c1c2411786520ce41ef83290c6a018431b8497004a005408b8743051640a4241892f17f233445d591bb12f2473412e92f70ef90f7e1948337248218d40308025002a18dc08b8079092e0f7c32986511b4a0be497b845f07df47340f383e387de1b1c29e43df80c23032194c6370c6a1d0c0308025002a4d1c08b83df065240a4241867f19a212ac2578dcb089a0ccc8de850701e10ca6012806107be18d400a8637022e4d1c31a80610c6e00943a180152052120c33f8cd127a61cbc2268329237a03c413f834487bf101431b83df0ad20e1631a80610c6e009400a8117092e1d0c814848317560e1486e91cd08bd0f7e38384f282c3058432c43b78d6e23021d5d2031d750e367e584a50fe10e162c78ffb11322eda1b4c21906ca24121a8d09706c50b363148118807711bc01d41af86d20d440508f8f035e2fc45d9833917120cd451a82cc86d306bc5f88c1108ae170c5fe421f851624b41218836835f06bc1a8821f041e15b21a8c1f106a21cbc8959405076d06be1a8872f043e06bc051842509160eda0d7c1af07360e141b481af015609a410d872b12f60cdc8de850c870b05b444e80dc86d31c7c3959330835f48540d78351014a0f741ec8429014631648d688a118a106be10d820f035e0f741ec88a117d90d46397871f0cfe01843978a0e85f715f42bc829f16f90bc607b856c82e705cc36c426d8b8a41b20b9ca4704da08cc75683c1014220342148427073e4e3c90a848b244611fc1c2833b02e6244c016426d873e2c6a116c04f25750886050883c83cf250c2488a2283c3152450441318ae2039607280a302620ce40e3c3350b4104c61e68b95004a09b407280a302620f740e3853724120f7405083511309071e1e6802507ba473c59283df051203940519041217d04c609883cd172a1c1c012826d080a4a840cc90e701ca2d4c43f80a309e61404219416f81be0b0a098c0e506d104860468b2a81cb1c0c051811b038e0f240b7860103c20284450802504da16dc47e859907561c1c7fc816f0146180406f83cd164a4cdc0f080e502423b3c0f38220824304840b780a30c02037c1e680a1136207840638621135604c44da83e30f961e841788253057103960728cc883c316dc090802511fa16440b78601079a4cdc5da85e10c42028435f838d13624e745248649279a224a0b7c0a3004a11f40144121804a09b42db824d0ba6167c30885df10a209a40558d9f06821c1c01283c9079a0f0c0f0822d067a1ad435f83572102425c154827504f20cec0b788b722b6131405089b1004a048417d8237047d0bee7738ef91e021cf475c423781420094595938b06fa08da090c0251d96048417d422d8b6e174c126859f014608b430086cf005108b6843861104d202ac12685b7004a420411682ad067632b40b7849916ba00648e7878b00f240ca0f0c5d30b6e0cbc25281e08757009423d4369814610d21a5c0a30b410b260c9860c850702841ab8589019e0e948e78fec8483028c2194237a7161aac56041d1913a037a0e3c0a31139066630882c8826f093409b835b0fb200aa0a3c16d0675043e143858f0059033e390871907a60a0a04cc6870db901862ff85ef004a17ec31d86750ce600540e38147019210a404c806115ca1c1c2958985066a125c1e684f3209e0eac0874099804a051c06484230b6e19043088f27038e19cc66181990bf618ec00a85ef0c860d2c5f28b610852033c0e88079048226b411b8098848317ec1e3844e846f0ddc25485548133026477d41d19e4e009400a8f2b0a120e9410983c7066a09041bb83d10aca026604c80fe821f0ed40874147804a00a421485b7028e190430887592522188a0a3c025002a16dc2f786430052008c4f6809b012610a40e385fb0c7619d43398ae50e0e0f34295826709e21f540a382371d9d071e2f780250c7619d433985b7002a243432380290046024c04d89ed03a205fc0e386130c1e2154006823323a60da2323c389066a00940648423233610a406786730c76005448685ef0bf616dc3218641069618441ab8f27068a0f42283cf27004a0d1213fc27f0a0d0dee8e6835306f603fa321c60f0dcd18ee2ff80250c762acc2118427010600a231dc5fb0bfe0f741ec80250c7603241d2842920862c5c4968af28c770f6410d820f005224840d59223106e2bca318c5b916210a6e14d8c9482930a640a4462b8b6600cc14c8fda8c53488c33d461da5221c1c440461b832622c230cc861143917f615880de8bd702842b945e9890a1f9c212911c8bcb0f945c5444f96c210341d2444380b60a3c22142b38566113a2f1c0150026006c5ee8eba81db138407645db8576008a1ded011077a07e22e8c04503550d4606f835105791686161802880db0094036401f9c36007c73545979b1a05644bd4593831e008a2bac51b005115ce0118028811f028404780228ae3028489b8023023515b60508023023d15ae9c7848a8ac73a246398e8a8aa70f641ee8852869b0d348ab44f5856e090a247c2ab0485113e15482b50231110e0198b4085ff2d7417f82888507))))) (q (q (q (ReplayFast.packedGroup 6 0x3f2c26c81211a2e3bfc0718ee6824300940568085097203dc07c811301e609dc06b82ad0142128c09040e38b5e4c3a057c0f7010a03cc05740df804a03dc07c8113010a12e40798277015a035c75182d9058a03d410c820d01c602847128e2301be09a428882ad07623874063869d06ca3f2c38c84d905d60fac710879f08f21e9417b816a81bf022c089802501ee03e425c80f304ee032c06bc08b0b0a163430184810051032e06f82b8815f0b6418c8510815b021408980c7015a38947168e2b0cce03cc07b80f501960b1407c802502920bac15e879f13ba29ec4fc40ad815e03dc08980851d4602b45c68d1c815f16bc2d48f0c815b021425c858d02260834057816f015a016c06b8e7c815b02b4057416f8226041c0b7814925da39d20b7c033020e199c22e80f71d4605242298e72829312e42c6820d01af0bc448f8510815f03cc07b811301ea021406584b90b1a0b6407c820d076202bc02e805b1dd239ec21082f10a220e1c7e540cb8516325c86940af820e3f92056c1072775021608980f901ee083408388e7278e02bc0658fa301ae0bc4372858d0f6201740a48033053a02b404286670ebe1d3c5b28f5b1de9052605780d7041a0bc42c688e701f203cc71684530892388a06bc113278e239c0658fa3015e009408390d3060609142e480d71c5a385423286670b46179c3048b6f118e143c22e8821009e205c04b80311ba20cbc09a8e1b0d1a389a06bc1071205032e04580af02264f1c47380f901ee03cc1068215004a041c2c5830300b6035c21187b10196042c019828f010a1d7c3a78cbd1d360b9477a410b99f638b206bc113015e03e407980250e62032e04584490c2a00a2057c113278e239c07c80f3020e0a2c25180cb015e2dbc398846508c6111c7168df10f5e16d42978f0309a20524571817100b60ab473e40af819603cc2518113278e239c07c8219014200942118601015e1c64595850d03264e743178df08197022c089816e80e730ac03940af811603cc2518113278e239c07c820d01ae02840128b2b07d605c40cb8236815716cc04340998b5e1c32045c08b17da0ccc6118b89015e2d5c2d9808b17da0f741ec84df0156305c06587a90f261e4404c87791056302c91b8be90252482c90e8f950d86063c56f82b70749032e1378429125902ae5c480af16ae16cc01e80ab0522097c3c880991056302c58a923717d102be6118b89043e06bc28980af182e2c7c01c82df015502be0d78b1f04de02ac61185b308522b7c602805b0215022e137836b015e305c22d80cb0116069c5ab408b84de02bc60b842915be116c611836b01560f74198808b17d2066e365819b067e26020d3cc230d9602bc60b845b02860f7410d826f0852083c1b581a715be06440558981067e0cb45f4445b86d64852065c0ab04d210a415c808b0aa502be2f0845b17d2032c5ab9237181602ac14a85c918461b2434384d3015d032e1b580ab04d20f741ec81af06620aec28980ca88b702ac25b8c2284df02ac5f8826f08b62fb425f8aef163e2fa40d78b570926308a22dcbf10666116c2388b1e88b7031c25d426f88b6305c5f88b57007e12fc58f8aef04de48c45f4833317b6308c9118b0d17da16c4273922912e62b7a25fcbf108e3119c602445b982e06bc58f84bf183a01845f8847108b630445fe87070ed112fe5f881af08e62c7a065d21b0195124e27386e0806b016c01a85a70b92124a25dc1af04dd0dce01883728273174c09c44af8d920a7c62e44ab8322490a252c301090d0e5e01f84e7072d0e2626f81930062129208ac65307120452053c0a3014d053e030814e872f0e5c93743bf804a0efa253cf0f0d123afa16ec05d05b90dfe1bf86188943186406d44118562008a1fac4790c0e10421d1c35511990d6601892e285cf1b94889842e84db18041d142618b1e215c14341df825a11b477e412d87fe077c6ad8da919a613141738dc306b236442788261218a352c6e685ab025a36c42128ce700620b2436583331b3504b62d5812d04920fd47e084bb09f61ff43fc87f51ace33643bd8839067a3e542508ce70c4e0a9c136858086b3077c1968d5a85cf077c6ad93c504c3371c2348dbe83bf0d646df84691b8e077c6e1825b95ce13a420480110026203a0efcdcd04b6352c12983590c42077c2918c9105ce140440a425b84c236c46df84691b8e43141ac8ae7065e36446e185831b9a12bc26584bf09763f042198cd91ace1ff419e8067050e1e54145825a84c336fc2348dc706b2373427790c515ce370c19781f51b2204b4343842519ce00cc2658261094e148c2b042618b5e1ff43fa8795107212ac1304507847e00940f344bf89f213ec6e184ed097e161c58845018b5e0262278c6891b9912be12991de810f00f43d4921d010e1e4a1acc35908a63bf214cc299243912ae31993c8810348740038080894b04a434490a286b30d647b644a189964f220efc5ab0d0e134c25087fd0fea1e5441c81df102902663c8882b0f2600f4343865b0131106603086d885e30bc485d43e580260f9200ec01d0831125e2c78496876f16741db447b804a11ea24cc3ff0e610fee143858f049a160c1fd828086430944190438380860e0a20cc00f08310ff657b83fc892f161c5db43b78b1e0eda13ec27d0d15124633f80610cf90e8e1d186d88193) (ReplayFast.packedGroup 6 0xa8621986e5006d055e3008156852b001408f42918e4a3b1213fc7b31a5e37ca13ec27d08ce11cc747427d9ad211946b2408b81160dfa13bc08b074509be045885e805b022c016410f8116043a09bc08b026d0676045819c84db022c4c7425f811609fa12bc08b04ad093e045847c8493022c225424781160dc2122c08b05b5088e045824e80cb022c032421f81160b3a10dc08b1149083e04587008413022c4ef41d581162ba20dcc08b0dd104160458104835f022c2b741a78116470a0d2c08b099d0686045840e8337022c152419781160d020b7c08b044505ae051907e8177022c404852a801b0e84849831b01422db40b5816f0422488c033817f07261ad400a8b27001a1c745e1938f02c6068405d831c82df0e4c36c416b84da0e4c01441658b7e16f404182c282bb35ac87e415781160e120a4c40500ad02ee04580bb1705051604582330fdd050685e812380c23f82089c17f001903d63288490817b1d0c7de403782264fac01b80bd1e1a044c23681570a0902f6045811301ea00dc0918ee127d60a2c0118165009216f40cf81a5014210243fd850508aa11ac7798baf089e155c05e41238226059414580f5004602841ff8082806f00dc07a828b004605ac089818f0246055c282815d170a0b2c5d781d508e900de0b58113024605140ab850502ba2e140b78037029205041718e090e0e065c0cd414182d6044c09181570a0a05745c282cb02de00dc20087df0f2a1c1c0cb8141102a38240cdc5c9160e2cea0cbc6c7028105be23982a082d7044c0ab850502d62ebc23593ea82d703d4145811302ae14140a28149004602840a086c702d64fac0b782e30e0e11542278e2282df104c5408a2e82d7044c0ab82a10a0a11b49f5415d8246137c0a04157811603d4021828b0046028408984a102c9052673282911c290516045811301ea0514021828b0046059405081b901b505160458113051603d401181650246050426f80a10372063c2828037028a05241938ebf10e23f7a0a4c113028a38ac282828b01ea008c091814109be063c786815d0291051609181130a0a00dc14580f50046050426f818f0d8e16940ab82a102ba051470d920b0252489a0aec113064e05920abc08b0282048c0898505006e0a2c07a8023031e059426f80a103720c9c63e83a71fbe386c1488e6a8293311475f414585220ba427f4141822638bc31c8f0e824703d4145811302ca090c17e8dee824319ec1cc41138516410c1998339065a01f614580f50046063c5b5807c81ef022c3fd40f5a1a603dc07a829f052639ea07bd0d319fe346c14a80f586664c52079c4c90e49038e5ae8fc3212d032e32891c1041102c61549080815b028c2128082810b0ccc0898575010a092c0268097042a08641968141015a00142e080a1081212b42eb40ad809a03cc1848219065a02b480a82a906c2001405086010b9a397a056c11302fa02b408980f7086102b6196824b009a025c07a811301f203dc0798219041a1a641ea827b158e108421740858496013404b815726c5001608380f701f2044c042824b009a025c05680cb066600146159096800b041c07b80f902260214125804d012e02b4065833301e60864106831b07aa128c1458219020e03dc07c8113010a092c0268097015a032c19980af06361a7419e8215000a038c0588d1b0b8e344a071cefd0b8e3b9a058c10701623c3c6f78ee91d7e00c4940805d268502c605080250b8e3bac7638eed1bce199c0c886c91349001605783330162181407182490af63ad475f8eb9000a3432071c12301c6347468b8d131a3e34342948b9b07e22b72071c1211dfe3b9c7658f011bd614a407141239e1a3c3c2538def1dd23afc294928107e23102090c1210a5216947884121800a3bac7638de70cce06445a84005800a3b4c7888df101c70644364854c800b199c2f392e3104200c43d68df3000a3782058cbd7024602c2065c08b015e0ccc0918219041a085441485110a4e2d74145858d0b8a0ce419680b1828202c468e8d1b1a2e344c68f8d0d1a0e14a430483f11736092456e40b181623bf477f8ee71d963ae47808ea91d3a14a430483f115ba12ba058c0b107b6032c09080e31bca11946f841219e22119477240e38062038c27383a909563ac2071cec51dae1b2416e40cb9e1e37bc75f83a91dc102c67ad93c501963bcc6f78ee91d4202c401882470a95032e06586671f120f5c7698f111be23bac27288ca8197038c06584531d91038e7888df11dd616941ac40cb8a52179c5a8882103221d3c6f48b651bcd02be1549014815b02b4042824b009a025c08980a106661a6495780e1051602bc27e80cb0846038c0908145029239cc68a819b1d6d051677690631cfe051476141498292345c75c819b1ce905262298eeb1d8239f423c8145867e09f2090cd0f1d963b4c7588e6d1daa3b1c7648e7104921a242e585ab07e9038e026824b01f2083493890c1067207dc39483bc8197044c042804d255e038405785f3019610b206fc0df028a265a06fc15d1331032e04283330496013404b80f5022603e405084210196320c06bc08d08fe265a065c339010902be04585fd058102b619680858116044c07c80f701e6009404284b904ee02b406b80cb01be009407b80f90226021425c80f304ee02b406b828b01ea041c28882ad015e)) (q (ReplayFast.packedGroup 6 0x220409b808281e7220421d4091885e02445ae408d827e0cea037c123222500ce03780330bfe444c3408122806700cc157828b0d0207a40798de302d63874046803d025d05ae019828b0d0207a4079816a80671a04019857283d30aa416e418b855e008a0b5ce1d165e0a42097cd0f08463b1c9a68ecb0c4a1d7c3b0874f0f1e3f6c2bb8c7508ee0e62079c681006603cc0b5802881e70abc154803300de1a0412686010bf217fc145812f0416084c0f4818b049203cc029842300564dfc12f859505ae0ff2079c0f30a0610b20f4d34d040a3b2a019c6810ba6063c5d4828b05520abc6878e1d1daa00cc2d98fdb0f261d943ee89b31d8a108c3128ec681e7387476680f31d89079e3a08888825b11b409641e1a366454400c86ed03d200da0ecc19919c212120eac46908a23bd20d2c35321f6079a08fc085023d060e0f08a0282d328242a789fa82bb07ac07b40d58e06095a05dc3cd0c7d005e00b8518800b16e47c280050852042c9a684230b724acc93892c7016e0efc05d850b0a1902ee2dc800524e24b1c214810b22ee035482185f3096a4acc1549299009e0ccc28d83bf269a082411e80b70142009406380bb0aca027c1e18c890c3e0fe42eb889314924e7431781fd1da6060c17c40bb8b72001493892c70852042c8bb80d5208617cc25a92b305524a6402783330a36094c9a68209047a08945ca80a1004a0bdc063815d09e6130c05d87330bae224c9ce862f21f5057619c80d582160efc027800508524d34104823d044a4acc05b82f708460354276815d0a1218040e880a102d2239c2eb41698a0e08dc0b8415d866a00a206ac10b000a10a495980b7239e009417b80d50052093c0ae8849071605a20aec0a1004a0f442838b2b04f2138a06ac10b009e0014214934d041208f495980b7239e4b1c9389177004a108c2dc85f303a2081c25a833b051a035414490fd063e057206ac33b23362f0c1a1913f013e083c27940058852042c9a69177004a0bdc1e6823502da3dd40d2863f023e0014283808507a209340ea911301aa0e1c18d833a82170bdc214804f045a03740f881eb03b200a48218f6701ee1a041e8839901fe141c03093c706060a3c08541d981ba07dc2dc83c103d607c40ec82a9055a0cec7c2804f09e603dc1ad923483b317fc14580dd03ee07c40e982f70852108c35883991a2e37ac0ec837285ef0bdc00a8423009e08b45ee84a485ef108c214939901f2047c0f5927085e709ec3af428d8c7e0a34598427b8f2e1eb461791a6824717fc01481230e320bcc4f0880d0ba6194c43e8025002a17d404d827a85e717fc2b942cb8b4e126a08bc199022e113a13dc8570e3a2b6c2cf82d721b509e680593c683871fc413d838c837f0dac07582f302ea019617688f500c9041678886c91e19019616582ed05ee0dac17983c105fa0aec13c82c30386009400a809d037e01940c5919b082a009408240658586027415d827904f6070c0128015066216b4184835b068210848dd8bd301fa5014032836c868315140128015058602740df8105820a009433d9151239a1df2198c35d06130dd41ef42fd85960bb417b836b05e60bf41968309054e2fe41b143199f9610842ec835086132c8c4d042fd86d60bcc17b816d066214ca0c1c90b06fa060a17cc98914e50bde1b580eb11420bce176836b10690bc6705896906fa27d2176c5ff05950bae298832284b33fec17585f70be20962175c4350866100c52d42e98ca2053c1d642e59dc61c3c76c42df9c5e347c2218e7e85bb488c014412b8d0e04aa16dc47b21f905fe11d817f071d0a762d2829d010d0b66363803d0f5231543c8857d10562fda142c3fb006d081e0e882b8820b07ac08241f584ba2f920b7c16f0f9107be78882e51d4907a61e9828483c7009400a896083930bcc1a38d6a819f033c01b41bd9246081a0b7c9230eb9059e0b38b3d1c3d059e020803d1bc905960b28eff037a3c220b2c1651db611a476f416588ca272a09bc16d24b5037e030824e80e305bc012844f00e20ca41b640718c2200940b7844f01061904589883302ca00542158167039207d40f7855f0a5e037c011809b0fca06ac21f807081bf07d40128a5903de10ac03480830db20ca42df914d014a02742ed83c1067641745d280df1f8640ac09b41c98ace059e3088be5089e2c4c21581c902ce05bc0b2856518c631b40f1938d01c5078e0348025002a10fc39641c98c22156441790dd082a0bb20b3c44f0392059c63141c9804a113c3088b13010605bc32085bf0bb505be2278611162610d20b2c611004a19443298673088a05bc297844f0c82020c2df81c902ca14b20e4c673004a020c32786530ca21c9c0c4c42b26be038c82885da82df18443288f5b089e0db2060c611004a005431b870708be1944327867312c211149c280c105f24c841db935300320d240e44139843e0f3a05fc06118d1025e1b48fb30271012e09a804b01424e7c05f81e303d2035404b818902dd0b3e2d38400851b03948be427d806e488c1458023046600dc167801506d609f40f2842703420b6c074802107060e646d085fb06f509f616c80d381a60a3413e856285b7026c0498d8d0fc90b662148036859f0a2c05082cb80460dac01442a5801e00641f640638466028400a821900c603f42464145830208cc0a285d12009) (q (ReplayFast.packedGroup 6 0x65471981d3013610340d481ad008e004c02b81c1064e013c7eb84e109ee27ec0a680f186f206c400f83a92011015e04d840d035a08cc0d48013008e156c88e8011032a38cc0fb83c10292015c20383cd034206740ad828704c203c42c68fce833b4474935819c834344747ec8061089e20cc33c8754833b185c4f9419581420054152418d81ee115a0bfc43f0abd05be32986f282c32efc094833f05e5040e159867b217e16fc0b08103009a094c33f87430e66009433d92bb0c424534063801517ba2f941f08001034a48840dd416182060acc01280c704a6410c199867b229a19fc310886501ba45f4399940502c206ec0d28000820719341598103079a228c33d416b83de38ba09dc13b16b5018e0318058819717fc0654035852e00d20adc21304ed04d62c18134808f0ccc023415986660b72058c5bb0161009e01383e4803b006c00e414b8b3a125a076d02701d904fe0f5826c827b00c4164413b975a0e4209ac58f082d04be05081d10749049e0e2841f095214ec21f815909e50496051825882270a5408d41098d662042061c0c30cf1000e001820481e72f741c140f183924fa2074cd7d19c636146bd8d89087216945a68faf16c903961b78036818316f431f80a3023604c47c240a9879a06fc31f408f8b4e03ca023c263008e00a203cd24100f102060d7833a80e706744cd40138026003c1cd83870319019e30886410c7a1c0c060405f8fe201cc8f4400d8032003c409808f254a0682004c6e527b2122a001caa71b6a12b41d940019e0200346f580031db600240008d17032630dc09d400180be0a2c01180a1031e00240018edb000238942d9800d1bd6137c23a81d30279017e0018edb001a37ac000869f1c4900260018edb000238940068deb09be1c940068deb1d96000471284df0d96166c75c825100063b6c8918d17025e0a2c074802300ce2034108817f022628cc3ed882b0d421be45e140038002017c040800308521182001c00d1bd60004712803d00be3b2c0ca85b30d96183477c833b061e137c60187a9015248743c687930f22002409381250f3a1de441587bb00061a843518381069a08ac8ab857f0d0a0cf43e687d1089a1ed40de8e9d069e0bd41684081801a37ac02f8ecb032a1b2c0008e250b6600f426f8c031a2e07ec02580810c560a640548efd0f261e440938125046200143bc882b1afe000c350810902de455a02fc00d1bd60004712805f05161ea43c9877901ca345c7ca812902750396000800d00be10a415580f080bf04ec0008e250b6600346f584df0252017c3bb87790f2220fc3d4881524162c543618efd085200142dc8f6f0c160184840405f801a37ac0008e2509be3e5458c85931a2d012e0c984df053900060068deb00960ccc765832d000200a2025c00d1bd60ccc765819500be3b6c61b804a80bf017c61f8e7480bf00346f583331d96137c0728d1700be00fc76d84291dfa1b84025405f801a37ac199805f1d9503960068deb06663b2c018805f8ee2012e1968eb8801b0ce4072800d00be012c7128efd0b523c04363832f1d72482c420883b0f2a208c61a8c5d1a2e109477340e580963b6c712800d0e4a017e145832b04861182025cbc700963bec26b8f008097017c77c84c52482096c3f985870bda09ac0f9804b01b9017e2658f00801b003477c805f0992131c0728eda80bf003477c8e25066a3b2c78086870b661b2c02f86a31a2e20fc21487dd14663b6a072d24b1df5017e2d986cb242218aa006ce2500be3bec0068eff066a3b2c78084d70d961bec35088410f2a18ac68b846f08523b6a006c05f001a04d403c83cd027e020c05080a302360394994400d801a04fe2768630801b018402f8efb1c4a3b6c26a813f0e4a0a2c0fd802311d6003481d413f9c4a03a4392405f827e052c0ad8f011c4a3b2c00a92411db601045e385b70e4a017c2a3916b01d21a0c3be85d31159056e9208082829702840518f8f023504fe19a8f011c4a3b2c0a58edb0852345c211813f05c1052e275813507fe12644ae84bd00961ee209fc05d1dcd04be230812f1bd504de09b82ce82770c9c75c41378d8e3352097ce251db62f6477e400180020dac11440019a2e06440008e751d7204a414582a91dfa04bc36683810f6e1eec3d6882505f60c52097c0011cea0aa40978efd1a2e06440188eb902520cf466984c502961dd43b086df1dce2d740008e7500623ae40948191098a052c3ba87610dbe3b9c40188230ee61eb436682fb0a3a0c5c27c83a7199d04be77e8eb902520b2c76d40019d7204a4145833f0002345c018819100b609ec4c940019d7209a41b5828b025e0aec7128429067e04a40a18edb21b21e343c987970f5a1de418a857d04e6076c0ca8000825f0ad477e85e106d609a415d82c11d720cfc145812f032a1b341c087b70f7a1e5c3bc8001096104be1538e7505623b2c75c82b51dfa0a2c19f814303b60654366842507023b9c83d87b681e71fdc8c082ce80f303cc4408083066e16f422780150c7e01e441980610a7204bc09b80ad0276434c0c183b5127d04de097863f00c2090c219412f9102005404185bd089e20cc03c85390c7e018466180f300a604bc1bb813708663c9c28f80a51502150209bc881002a020c2de844f00f22f9492d8cc3066e014c8de815b01c70f841fe80e2825f) (ReplayFast.packedGroup 6 0x121c21b832101fa245a001ccd32086045c214867b0146170400090430666015412586d9084a369c00140958092330c12e80288107221422c407981de02e4680403ba57600ea028c7c3012d00ce2e985ff17520bb4019404980f20f340248051198501260568079079a2f9404185bd03c620cc0128641066601242ff839d070e02ec04a80c901a1025604a80ad004a005402482ff237a035a05dc0ad0092020c0128079079a16f4320886508820e7422785ff0002473430e83bb0d8e033c78340958106025402480ad00f20f3405d80250bfe000419985bd17ca330c57c82ab10f60fba064c0e70ef902ee2de8cc3212102565d680ac80f301241ca808301760ccc05685bd009217fc497807907d2025404e8cc3004a005408e407980920e1c05680490556020c05d80790bfe24bc227802501ba16f400a8cc317ca0324069843301da2d72069c405189a13a40718432819302ec41980830b7a330c056804900f217fc497802501ba10242b3800f01da0a2205dc083066602b42de804904ba1d0c204800f013a0fa42488141272502b6000808300360ccc0cc85bd002a01241cc863f164a338432181d90202122421180ad01aa0af2035c399082a0762028c5bd0105012600080df009202ec06d8083003603fc3288bf9079a053c8a68079089e17a433c836f074a086447b40498106014402480d901b6032407283cd006e01ac227836e80a3032406d80d9010616f406985690aba113c419803722320142072c0830036013c0f6824702b600da064c0d90036020c064886501160a82064c0db010616f4064804900ce0f3401b836f00d5032606d83cd010602ec06d801b0b7a0ccc00a8079089e330c06480e5017e0fba073c3e3239902ee05d80da81cb04041d540db810616f400d806701b60e64072818481b7036400d80830b7a019c06e83330cc2036c38d86510192141c07f8707006e0784372885d01ce03a206dcbf900ce453410d8cc313d20ddc2b28d8308aa3bc206cc0db01b2020c668887b089e122403540eda1b6085410681f911c101ae00d8083089e16f4199850701fe330c21c806b0edd036e06c8cd101b5039e22a846b1d560b8c72840db8046020c2de88331986045206cc01b0106066415f406b81060b8c2de800100ce115474d400994860a04035800881a7427c041403b80760fda031c00101460e6421380d300c62a3a069c01501ae23f2031c06301460e6421380150046025407940638852018c041895d014600541cc809b00c6024c21380a506d603c44ad83e704de03f406d40638146024c2138399002a018c06c80a3014a06141cc84272382084421480ed01a6039c34c8239047629aa073c0a30732109c00a84290bee257406b863c81a7028c21480ed014a061404d8399084e4704108801506020ecc09a871b0caa034c2fb813281a73a1486380d280c7028c05281850126026c1cc84272382084400a842902be1f94073806300420c445cf83830b6e09f407640db8136036a078c0a30732109c21482710126005407380ed01b303641c140ed9a023f64259403b80760b92073c15f02e5035e2c285950c2210da068c5070001033e23584511b0a087477940838036020a060d1db0db2281a040c28b12b6033a00dc01b0146009406084348037006c01280a303a2093a00dc881013e028c00d81570e42086a00dc5711102039c09880d70146001401283c3079a027c38c8721048a0b6c2e783c90142006c19c80d080370ae4144801b05460202073c881013e086a06bc025061622043818881013e16dc0e18131014225ea068c0a1025e035a05ac4290db100be01783cd02d200bc1e38a0901da00bc0788a810a8600bc07680151412060c4f7893f01e2034408580e713ee02d409389fe816b150c0178109016a258a085c93f22da274a068c543005e03b4504818301e203fc174810901a2258a084c16d005903c650281a3030a24fc084871101e1042693d89ee81e303c41e089ea81e327bc39c893f13de281438a87c90f7e19244ed8645030a274c883914881db060c0b4802f0a860f1c0128a050142258c46181c513de08bc068812513ee19bc4e940d1940e03b4189402f805e14fa05ac515140d00be4d485430d7615444fd802f016a1bac46180d10c6e000403380ff029636b48c840d18dd63f7205ac185000100be1e480a112c6089c0128a0513de274c88280d10c5e19bc3e687d10f9627dc3da87810f4202d416280f10366073c0eb89eb02860b1c4ed809f005e09a40848a0701da13ca084c6eb0e82042429289ff05d605e44f140f18142258c7dc80ed140e04c40f340ed895214544ff407d85160a1202bc42d000a10ca023c037093d00b60508015046606540098e3308ae011c052802d208605641998b21065a422c270807d13f500b602380a501420054119819500260f3422b83c7078238cc02b821902f6067c0c08221087a0cec3b5810f005a13cc13f830517ca27ec1b3827d02e1015e0508015002608cc0ca818c808f028400a8233032a004c22b8e33223a06b4377839b016e0fec0d6839b014200540098233032a115c37780b701720c9c19981a902f6156c20683cd03a6063c3588047021600dc503878509e6100c02b88ed17ca054202bc037060e015c363816b05bd015e6f78e2b1d7e3e8c0ff4047829a03c407640138466)))) (q (q (ReplayFast.packedGroup 6 0x2ea032c01b0ae20ccc361802f01460e2c193833500ca001423f8167085a3d441bc81b1250e007a032c01b005e0e2c01b8f510481015e00d80490002028c03a402f805e019402b8025140a15c406389ef1352282439f8a39078627aa02bc6f90a7e015c032c001014600940324057814226c402b82c5004a28142b880c700360dac37c89ef13a60434177884c80af0004051802500ae01960388ff680af1be42b880c700360dac05089b113de26a442687d10f0241d40ee89eb036606dc50186f711c100d6333812c803700d40518571003601fc02b939924e210b200dc05700f6028420a897b0bd6028c16184c500ae105403d801b00f217ac14580a1004a108c03580650d2a06d2035c01b1cbd015e03d801b00f201ac02b834b0846397a02bc5710146015a03fc235003617ac00080a3004a044c8da823e80f717ac0518601058617ac300835e80f30004051823d0792011c03ad34d22ee044c0d3850680e303e427140598036016202dc021017900d600d80a306660ce4196807f00ea006c03c80a3023601c41e48339065a01fc03d804d079a02840838083208622ec8758091006e016c01a4083803601e403883c906720cb4042807f8146046c1999015015e0014145807e80f7006c051811b00e20ccc03c8339065a01ec809828b011202bc002807f80fe023402d8df11d82234c61b8ee280b7023405185ab010637946ed805b19d9020e05181070106344473781611d650226051811b00f6404c19986f90112378c7688ed31daa343c75885a3071102261e48085814219ac450407b86660f2405085bb04ca170472f86d510a501e603880a302364d341e6804d06660cb404f8fcb06c202bc87588a7212e0902038c0a30236006c038833300f20214051934d02720e9c10f8339065a024c8bb8107049601ec04a828b04ca022404b83f911062062044cdf11a3a3b0478888d3025230649a08088812f0e9c00080a1004a14a436c85cd0f563e24333862d1bde3f14787409581464d3482180950172025c34e8896812f0004050802512ca2394333862d1bde3c3c77082f1214d0256051934d0142009450280950d3a239450381050c5a0bc204ac0a1064501ee051934d014200940838911006e0d8403d9043117a279445d862d0069024e0518001202a02bc002828b011a024c2d8809500b6119468e409588ca39f202dc10700b6020c4ec8ae28127028c0838eb31a2239bc6f2812918324d045df408d9e223b94041c465000101e619980790ae20ce4196800500ff378c7628ed501463ac41d48d0e80f3028c19c832d00eb378c76a8eb11a1e328c76840718036028c11e811f0ae101ae00080a1004a020c5954065814205d202cc02100b100ce2da861a804f019404d82330002009c01280150a0e1944033842704720eca013c033004a0054013806580ca019a013c15f0126009a019c067006602940af8a9b01d6009421484271636000482f837b00d501962ff8022806700cc54d80eb112601c401288b9019a01946bb4071804a22e402192891ece0ca45ee80b302de0f3433c8a4900fe0d14100406b8042009403c92891a0100ce019818b00cd00ce119815f035600cc03340698852019a028c32d00a1019e010867a80c30084166405f804246ba02ac0110032029a023c63f0043008400080250092018405f8096804300843288f2700c219fc3a1844f085500aea029288804f2c6c0a240218042012401483f3004e0184012801517f215cc80e8da1008e00a403485dd0dca293c8364027804201840248743083200a41f98069069219fc66880470e12211a010c06100920154212802108321c1c12e826700d5008602a809d00c2009400a804900e20084013893300be019c01580c480cf018402481030575017e02a809d004a017c0ae80dc80bf01845f2802100ce012401387f11266015405288a100bd019e012801500921d2424185bf0575017e024807100aa1094558402b998616fc0234027906601c402a809d084a01a401284210cf2083410c80f70eb10086419807100aa0274212806900c201245fc80210842122433c897f01fa2b6a010c04900aa0a9c09d806117f224bc5f28071013a029401280150042009c2f2802b0ca609d45ea831d05a60c940a383ce80571054419842500d201240c4897f12da0c643c4802b065e085a015c0490055008620a804900aa0a9c09d806117f224bc4198be500e20274052842500d2009400a8021031225fc4b68c2b0632017c2608789039a44cc015c13f015203242838eca80432fe44978025002a194c033896d004200ac59a808c8043008407d84c1044622da033c517190e498c819405580c2009400a8049086a4b9c03380750836107405a8bf90586040c669805503ea0254013832d018a0ff40cd40b5809201840be4075a5ce0184024817d00ce012484b8679091208645ae8bf916e20b0a023c2bb008d01ae5d58aaa80b316f4024819900d60e6499b81d90fce108c21280590db20812029c39f00a602d40d6405380a61b64214811100e9033e1cf86d90852492c0d640bba30a01fa05cccf301720ccc76940359e1a347473e80351dc502e6786829f1a3902b67168f111e1a0b646f8407f80fe268a037c5d300de180a001c4290666028c00180010db2025e5d591cc8007170402a824b00061fa46698425090a) (ReplayFast.packedGroup 6 0x492c2dc800108da00146718d4504d600c40c9825b1b0213340088d510b5e3624043860d01320a2c36190811ac10046007924b1a8a018c671803108460ccc6bd8d7702563622004c009000211a422980a91de100260038008801b003400780011756013a004cd8308d20002003c46d0001000e0048d1d002a3b8c00184251dd5000e0048d1d002a3b8c2148f0d1e221b1c00185c7002213142768f030d0e13ec00b8519000e4a744004011801e3c4400080111e12135c00e8aa88023002468e80151dc610a478685c71e221b1c0098e2d000600447698c3b007202546c340159e22004c71680410012347400184db003239f400a8ed3048613d41458f0d0b9204da00ac00f003239f426d80131c5a010400480151a39006626d800f002638b400180091a3a123c0168724802b023c00c40098012004e19c800280230cd40014009801201dc0e380028013004400185b9218a0004784846b03aa02a46c340038012000c0088d1c8013004c1998f111c5a000c68e8df10012012c78640099be2000c68e8193001e00247848df100263c4459485b900063474018870d1cfa137c43986c3019e183478184e9132d00260078df100263c4459485b90006347427280ab0e1a00041458e7d210202041c580088027000c68e801100263bac211800f00023b4c78686cd000606b46f88d1d03221b6400f84951349004e6f880031a3a3b4c02e80131c5a2ca424e4013801e004c786840b000606b46f88d1d1da60644000801505160a4c73e80b116564704101856a802b000c68e805d1be217543b188051da6064478884df0d961482009cdf100063474769819100620a7c5998f10800737c40098023004e3c3400a84251dd6171c0148ed30042000c7164029802637c401180270516104405640159be2004c77184dd0029009e15b82b508523b4c71680291dc5004e00780631be2009c77184dd002606d400980a506660302009c0a5004e063c6f88033002600dc01d83331c5900ee77184dd0da63b0480b842a8067003c0318ed31be2009c77184dd007e3c341e28b4b059e1b343ed8f111056482c1968ec0805b018c1e24029801e0a6c00c4027801e10a47868df1014a109400080031dd638b42e380211da6014c78880ad0d8e00dc12a800908b1008601e86cd187500660318f0c802b37c401f8023051600547698c951c5a0a9c15a8e7d011e3c3200ac02305160ffc20881b48027003c03140119dc6004471680131be20064019801523b100667168f931e21005601981d3005d004e039895c80233b8c4ae8499009a01d2007c00f004e0084135400f8026034402f80010076410c0098b75001e004400c80e12036160c5fc802900aa00549af867720a2024c29784e080530ccc02f904300ae0462007c03b00260ccc014938508921634030800f0666017c0108050801f017c2c280e1001e410c1998061005a015e217832d00ad00ee0138021002627c2014c0130eb5009e01480270052017c04580ae805300ec02f802880af0c647a84027804e00ba027c6d900c9012601d81ac808b02440098506805b0084314402b80b20002012c00100b2008431f83cd005e3f641b6401d892a0092009c05b002601a4328802b00422572009c01d008a06b4009804f00d9004e00e8045223a417c0248021003a011488e86790026159c01783ca802738c4009802d02fe015a027c01d008a4474024905e803b019c00e85ff00420eb402783a500de01b44b5406f8bfe00841d6801d009e0e949d5897b0bfe00841d68423009e00741d2905f019603f43288405011a0c6c3e1809a809f00840bb401d8bea17fc01083ad0ca2007401185ff00de0462024c42300cd011607a87490e861c5c328801d008a057c1e78153013a058c19780a1010a030c1dc4045866a194400e8021235e011402480f50e921c641d680010cf617d4211806f02aa417c793821901fa23dc429809700f649c482b4049804246bc328801d02320b9c091867a808b0114053403b8092003401781f702c900360028333005e07dc0f881eb00760034212800100ce020404f8088807700ec01781eb009e020c9d88071057a01242198b5d00024244051403b80ce00ec03f8000807700bc0f281eb006e06e401b804f00f201c404180b306aa01f200dc01b007500ae00d802a815f006c944407380364a9a00ac01500e502a600d822c8147006c09040a1802a072a04fc01b0bc5027600a899a8137005416a4097802a165a04ac01b22d5024e00d85348123006c209408d802a0eca044c0150705021600a83008107006c07b408180360e6203fc01b030901ee00d88b880f3006c432407580364aea038c01b1ecd01ae00d929080cb006c8d64057802a31ea017c01b01b9009600d8948803f006c49d4015802a006e00d823500ad006e00d80a303a2006c050807900ca0ccc1d2802f0ae2012400080a300d61be404f83c3239e007c1ab820f004a33cc234830c804b00944ad9113216e41ca00fc01b066a0c9c051803706f2007c002868903620e5c0c3406b80ea1594035807080eb01e41e7802500ca1d2c00d80a1074a15c405189e90dee02dc9a680751b2e4df40cb407580ca00bc2b8801b014600943938283176a02045eb4071803601240b2406b8142006c03c806506660e9401785710092028c0028cf30cc60c341bb88db0df6)) (q (ReplayFast.packedGroup 2 0x42009c00b009201cc005401180d6006a005c02500150016002800c801318bc004400f804a0f34017800b800e2572004c00f1551001e003802b0005001e00786210012004400680130b46001c6c483af000209ac01a825b1b02132c0058aa91af613bc2128d45027a338a009c1df0023003c004862100c6) (q (ReplayFast.packedGroup 1 0x11400780470016000c262800514ae0032002c0070016000c2628ad700d61382001c00b00d6002c00180730012001427b4007800e002c01280130086) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32224 : (runProg 6 (evenMask 217) (s32224,get4 s32224 0) p32224).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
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
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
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
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h38 h44 h48 h86 h88 h90 h94 h100 h102 h104 h108 h112 h122
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32224 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3725,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u15 Z732 15),Z5300,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1736 u36 36),(R (R Z6372 u24 24) u88 88),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u100 Z2693 100),Z7133,(R u100 Z2693 100),(R u100 Z2693 100)⟩⟩,⟨⟨Z162,Z4042,Z162,Z162⟩,⟨Z964,(R (R Z5703 u48 48) u112 112),Z964,Z964⟩,⟨Z2016,Z6578,Z2016,Z2016⟩,⟨(R (R Z2911 u88 88) u104 104),(R Z7331 u122 122),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z344 79),Z4510,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1168,Z6016,Z1168,Z1168⟩,⟨Z2229,Z6767,Z2229,Z2229⟩,⟨(R u94 Z3213 94),(R (R (R (R Z7551 u24 24) u88 88) u104 104) u122 122),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u79 Z545 79),Z4989,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1418 u26 26),Z6164,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u49 Z2524 49),(R (R Z6953 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3456,(R Z7852 u122 122),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3793,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u79 Z755 79),(R Z5371 u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1817,(R (R Z6396 u24 24) u88 88),Z1817,Z1817⟩,⟨Z2753,(R (R Z7206 u24 24) u88 88),Z2753,Z2753⟩⟩,⟨⟨(R u100 Z185 100),Z4140,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R Z995 u24 24),(R (R Z5833 u48 48) u112 112),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2104,Z6608,Z2104,Z2104⟩,⟨(R Z2988 u26 26),(R (R Z7408 u24 24) u88 88),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R Z4694 u48 48) u112 112),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u90 Z1271 90),(R (R Z6047 u24 24) u88 88),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R (R u44 (R Z2268 u36 36) 44) u48 48),Z6809,(R (R u44 (R Z2268 u36 36) 44) u48 48),(R (R u44 (R Z2268 u36 36) 44) u48 48)⟩,⟨(R u127 Z3253 127),(R Z7596 u122 122),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z602,(R (R Z5052 u48 48) u112 112),Z602,Z602⟩,⟨Z1439,Z6202,Z1439,Z1439⟩,⟨Z2541,Z6993,Z2541,Z2541⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3849,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z811,Z5492,Z811,Z811⟩,⟨Z1913,Z6438,Z1913,Z1913⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z7250 u104 104),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z238 65),Z4234,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1021 u88 88),(R (R Z5869 u48 48) u112 112),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2134,Z6663,Z2134,Z2134⟩,⟨Z3068,(R (R Z7499 u24 24) u88 88),Z3068,Z3068⟩⟩,⟨⟨Z455,Z4782,Z455,Z455⟩,⟨Z1344,Z6090,Z1344,Z1344⟩,⟨Z2347,(R Z6882 u122 122),Z2347,Z2347⟩,⟨(R u127 Z3291 127),Z7676,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z5187 u48 48) u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u94 (R u90 Z1532 90) 94),(R (R Z6240 u24 24) u88 88),(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,⟨(R u113 Z2577 113),(R Z7020 u104 104),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3927,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z889 u26 26),Z5636,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u38 Z1934 38),(R Z6492 u122 122),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2859,(R Z7291 u122 122),Z2859,Z2859⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R Z4306 u86 86),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1075,(R (R Z5976 u24 24) u88 88),Z1075,Z1075⟩,⟨Z2153,Z6716,Z2153,Z2153⟩,⟨(R u63 Z3127 63),(R (R Z7528 u24 24) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z498,Z4926,Z498,Z498⟩,⟨Z1388,Z6131,Z1388,Z1388⟩,⟨(R (R Z2396 u102 102) u112 112),(R (R Z6918 u24 24) u88 88),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨Z3352,Z7764,Z3352,Z3352⟩⟩,⟨⟨(R Z697 u30 30),Z5240,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1606,Z6303,Z1606,Z1606⟩,⟨Z2647,(R (R Z7082 u24 24) u88 88),Z2647,Z2647⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3735,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z742 79),(R (R Z5309 u48 48) u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1763 u102 102),(R (R (R Z6376 u24 24) u88 88) u104 104),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2707 49),(R (R Z7174 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z166 u36 36),Z4056,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z969,(R (R Z5739 u48 48) u112 112),Z969,Z969⟩,⟨(R Z2027 u104 104),Z6587,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2921 49),(R Z7355 u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z354,(R (R Z4540 u48 48) u112 112),Z354,Z354⟩,⟨(R Z1179 u88 88),Z6023,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2237 u108 108),(R Z6786 u104 104),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3224 u122 122),(R (R Z7562 u24 24) u88 88),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R u79 Z556 79),Z5000,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u90 Z1423 90),(R (R Z6178 u24 24) u88 88),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u113 Z2528 113),(R (R (R Z6958 u24 24) u88 88) u122 122),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3800,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u15 Z760 15),(R (R (R Z5404 u48 48) u86 86) u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u100 Z1860 100),Z6404,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u38 Z2763 38),(R (R Z7211 u24 24) u88 88),(R u38 Z2763 38),(R u38 Z2763 38)⟩⟩,⟨⟨Z194,(R (R Z4174 u48 48) u112 112),Z194,Z194⟩,⟨Z1000,(R (R Z5847 u48 48) u112 112),Z1000,Z1000⟩,⟨Z2110,Z6619,Z2110,Z2110⟩,⟨Z3018,(R Z7416 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4712 u48 48) u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1316 90),Z6056,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2317,Z6821,Z2317,Z2317⟩,⟨(R u127 Z3258 127),(R Z7645 u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z613 u108 108),(R (R Z5069 u48 48) u112 112),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1464,Z6211,Z1464,Z1464⟩,⟨(R u49 Z2545 49),Z6998,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3873,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5504 u48 48) u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1920 u102 102),Z6456,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z2815 63),Z7257,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z261,Z4246,Z261,Z261⟩,⟨Z1027,Z5887,Z1027,Z1027⟩,⟨(R u44 Z2138 44),(R Z6670 u122 122),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z3086,(R (R Z7504 u24 24) u88 88),Z3086,Z3086⟩⟩,⟨⟨(R Z482 u26 26),(R (R Z4885 u48 48) u112 112),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1361,(R Z6098 u122 122),Z1361,Z1361⟩,⟨(R u38 Z2356 38),Z6893,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3299 127),(R Z7687 u122 122),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z5195 u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u94 (R u90 Z1539 90) 94),Z6256,(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,⟨(R u49 Z2598 49),Z7032,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3974,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z917,(R (R Z5647 u48 48) u112 112),Z917,Z917⟩,⟨(R u38 Z1938 38),Z6547,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨Z2873,Z7295,Z2873,Z2873⟩⟩,⟨⟨(R u15 Z314 15),Z4422,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1095,Z5984,Z1095,Z1095⟩,⟨Z2167,Z6729,Z2167,Z2167⟩,⟨(R u127 Z3152 127),(R (R Z7536 u24 24) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u90 Z502 90),Z4936,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1393,Z6136,Z1393,Z1393⟩,⟨Z2401,Z6930,Z2401,Z2401⟩,⟨Z3392,Z7774,Z3392,Z3392⟩⟩,⟨⟨Z708,Z5246,Z708,Z708⟩,⟨(R (R Z1630 u24 24) u30 30),(R (R Z6350 u24 24) u88 88),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R Z2671 u36 36),(R (R Z7087 u24 24) u88 88),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3741,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z746 79),(R (R (R Z5323 u48 48) u86 86) u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1788 u36 36),(R (R Z6386 u24 24) u88 88),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2732 113),Z7185,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u100 Z174 100),Z4074,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z974,(R (R Z5749 u48 48) u112 112),Z974,Z974⟩,⟨(R u38 Z2034 38),Z6594,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u113 Z2953 113),(R Z7394 u122 122),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z378 u24 24),(R (R Z4634 u48 48) u112 112),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1247,Z6031,Z1247,Z1247⟩,⟨(R u44 Z2245 44),(R (R Z6796 u24 24) u88 88),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u63 Z3238 63),(R (R (R Z7566 u24 24) u88 88) u122 122),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z579,Z5011,Z579,Z579⟩,⟨Z1429,Z6186,Z1429,Z1429⟩,⟨(R u113 Z2532 113),Z6968,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3829,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u15 Z766 15),(R (R (R Z5414 u48 48) u86 86) u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R u100 Z1868 100) u108 108),Z6415,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u38 Z2772 38),Z7218,(R u38 Z2772 38),(R u38 Z2772 38)⟩⟩,⟨⟨(R u1 Z213 1),Z4184,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1010,(R (R Z5853 u48 48) u112 112),Z1010,Z1010⟩,⟨Z2116,(R Z6628 u122 122),Z2116,Z2116⟩,⟨(R u127 Z3049 127),(R (R Z7489 u24 24) u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4720 u48 48) u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 Z1322 90),Z6068,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2327,Z6827,Z2327,Z2327⟩,⟨(R u127 Z3263 127),(R Z7651 u122 122),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z617 u108 108),Z5125,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u94 Z1478 94),Z6222,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u49 Z2549 49),Z7006,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3561⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3880,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5596,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1926 38),(R Z6466 u104 104),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u127 Z2840 127),Z7268,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u38 Z267 38),(R Z4266 u86 86),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1049,Z5959,Z1049,Z1049⟩,⟨Z2145,Z6695,Z2145,Z2145⟩,⟨Z3115,(R (R Z7509 u24 24) u88 88),Z3115,Z3115⟩⟩,⟨⟨Z486,(R (R Z4898 u48 48) u112 112),Z486,Z486⟩,⟨Z1369,Z6104,Z1369,Z1369⟩,⟨(R u38 Z2366 38),(R (R Z6903 u24 24) u88 88),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3319,(R Z7741 u104 104),Z3319,Z3319⟩⟩,⟨⟨Z669,(R Z5201 u86 86),Z669,Z669⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6280,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2623 113),(R (R Z7039 u24 24) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3998,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z926,(R (R Z5659 u48 48) u112 112),Z926,Z926⟩,⟨(R u38 Z1942 38),Z6558,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R Z2884 u24 24),(R (R Z7311 u24 24) u88 88),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4454 u48 48) u112 112),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1102 u24 24) u30 30),Z5996,(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨(R (R Z2183 u108 108) u122 122),Z6748,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R u127 Z3163 127),(R (R Z7542 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z507,(R Z4950 u86 86),Z507,Z507⟩,⟨Z1401,(R Z6144 u104 104),Z1401,Z1401⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6943,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3399,Z7806,Z3399,Z3399⟩⟩,⟨⟨(R u94 Z714 94),Z5265,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6362 u24 24) u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u100 Z2681 100),(R (R Z7093 u24 24) u88 88),(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3767,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z751 79),(R Z5350 u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u100 Z1798 100),(R (R Z6391 u24 24) u88 88),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2743 113),Z7199,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u100 Z180 100),Z4116,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z984,(R (R Z5824 u48 48) u112 112),Z984,Z984⟩,⟨Z2083,(R Z6600 u122 122),Z2083,Z2083⟩,⟨(R Z2961 u122 122),(R (R Z7402 u24 24) u88 88),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4658 u48 48) u112 112),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u90 Z1262 90),Z6040,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R (R u44 (R Z2263 u36 36) 44) u48 48),(R (R Z6802 u24 24) u88 88),(R (R u44 (R Z2263 u36 36) 44) u48 48),(R (R u44 (R Z2263 u36 36) 44) u48 48)⟩,⟨(R u127 Z3249 127),Z7572,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u44 Z583 44),Z5040,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u90 Z1433 90),Z6196,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u113 Z2536 113),Z6978,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3842,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u79 Z789 79),(R (R Z5460 u48 48) u112 112),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u38 Z1873 38),Z6420,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R Z2800 u102 102),(R Z7231 u104 104),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u65 Z227 65),Z4210,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1017 u88 88),(R (R Z5859 u48 48) u112 112),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2128,Z6658,Z2128,Z2128⟩,⟨(R u127 Z3057 127),(R (R (R Z7494 u24 24) u88 88) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4747 u48 48) u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u94 (R u90 Z1331 90) 94),(R Z6076 u104 104),(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨Z2342,Z6854,Z2342,Z2342⟩,⟨(R u63 Z3268 63),Z7665,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z5168 u48 48) u112 112),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1499,(R Z6230 u122 122),Z1499,Z1499⟩,⟨(R u113 Z2570 113),Z7012,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3582⟩⟩,⟨⟨⟨Z88,Z3886,Z88,Z88⟩,⟨(R Z885 u26 26),Z5606,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u38 Z1930 38),Z6482,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u127 Z2849 127),(R Z7276 u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4294 u86 86),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1070 u86 86),Z5964,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u44 Z2149 44),(R Z6706 u122 122),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R (R Z3121 u108 108) u122 122),(R (R Z7523 u24 24) u88 88),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨Z492,(R (R Z4917 u48 48) u112 112),Z492,Z492⟩,⟨Z1377,(R (R Z6116 u24 24) u88 88),Z1377,Z1377⟩,⟨Z2381,(R Z6910 u104 104),Z2381,Z2381⟩,⟨Z3325,(R Z7747 u122 122),Z3325,Z3325⟩⟩,⟨⟨Z693,(R Z5207 u86 86),Z693,Z693⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6292 u122 122),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2634 113),Z7051,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3633⟩⟩,⟨⟨⟨Z146,Z4026,Z146,Z146⟩,⟨Z951,(R (R Z5694 u48 48) u112 112),Z951,Z951⟩,⟨Z1978,Z6570,Z1978,Z1978⟩,⟨(R Z2907 u88 88),(R (R Z7316 u24 24) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u79 Z335 79),Z4470,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1151 u24 24),Z6007,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2189,(R Z6757 u104 104),Z2189,Z2189⟩,⟨Z3177,(R (R (R Z7546 u24 24) u88 88) u104 104),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z531 15),Z4979,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1411,Z6156,Z1411,Z1411⟩,⟨(R u49 Z2511 49),(R (R Z6949 u24 24) u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3418,(R Z7828 u104 104),Z3418,Z3418⟩⟩,⟨⟨Z719,Z5289,Z719,Z719⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6367 u24 24) u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u100 Z2689 100),Z7112,(R u100 Z2689 100),(R u100 Z2689 100)⟩,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3726,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u15 Z734 15),(R (R Z5303 u48 48) u112 112),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u100 Z1752 100),(R (R (R Z6373 u24 24) u88 88) u104 104),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2695,Z7135,Z2695,Z2695⟩⟩,⟨⟨(R Z163 u36 36),Z4046,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z965,(R (R Z5728 u48 48) u112 112),Z965,Z965⟩,⟨Z2022,Z6579,Z2022,Z2022⟩,⟨Z2912,Z7340,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z346 79),Z4522,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1174,Z6018,Z1174,Z1174⟩,⟨Z2230,Z6776,Z2230,Z2230⟩,⟨(R u94 Z3218 94),(R (R Z7555 u24 24) u88 88),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u79 Z550 79),Z4990,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1420 u26 26),(R Z6168 u122 122),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R u113 Z2525 113),(R (R Z6955 u24 24) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3794,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u79 Z757 79),(R (R (R Z5393 u48 48) u86 86) u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u100 Z1847 100),(R (R (R Z6398 u24 24) u88 88) u122 122),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2755,(R (R Z7207 u24 24) u88 88),Z2755,Z2755⟩⟩,⟨⟨(R u100 Z186 100),Z4142,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R Z996 u24 24),(R (R Z5834 u48 48) u112 112),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨Z2105,Z6614,Z2105,Z2105⟩,⟨(R Z2989 u26 26),(R (R Z7409 u24 24) u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z406,(R (R Z4696 u48 48) u112 112),Z406,Z406⟩,⟨Z1274,(R (R Z6048 u24 24) u88 88),Z1274,Z1274⟩,⟨Z2295,Z6812,Z2295,Z2295⟩,⟨(R u127 Z3254 127),(R Z7604 u122 122),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z605,(R (R Z5053 u48 48) u112 112),Z605,Z605⟩,⟨Z1440,Z6203,Z1440,Z1440⟩,⟨(R u49 Z2542 49),(R Z6994 u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3861,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z5495 u48 48) u112 112),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1917,Z6442,Z1917,Z1917⟩,⟨(R (R Z2805 u86 86) u102 102),Z7254,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4238 u48 48) u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1022 u88 88),(R (R Z5870 u48 48) u112 112),(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨Z2135,Z6666,Z2135,Z2135⟩,⟨Z3071,(R (R (R Z7500 u24 24) u88 88) u122 122),Z3071,Z3071⟩⟩,⟨⟨Z459,(R (R (R Z4795 u48 48) u86 86) u112 112),Z459,Z459⟩,⟨Z1349,Z6091,Z1349,Z1349⟩,⟨Z2348,(R Z6883 u122 122),Z2348,Z2348⟩,⟨(R u127 Z3292 127),(R Z7677 u122 122),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z5188 u48 48) u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u94 (R u90 Z1533 90) 94),Z6244,(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨(R Z2593 u122 122),Z7024,(R Z2593 u122 122),(R Z2593 u122 122)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3931,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u90 Z904 90),(R (R Z5639 u48 48) u112 112),(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R u38 Z1935 38),Z6535,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2860,(R Z7292 u122 122),Z2860,Z2860⟩⟩,⟨⟨Z300,(R Z4310 u86 86),Z300,Z300⟩,⟨Z1082,Z5978,Z1082,Z1082⟩,⟨Z2154,(R (R Z6717 u24 24) u88 88),Z2154,Z2154⟩,⟨(R u63 Z3128 63),(R (R Z7529 u24 24) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u90 Z499 90),(R (R Z4933 u48 48) u112 112),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1389,Z6132,Z1389,Z1389⟩,⟨(R Z2397 u112 112),Z6922,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨Z3355,Z7766,Z3355,Z3355⟩⟩,⟨⟨Z702,(R (R Z5243 u48 48) u112 112),Z702,Z702⟩,⟨(R (R Z1627 u24 24) u30 30),Z6318,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨Z2665,(R (R Z7083 u24 24) u88 88),Z2665,Z2665⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3737,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u79 Z743 79),Z5310,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1765,(R (R Z6378 u24 24) u88 88),Z1765,Z1765⟩,⟨(R u49 Z2719 49),Z7176,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z167 u36 36),(R Z4058 u86 86),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z970,(R (R Z5743 u48 48) u112 112),Z970,Z970⟩,⟨(R Z2028 u104 104),Z6588,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u49 Z2930 49),Z7360,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z366,Z4548,Z366,Z366⟩,⟨(R Z1180 u88 88),(R Z6026 u122 122),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2238 u108 108),Z6791,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3232 63),(R (R (R Z7563 u24 24) u88 88) u122 122),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z5008 u48 48) u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u90 Z1424 90),(R (R Z6180 u24 24) u88 88),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u113 Z2529 113),Z6959,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3823,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u15 Z761 15),(R (R (R Z5408 u48 48) u86 86) u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u108 108),Z6411,(R (R (R u100 Z1865 100) u104 104) u108 108),(R (R (R u100 Z1865 100) u104 104) u108 108)⟩,⟨(R u38 Z2767 38),(R (R Z7212 u24 24) u88 88),(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4176 u48 48) u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1004,(R (R Z5848 u48 48) u112 112),Z1004,Z1004⟩,⟨Z2112,Z6622,Z2112,Z2112⟩,⟨(R u63 Z3025 63),Z7464,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4714 u48 48) u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 Z1317 90),Z6063,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2318,(R Z6822 u104 104),Z2318,Z2318⟩,⟨(R u127 Z3259 127),Z7646,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z614 u108 108),(R (R (R Z5084 u48 48) u86 86) u112 112),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1465,Z6212,Z1465,Z1465⟩,⟨(R u49 Z2546 49),Z6999,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3874,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z5505 u48 48) u112 112),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1922 u102 102),Z6458,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2826 63),(R Z7258 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u38 Z262 38),Z4248,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1031,Z5947,Z1031,Z1031⟩,⟨(R u44 Z2139 44),(R Z6672 u122 122),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u44 Z3087 44),(R (R (R Z7505 u24 24) u88 88) u104 104),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R Z483 u26 26),Z4887,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1364,(R Z6100 u122 122),Z1364,Z1364⟩,⟨(R u38 Z2357 38),Z6898,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R Z3316 u112 112),Z7733,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u79 Z658 79),(R Z5196 u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u94 Z1542 94),Z6260,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u49 Z2610 49),Z7034,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3978,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z922,(R (R Z5648 u48 48) u112 112),Z922,Z922⟩,⟨(R u38 Z1939 38),Z6548,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z2880,(R (R Z7307 u24 24) u88 88),Z2880,Z2880⟩⟩,⟨⟨(R u15 Z315 15),Z4426,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R (R Z1097 u24 24) u30 30),Z5991,(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨Z2169,Z6731,Z2169,Z2169⟩,⟨(R u127 Z3153 127),(R (R Z7537 u24 24) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z503,(R Z4939 u86 86),Z503,Z503⟩,⟨Z1394,Z6138,Z1394,Z1394⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6932 u24 24) u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3393,Z7783,Z3393,Z3393⟩⟩,⟨⟨(R u94 Z711 94),(R (R Z5254 u48 48) u112 112),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R Z1657 u88 88),(R (R Z6352 u24 24) u88 88),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R Z2672 u36 36),(R (R (R Z7088 u24 24) u88 88) u104 104),(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3756,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z747 79),(R Z5341 u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1789 u36 36),(R (R Z6387 u24 24) u88 88),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2733 113),Z7186,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u100 Z176 100),Z4080,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z978,Z5750,Z978,Z978⟩,⟨Z2040,Z6595,Z2040,Z2040⟩,⟨(R u113 Z2955 113),(R (R Z7398 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z380,(R (R Z4636 u48 48) u112 112),Z380,Z380⟩,⟨Z1248,Z6032,Z1248,Z1248⟩,⟨(R u44 Z2246 44),(R (R Z6797 u24 24) u88 88),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u63 Z3244 63),Z7568,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u44 Z580 44),Z5030,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1430,Z6188,Z1430,Z1430⟩,⟨(R u113 Z2533 113),Z6972,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3830,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u79 Z785 79),Z5436,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u108 108),Z6416,(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R (R u100 Z1869 100) u104 104) u108 108)⟩,⟨(R u38 Z2773 38),Z7221,(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4190 u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1011,Z5855,Z1011,Z1011⟩,⟨Z2119,(R Z6632 u104 104),Z2119,Z2119⟩,⟨(R u127 Z3050 127),(R (R Z7491 u24 24) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4732,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u94 (R u90 Z1325 90) 94),Z6070,(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨Z2328,(R Z6828 u122 122),Z2328,Z2328⟩,⟨Z3264,Z7658,Z3264,Z3264⟩⟩,⟨⟨Z618,(R (R Z5134 u48 48) u112 112),Z618,Z618⟩,⟨(R u94 Z1480 94),Z6226,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2550 49),Z7007,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3881,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z864,Z5601,Z864,Z864⟩,⟨(R u38 Z1927 38),(R Z6468 u104 104),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u127 Z2841 127),(R Z7271 u122 122),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z275,(R Z4270 u86 86),Z275,Z275⟩,⟨Z1063,Z5960,Z1063,Z1063⟩,⟨Z2146,Z6696,Z2146,Z2146⟩,⟨(R (R Z3118 u108 108) u122 122),(R (R Z7510 u24 24) u88 88),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R u90 Z488 90),(R (R Z4899 u48 48) u112 112),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1370,Z6108,Z1370,Z1370⟩,⟨Z2367,Z6905,Z2367,Z2367⟩,⟨Z3320,Z7742,Z3320,Z3320⟩⟩,⟨⟨Z671,(R (R (R Z5204 u48 48) u86 86) u112 112),Z671,Z671⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6283,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2624 113),Z7041,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4002,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z941,Z5661,Z941,Z941⟩,⟨(R u38 Z1943 38),Z6559,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2886,(R (R Z7312 u24 24) u88 88),Z2886,Z2886⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4456 u48 48) u112 112),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1129,Z5998,Z1129,Z1129⟩,⟨(R (R Z2185 u108 108) u122 122),Z6749,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R u127 Z3164 127),(R (R Z7543 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z512,Z4955,Z512,Z512⟩,⟨Z1402,Z6147,Z1402,Z1402⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6944,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3412,Z7813,Z3412,Z3412⟩⟩,⟨⟨Z715,Z5266,Z715,Z715⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6363 u24 24) u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u100 Z2683 100),(R (R (R Z7094 u24 24) u88 88) u122 122),(R u100 Z2683 100),(R u100 Z2683 100)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3771,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 Z752 79),(R (R (R Z5359 u48 48) u86 86) u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u100 Z1799 100),(R (R Z6392 u24 24) u88 88),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2744 113),(R (R Z7202 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u100 Z182 100),Z4122,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z985,Z5826,Z985,Z985⟩,⟨Z2084,(R Z6604 u104 104),Z2084,Z2084⟩,⟨Z2968,(R (R Z7403 u24 24) u88 88),Z2968,Z2968⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4660 u48 48) u112 112),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u90 Z1264 90),Z6042,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R (R u44 (R Z2264 u36 36) 44) u48 48),(R (R Z6803 u24 24) u88 88),(R (R u44 (R Z2264 u36 36) 44) u48 48),(R (R u44 (R Z2264 u36 36) 44) u48 48)⟩,⟨(R u127 Z3250 127),Z7576,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z5043 u48 48) u112 112),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u90 Z1434 90),Z6198,(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R u113 Z2537 113),Z6979,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3510⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3843,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u79 Z790 79),(R (R Z5484 u48 48) u112 112),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u38 Z1874 38),Z6426,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R Z2801 u86 86),Z7235,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u65 Z232 65),Z4212,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1018 u88 88),(R (R Z5863 u48 48) u112 112),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2130,Z6659,Z2130,Z2130⟩,⟨(R u127 Z3061 127),(R (R Z7495 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4749,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R u90 Z1338 90) u122 122),Z6079,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2343,(R Z6867 u104 104),Z2343,Z2343⟩,⟨(R u63 Z3269 63),(R Z7669 u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z5174 u48 48) u112 112),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u94 (R u90 Z1527 90) 94),(R Z6232 u122 122),(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,⟨(R u113 Z2571 113),Z7014,(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3585⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3895,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z886 u26 26),Z5607,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R u38 Z1931 38),Z6483,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u127 Z2850 127),(R (R Z7277 u104 104) u122 122),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R (R Z4298 u48 48) u86 86) u112 112),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R Z1071 u86 86),Z5968,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u44 Z2150 44),(R Z6710 u122 122),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R Z3122 u108 108),(R (R (R Z7524 u24 24) u88 88) u104 104),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u90 Z495 90),Z4919,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1381,Z6120,Z1381,Z1381⟩,⟨Z2384,Z6914,Z2384,Z2384⟩,⟨Z3326,(R Z7752 u104 104),Z3326,Z3326⟩⟩,⟨⟨(R Z694 u30 30),(R (R Z5218 u48 48) u112 112),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6294 u24 24) u88 88),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2635 113),(R (R Z7054 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3637⟩⟩,⟨⟨⟨Z152,Z4030,Z152,Z152⟩,⟨Z952,(R (R Z5698 u48 48) u112 112),Z952,Z952⟩,⟨Z1984,Z6571,Z1984,Z1984⟩,⟨(R (R Z2908 u88 88) u104 104),(R (R Z7317 u24 24) u88 88),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4498 u48 48) u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1153 u24 24),Z6008,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u44 Z2191 44),Z6761,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3194,(R (R (R Z7548 u24 24) u88 88) u104 104),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z539 79),Z4980,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1412,Z6159,Z1412,Z1412⟩,⟨(R u49 Z2513 49),(R (R Z6950 u24 24) u88 88),(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨Z3420,(R (R Z7829 u104 104) u122 122),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z5294 u48 48) u112 112),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6368 u24 24) u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u100 Z2690 100),Z7116,(R u100 Z2690 100),(R u100 Z2690 100)⟩,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3729,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u15 Z735 15),(R (R Z5307 u48 48) u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u100 Z1753 100),(R (R (R Z6374 u24 24) u88 88) u104 104),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2700,Z7150,Z2700,Z2700⟩⟩,⟨⟨(R Z164 u36 36),Z4052,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z966,(R (R Z5734 u48 48) u112 112),Z966,Z966⟩,⟨(R Z2024 u104 104),Z6580,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u49 Z2914 49),Z7341,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z349,Z4534,Z349,Z349⟩,⟨(R Z1176 u88 88),Z6019,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2231,Z6777,Z2231,Z2231⟩,⟨(R u94 Z3219 94),(R (R (R Z7556 u24 24) u88 88) u122 122),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u79 Z551 79),Z4991,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u90 Z1421 90),Z6172,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u113 Z2526 113),(R (R Z6956 u24 24) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3797,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z758,(R (R (R Z5399 u48 48) u86 86) u112 112),Z758,Z758⟩,⟨(R u100 Z1848 100),(R (R (R Z6399 u24 24) u88 88) u122 122),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u38 Z2756 38),(R (R (R Z7208 u24 24) u88 88) u104 104),(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨(R u100 Z187 100),Z4146,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z998,(R (R Z5839 u48 48) u112 112),Z998,Z998⟩,⟨Z2107,Z6615,Z2107,Z2107⟩,⟨(R Z2990 u26 26),(R (R (R Z7410 u24 24) u88 88) u122 122),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u1 Z408 1),Z4706,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1287,Z6050,Z1287,Z1287⟩,⟨Z2300,Z6816,Z2300,Z2300⟩,⟨(R u127 Z3256 127),(R Z7622 u122 122),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z608,Z5054,Z608,Z608⟩,⟨Z1445,(R Z6208 u104 104),Z1445,Z1445⟩,⟨(R u49 Z2543 49),Z6995,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3866,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5499 u48 48) u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1918 u102 102),(R Z6446 u122 122),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2806,Z7255,Z2806,Z2806⟩⟩,⟨⟨Z244,Z4242,Z244,Z244⟩,⟨Z1023,(R (R Z5871 u48 48) u112 112),Z1023,Z1023⟩,⟨Z2136,Z6667,Z2136,Z2136⟩,⟨(R u44 Z3079 44),(R (R Z7502 u24 24) u88 88),(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨Z472,(R (R Z4855 u48 48) u112 112),Z472,Z472⟩,⟨Z1355,Z6095,Z1355,Z1355⟩,⟨(R u38 Z2353 38),(R (R Z6887 u24 24) u88 88),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3295 127),Z7683,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z5189 u48 48) u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u94 Z1536 94),Z6248,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2594,Z7025,Z2594,Z2594⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3955,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u90 Z905 90),Z5640,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u38 Z1936 38),Z6536,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2865,(R (R Z7293 u24 24) u88 88),Z2865,Z2865⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4354 u48 48) u112 112),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1083,Z5980,Z1083,Z1083⟩,⟨Z2155,Z6719,Z2155,Z2155⟩,⟨(R u63 Z3140 63),(R (R (R Z7530 u24 24) u88 88) u122 122),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z500,Z4934,Z500,Z500⟩,⟨Z1390,Z6134,Z1390,Z1390⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z6925 u104 104),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3357,(R Z7767 u122 122),Z3357,Z3357⟩⟩,⟨⟨(R u94 Z705 94),Z5244,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R (R Z1628 u24 24) u30 30),Z6344,(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R Z2668 u36 36),(R (R Z7085 u24 24) u88 88),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3738,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u79 Z744 79),Z5311,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1786 u36 36),(R (R Z6379 u24 24) u88 88),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2727 113),Z7180,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z172,(R Z4060 u86 86),Z172,Z172⟩,⟨Z972,(R (R Z5747 u48 48) u112 112),Z972,Z972⟩,⟨Z2029,Z6590,Z2029,Z2029⟩,⟨(R u49 Z2932 49),(R Z7363 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z374 u24 24),Z4550,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1181,(R Z6028 u122 122),Z1181,Z1181⟩,⟨(R Z2240 u108 108),(R (R Z6793 u24 24) u88 88),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3234 63),(R (R Z7564 u24 24) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z562,Z5009,Z562,Z562⟩,⟨Z1425,Z6182,Z1425,Z1425⟩,⟨(R u113 Z2530 113),Z6962,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3488⟩⟩,⟨⟨⟨Z35,Z3826,Z35,Z35⟩,⟨(R u15 Z763 15),(R (R (R Z5412 u48 48) u86 86) u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),Z6412,(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨Z2768,(R (R Z7213 u24 24) u88 88),Z2768,Z2768⟩⟩,⟨⟨(R u1 Z201 1),Z4178,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1005,(R (R Z5849 u48 48) u112 112),Z1005,Z1005⟩,⟨Z2113,Z6623,Z2113,Z2113⟩,⟨(R u63 Z3037 63),Z7486,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4716 u48 48) u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u94 (R u90 Z1319 90) 94),Z6066,(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨Z2319,Z6823,Z2319,Z2319⟩,⟨(R u127 Z3260 127),Z7648,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z5098 u48 48) u112 112),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R Z1470 u30 30),Z6219,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2547 49),(R Z7000 u122 122),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3875,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z5587,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1923,Z6460,Z1923,Z1923⟩,⟨(R u127 Z2834 127),(R Z7265 u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u38 Z263 38),Z4250,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1032,Z5954,Z1032,Z1032⟩,⟨(R u44 Z2140 44),Z6691,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u44 Z3091 44),(R (R Z7506 u24 24) u88 88),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z4890 u48 48) u112 112),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1366,Z6102,Z1366,Z1366⟩,⟨Z2358,Z6899,Z2358,Z2358⟩,⟨Z3317,Z7739,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z659 79),(R Z5197 u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u94 (R u90 Z1545 90) 94),Z6264,(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨(R u113 Z2621 113),(R Z7035 u122 122),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3982,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z924,(R (R Z5649 u48 48) u112 112),Z924,Z924⟩,⟨(R u38 Z1940 38),Z6555,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R Z2881 u24 24),(R (R Z7308 u24 24) u88 88),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u15 Z317 15),Z4428,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R (R Z1098 u24 24) u30 30),Z5992,(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨Z2171,(R (R Z6734 u24 24) u88 88),Z2171,Z2171⟩,⟨(R u127 Z3154 127),(R (R (R Z7538 u24 24) u88 88) u122 122),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u90 Z504 90),(R Z4941 u86 86),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1399,Z6139,Z1399,Z1399⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6933,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3395,(R Z7800 u104 104),Z3395,Z3395⟩⟩,⟨⟨Z712,Z5261,Z712,Z712⟩,⟨Z1659,(R (R Z6354 u24 24) u88 88),Z1659,Z1659⟩,⟨(R Z2673 u36 36),(R (R Z7091 u24 24) u88 88),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3763,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u79 Z748 79),(R Z5345 u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u100 Z1796 100),(R (R Z6388 u24 24) u88 88),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2738 113),(R (R Z7188 u24 24) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u100 Z177 100),(R (R Z4106 u48 48) u112 112),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z979,(R (R Z5819 u48 48) u112 112),Z979,Z979⟩,⟨(R u38 Z2046 38),Z6596,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u113 Z2956 113),(R (R Z7399 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z390,Z4646,Z390,Z390⟩,⟨(R Z1259 u26 26),Z6034,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u44 Z2252 44),(R (R Z6798 u24 24) u88 88),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u63 Z3247 63),Z7569,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u44 Z581 44),(R (R Z5032 u48 48) u112 112),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u90 Z1431 90),Z6194,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u113 Z2534 113),Z6974,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3831,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u79 Z786 79),Z5447,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u108 108),Z6418,(R (R (R u100 Z1870 100) u104 104) u108 108),(R (R (R u100 Z1870 100) u104 104) u108 108)⟩,⟨Z2781,(R Z7226 u122 122),Z2781,Z2781⟩⟩,⟨⟨(R u65 Z225 65),Z4202,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1012,(R (R Z5857 u48 48) u112 112),Z1012,Z1012⟩,⟨Z2121,(R Z6648 u104 104),Z2121,Z2121⟩,⟨(R u127 Z3051 127),(R (R Z7492 u24 24) u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4733,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u94 (R u90 Z1326 90) 94),Z6071,(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨Z2330,Z6840,Z2330,Z2330⟩,⟨(R u63 Z3265 63),(R Z7660 u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z5144 u48 48) u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u94 Z1481 94),Z6227,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u49 Z2551 49),(R Z7009 u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3882,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z876,(R (R Z5604 u48 48) u112 112),Z876,Z876⟩,⟨(R u38 Z1928 38),Z6470,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u127 Z2846 127),(R Z7272 u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z284,(R Z4282 u86 86),Z284,Z284⟩,⟨Z1064,Z5962,Z1064,Z1064⟩,⟨(R u44 Z2147 44),(R Z6700 u122 122),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R Z3119 u122 122),(R (R (R Z7511 u24 24) u88 88) u122 122),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z489,Z4908,Z489,Z489⟩,⟨Z1375,Z6112,Z1375,Z1375⟩,⟨(R u38 Z2368 38),Z6907,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3323,Z7744,Z3323,Z3323⟩⟩,⟨⟨Z689,(R Z5205 u86 86),Z689,Z689⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6287,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2632 113),Z7045,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3620⟩⟩,⟨⟨⟨Z139,Z4006,Z139,Z139⟩,⟨Z948,(R (R Z5683 u48 48) u112 112),Z948,Z948⟩,⟨(R u38 Z1944 38),(R Z6566 u122 122),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2896,(R (R (R Z7313 u24 24) u88 88) u104 104),Z2896,Z2896⟩⟩,⟨⟨(R u79 Z331 79),Z4464,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1141,Z5999,Z1141,Z1141⟩,⟨(R (R Z2186 u108 108) u122 122),(R (R Z6750 u24 24) u88 88),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u127 Z3165 127),(R (R Z7544 u24 24) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4958,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1403,Z6148,Z1403,Z1403⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6945 u122 122),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3413,(R Z7817 u122 122),Z3413,Z3413⟩⟩,⟨⟨(R u94 Z716 94),Z5267,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6364 u24 24) u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u100 Z2685 100),Z7108,(R u100 Z2685 100),(R u100 Z2685 100)⟩,Z3697⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3773,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u79 Z753 79),(R Z5366 u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u100 Z1800 100),(R (R Z6394 u24 24) u88 88),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2745 113),(R (R Z7203 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u100 Z183 100),(R Z4126 u86 86),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z986,(R (R Z5828 u48 48) u112 112),Z986,Z986⟩,⟨Z2086,Z6606,Z2086,Z2086⟩,⟨Z2977,(R (R (R Z7404 u24 24) u88 88) u104 104),Z2977,Z2977⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z4678 u48 48) u112 112),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u90 Z1265 90),Z6043,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u44 (R Z2266 u36 36) 44),(R (R Z6804 u24 24) u88 88),(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨(R u127 Z3251 127),Z7588,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z593,(R (R Z5047 u48 48) u112 112),Z593,Z593⟩,⟨(R u90 Z1435 90),Z6199,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u113 Z2538 113),Z6980,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3847,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u79 Z792 79),Z5486,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1911,Z6428,Z1911,Z1911⟩,⟨(R (R Z2802 u86 86) u102 102),Z7236,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z233 65),Z4226,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1019 u88 88),(R (R Z5864 u48 48) u112 112),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2131,Z6660,Z2131,Z2131⟩,⟨(R u127 Z3062 127),(R (R Z7497 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4768 u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1341,Z6080,Z1341,Z1341⟩,⟨Z2344,Z6872,Z2344,Z2344⟩,⟨(R u63 Z3271 63),(R Z7671 u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z5179 u48 48) u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u94 Z1529 94),Z6235,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u113 Z2573 113),(R Z7015 u122 122),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3586⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3903,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z887,(R (R Z5628 u48 48) u112 112),Z887,Z887⟩,⟨(R u38 Z1932 38),Z6486,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u127 Z2852 127),(R Z7289 u122 122),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R (R Z4300 u48 48) u86 86) u112 112),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R Z1072 u86 86),Z5970,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u44 Z2151 44),(R Z6712 u122 122),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R (R Z3123 u108 108) u122 122),(R (R Z7525 u24 24) u88 88),(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨Z496,(R Z4921 u86 86),Z496,Z496⟩,⟨Z1382,Z6122,Z1382,Z1382⟩,⟨Z2393,Z6915,Z2393,Z2393⟩,⟨Z3327,Z7755,Z3327,Z3327⟩⟩,⟨⟨(R Z695 u30 30),Z5219,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6298,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2636 113),Z7058,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3639⟩⟩,⟨⟨⟨Z155,(R (R Z4034 u48 48) u112 112),Z155,Z155⟩,⟨Z960,Z5700,Z960,Z960⟩,⟨Z2001,Z6572,Z2001,Z2001⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R Z7318 u24 24) u88 88),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4500 u48 48) u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1154 u24 24),Z6014,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u44 Z2197 44),Z6762,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R Z3201 u30 30),(R (R (R Z7549 u24 24) u88 88) u104 104),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4987 u48 48) u112 112),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1413,Z6162,Z1413,Z1413⟩,⟨(R u49 Z2515 49),(R (R Z6951 u24 24) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3452,(R Z7839 u122 122),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z728 15),Z5296,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6370 u24 24) u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2691,(R Z7117 u122 122),Z2691,Z2691⟩,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3732,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u15 Z741 15),(R (R Z5308 u48 48) u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u100 Z1754 100),(R (R (R Z6375 u24 24) u88 88) u104 104),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u49 Z2706 49),Z7159,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R Z165 u36 36),Z4054,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z967,Z5736,Z967,Z967⟩,⟨(R Z2025 u104 104),Z6586,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u49 Z2920 49),Z7354,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z353,(R (R Z4538 u48 48) u112 112),Z353,Z353⟩,⟨(R Z1177 u88 88),Z6022,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2236 u108 108),(R (R Z6779 u24 24) u88 88),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u94 Z3223 94),(R (R Z7561 u24 24) u88 88),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4998 u48 48) u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u90 Z1422 90),Z6174,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u113 Z2527 113),(R (R Z6957 u24 24) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3799,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u15 Z759 15),(R Z5401 u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u100 Z1854 100),(R (R (R Z6400 u24 24) u88 88) u122 122),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u38 Z2761 38),(R (R Z7209 u24 24) u88 88),(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨Z188,Z4164,Z188,Z188⟩,⟨Z999,(R (R Z5843 u48 48) u112 112),Z999,Z999⟩,⟨Z2108,Z6616,Z2108,Z2108⟩,⟨(R Z2991 u26 26),Z7411,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4710 u48 48) u112 112),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u94 (R u90 Z1315 90) 94),Z6051,(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨Z2304,Z6819,Z2304,Z2304⟩,⟨(R u127 Z3257 127),Z7644,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z612,(R Z5057 u86 86),Z612,Z612⟩,⟨Z1447,Z6210,Z1447,Z1447⟩,⟨(R u49 Z2544 49),Z6997,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3538⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3868,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5503 u48 48) u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1919 u102 102),Z6455,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z2814 63),(R Z7256 u122 122),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z247,Z4243,Z247,Z247⟩,⟨Z1025,Z5874,Z1025,Z1025⟩,⟨(R u44 Z2137 44),Z6668,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u44 Z3085 44),(R (R Z7503 u24 24) u88 88),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4879 u48 48) u112 112),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1356,Z6096,Z1356,Z1356⟩,⟨Z2355,Z6891,Z2355,Z2355⟩,⟨(R u127 Z3297 127),Z7685,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z5193 u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u94 (R u90 Z1538 90) 94),Z6255,(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,⟨(R u49 Z2597 49),Z7031,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3971,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z913 u86 86),(R (R Z5643 u48 48) u112 112),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u38 Z1937 38),Z6539,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2871,Z7294,Z2871,Z2871⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4356 u48 48) u112 112),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1086,Z5982,Z1086,Z1086⟩,⟨Z2156,Z6728,Z2156,Z2156⟩,⟨(R u127 Z3151 127),(R (R (R Z7532 u24 24) u88 88) u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u90 Z501 90),Z4935,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1392,Z6135,Z1392,Z1392⟩,⟨(R (R Z2400 u102 102) u112 112),Z6929,(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨Z3359,(R Z7768 u122 122),Z3359,Z3359⟩⟩,⟨⟨(R u94 Z707 94),Z5245,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R Z1629 u30 30),(R Z6346 u122 122),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R Z2670 u36 36),(R (R Z7086 u24 24) u88 88),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3739,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z745 79),(R Z5320 u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1787 u36 36),(R (R Z6380 u24 24) u88 88),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2731 113),(R Z7181 u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z173,Z4072,Z173,Z173⟩,⟨Z973,(R (R Z5748 u48 48) u112 112),Z973,Z973⟩,⟨(R u38 Z2033 38),Z6591,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u113 Z2952 113),(R Z7381 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z377 u24 24),Z4630,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1235,Z6030,Z1235,Z1235⟩,⟨Z2241,(R (R Z6794 u24 24) u88 88),Z2241,Z2241⟩,⟨(R u63 Z3237 63),(R (R (R Z7565 u24 24) u88 88) u122 122),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z565,Z5010,Z565,Z565⟩,⟨Z1426,Z6184,Z1426,Z1426⟩,⟨(R u113 Z2531 113),Z6965,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3827,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u15 Z764 15),(R (R (R Z5413 u48 48) u86 86) u112 112),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R u100 Z1867 100) u104 104),Z6414,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u38 Z2769 38),(R (R (R Z7214 u24 24) u88 88) u122 122),(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R u1 Z206 1),Z4182,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1006,Z5850,Z1006,Z1006⟩,⟨Z2115,(R Z6626 u122 122),Z2115,Z2115⟩,⟨(R u127 Z3045 127),(R Z7488 u122 122),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4718 u48 48) u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u94 (R u90 Z1320 90) 94),Z6067,(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨Z2326,Z6826,Z2326,Z2326⟩,⟨(R u127 Z3261 127),Z7650,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z616 u108 108),Z5116,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R Z1471 u30 30),Z6220,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2548 49),Z7001,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3878,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5591,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z1925 38),Z6462,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u127 Z2837 127),Z7266,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z264,(R Z4262 u86 86),Z264,Z264⟩,⟨Z1046,Z5955,Z1046,Z1046⟩,⟨Z2144,Z6694,Z2144,Z2144⟩,⟨Z3106,(R (R Z7508 u24 24) u88 88),Z3106,Z3106⟩⟩,⟨⟨(R Z485 u26 26),(R (R Z4894 u48 48) u112 112),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1367,Z6103,Z1367,Z1367⟩,⟨(R u38 Z2365 38),Z6902,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3318,(R Z7740 u122 122),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z660 79),(R Z5200 u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u94 (R Z1550 u86 86) 94),Z6272,(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u113 Z2622 113),(R Z7036 u122 122),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3986 u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z925,Z5650,Z925,Z925⟩,⟨(R u38 Z1941 38),Z6556,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R Z2883 u24 24),(R (R Z7310 u24 24) u88 88),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u15 Z318 15),Z4450,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R (R Z1100 u24 24) u30 30),Z5994,(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z2180,Z6746,Z2180,Z2180⟩,⟨(R u127 Z3162 127),(R (R (R Z7539 u24 24) u88 88) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u90 Z505 90),(R (R (R Z4948 u48 48) u86 86) u112 112),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1400,Z6140,Z1400,Z1400⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6934,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3397,(R Z7801 u104 104),Z3397,Z3397⟩⟩,⟨⟨(R u94 Z713 94),(R (R Z5264 u48 48) u112 112),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6356 u24 24) u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u100 Z2679 100),(R (R Z7092 u24 24) u88 88),(R u100 Z2679 100),(R u100 Z2679 100)⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3765,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u79 Z749 79),(R (R (R Z5348 u48 48) u86 86) u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u100 Z1797 100),(R (R Z6390 u24 24) u88 88),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2739 113),(R Z7195 u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z178,(R (R Z4108 u48 48) u112 112),Z178,Z178⟩,⟨Z980,Z5821,Z980,Z980⟩,⟨(R (R Z2055 u36 36) u48 48),(R Z6598 u122 122),(R (R Z2055 u36 36) u48 48),(R (R Z2055 u36 36) u48 48)⟩,⟨(R u113 Z2958 113),(R (R Z7401 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z400 u88 88),Z4652,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1260 u26 26),Z6035,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u44 Z2258 44),(R (R (R Z6799 u24 24) u88 88) u104 104),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u127 Z3248 127),Z7570,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z582,(R (R Z5038 u48 48) u112 112),Z582,Z582⟩,⟨(R u90 Z1432 90),Z6195,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u113 Z2535 113),(R Z6975 u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3832,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u79 Z787 79),Z5456,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1871,Z6419,Z1871,Z1871⟩,⟨Z2790,Z7228,Z2790,Z2790⟩⟩,⟨⟨(R u65 Z226 65),Z4206,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1016,(R (R Z5858 u48 48) u112 112),Z1016,Z1016⟩,⟨Z2122,(R (R Z6652 u104 104) u122 122),Z2122,Z2122⟩,⟨(R u127 Z3056 127),(R (R Z7493 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4743,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1328 90),(R Z6075 u104 104),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2339,Z6846,Z2339,Z2339⟩,⟨(R u63 Z3266 63),Z7663,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z622 15),Z5146,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u94 Z1482 94),Z6228,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2568 113),Z7010,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3581⟩⟩,⟨⟨⟨Z87,Z3885,Z87,Z87⟩,⟨Z877,Z5605,Z877,Z877⟩,⟨(R u38 Z1929 38),Z6472,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u127 Z2847 127),(R Z7274 u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4290 u86 86),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1065,Z5963,Z1065,Z1065⟩,⟨(R u44 Z2148 44),Z6703,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R (R Z3120 u108 108) u122 122),(R (R Z7522 u24 24) u88 88),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u90 Z491 90),Z4910,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1376,(R (R Z6114 u24 24) u88 88),Z1376,Z1376⟩,⟨Z2380,Z6909,Z2380,Z2380⟩,⟨Z3324,Z7746,Z3324,Z3324⟩⟩,⟨⟨(R Z692 u30 30),(R Z5206 u86 86),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6288,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2633 113),(R Z7046 u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3632⟩⟩,⟨⟨⟨Z141,Z4024,Z141,Z141⟩,⟨Z949,(R (R Z5689 u48 48) u112 112),Z949,Z949⟩,⟨Z1977,(R Z6568 u122 122),Z1977,Z1977⟩,⟨(R Z2906 u104 104),(R (R Z7314 u24 24) u88 88),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u79 Z334 79),Z4466,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1150 u24 24),Z6006,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R (R Z2188 u108 108) u122 122),Z6752,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R u127 Z3166 127),(R (R (R Z7545 u24 24) u88 88) u122 122),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4962 u48 48) u112 112),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1404,Z6155,Z1404,Z1404⟩,⟨(R u49 Z2509 49),(R (R Z6947 u24 24) u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3417,(R Z7827 u104 104),Z3417,Z3417⟩⟩,⟨⟨(R u94 Z717 94),(R (R Z5288 u48 48) u112 112),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6366 u24 24) u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u100 Z2687 100),(R Z7111 u104 104),(R u100 Z2687 100),(R u100 Z2687 100)⟩,Z3699⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3774,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u79 Z754 79),(R (R (R Z5369 u48 48) u86 86) u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1809,(R (R Z6395 u24 24) u88 88),Z1809,Z1809⟩,⟨Z2750,(R (R Z7205 u24 24) u88 88),Z2750,Z2750⟩⟩,⟨⟨Z184,Z4138,Z184,Z184⟩,⟨Z990,(R (R Z5832 u48 48) u112 112),Z990,Z990⟩,⟨Z2096,Z6607,Z2096,Z2096⟩,⟨Z2986,(R (R Z7407 u24 24) u88 88),Z2986,Z2986⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z4680 u48 48) u112 112),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u90 Z1268 90),(R (R Z6046 u24 24) u88 88),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R (R u44 (R Z2267 u36 36) 44) u48 48),(R (R (R Z6805 u24 24) u88 88) u122 122),(R (R u44 (R Z2267 u36 36) 44) u48 48),(R (R u44 (R Z2267 u36 36) 44) u48 48)⟩,⟨(R u127 Z3252 127),Z7591,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z599,(R (R Z5051 u48 48) u112 112),Z599,Z599⟩,⟨(R u90 Z1436 90),Z6200,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u113 Z2540 113),Z6992,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3848,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z810 u112 112),(R (R Z5490 u48 48) u112 112),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z1912,Z6436,Z1912,Z1912⟩,⟨(R (R Z2803 u86 86) u102 102),Z7249,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z237 65),Z4230,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1020,(R (R Z5865 u48 48) u112 112),Z1020,Z1020⟩,⟨Z2133,Z6662,Z2133,Z2133⟩,⟨(R u127 Z3063 127),(R (R Z7498 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4780 u48 48) u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1343,Z6087,Z1343,Z1343⟩,⟨Z2345,Z6881,Z2345,Z2345⟩,⟨(R u63 Z3273 63),(R (R Z7672 u104 104) u122 122),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z5183 u48 48) u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u94 Z1530 94),(R (R Z6238 u24 24) u88 88),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u113 Z2574 113),(R Z7019 u104 104),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3907,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z888 u26 26),(R (R Z5634 u48 48) u112 112),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u38 Z1933 38),(R Z6490 u122 122),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2855,Z7290,Z2855,Z2855⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4302 u86 86),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R Z1074 u86 86),(R (R Z5974 u24 24) u88 88),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u44 Z2152 44),Z6714,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3124,(R (R Z7527 u24 24) u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u90 Z497 90),Z4924,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1383,Z6124,Z1383,Z1383⟩,⟨(R (R Z2395 u102 102) u112 112),Z6917,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨Z3351,Z7757,Z3351,Z3351⟩⟩,⟨⟨(R Z696 u30 30),Z5236,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6299,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2645,(R (R Z7068 u24 24) u88 88),Z2645,Z2645⟩,Z3641⟩⟩,⟨⟨⟨Z158,(R (R Z4036 u48 48) u112 112),Z158,Z158⟩,⟨Z961,(R (R Z5702 u48 48) u112 112),Z961,Z961⟩,⟨Z2015,(R Z6576 u104 104),Z2015,Z2015⟩,⟨(R (R Z2910 u88 88) u104 104),(R (R (R Z7319 u24 24) u88 88) u122 122),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z343 79),Z4508,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1167,Z6015,Z1167,Z1167⟩,⟨Z2215,(R (R Z6765 u24 24) u88 88),Z2215,Z2215⟩,⟨(R u94 Z3212 94),(R (R (R Z7550 u24 24) u88 88) u104 104),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u79 Z544 79),Z4988,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1414,Z6163,Z1414,Z1414⟩,⟨(R u49 Z2518 49),(R (R (R Z6952 u24 24) u88 88) u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3455,(R Z7850 u122 122),Z3455,Z3455⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z5299 u48 48) u112 112),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1712,(R (R Z6371 u24 24) u88 88),Z1712,Z1712⟩,⟨(R u100 Z2692 100),Z7131,(R u100 Z2692 100),(R u100 Z2692 100)⟩,Z3719⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32224 ok32224)
