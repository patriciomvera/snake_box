import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s24835 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3285391) (lf 57349) (lf 57349)) (node (lf 10847144907794660253702) (lf 105012488110088) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1071971074416656526) (lf 936830093333495828) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 16577880275)) (node (node (lf 2885787659) (lf 9298275985030361579536) (lf 2885787659) (lf 2885787659)) (node (lf 25841409253391) (lf 105014769811498) (lf 25841409253391) (lf 25841409253391)) (node (lf 121510330671253) (lf 882808885621522480) (lf 121510330671253) (lf 121510330671253)) (lf 16846315707)) (node (node (lf 1204243) (lf 138550143057966) (lf 1204243) (lf 1204243)) (node (lf 8120705081) (lf 108864469794886) (lf 8120705081) (lf 8120705081)) (node (lf 17181671584) (lf 8117513256112264724548) (lf 17181671584) (lf 17181671584)) (lf 2105585)) (node (node (lf 85837127663781805736280084) (lf 7896161332227578953792) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 9445602264933595545760) (lf 6789149493632830849036) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 16040943787) (lf 3440961))) (node (node (node (lf 73733) (lf 3219847) (lf 73733) (lf 73733)) (node (lf 2751782921) (lf 909804096918732812) (lf 2751782921) (lf 2751782921)) (node (lf 12470512453668972429395) (lf 1062940778772693030) (lf 12470512453668972429395) (lf 12470512453668972429395)) (lf 139104933028053)) (node (node (lf 15944059559947) (lf 113260167282716) (lf 15944059559947) (lf 15944059559947)) (node (lf 62126769446959) (lf 12818645040) (lf 62126769446959) (lf 62126769446959)) (node (lf 135254360342678) (lf 936857579513495600) (lf 135254360342678) (lf 135254360342678)) (lf 114852675792889672658288700)) (node (node (lf 1946329107) (lf 102266795671606) (lf 1946329107) (lf 1946329107)) (node (lf 94905178124558541550600218) (lf 990907379560972370) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 133056612319460) (lf 3293453)) (node (node (lf 121508719730837) (lf 136353669906516) (lf 121508719730837) (lf 121508719730837)) (node (lf 1468229558850871302) (lf 9002893890470824935436) (lf 1468229558850871302) (lf 1468229558850871302)) (lf 16980517101) (lf 3342663))) (node (node (node (lf 2617319431) (lf 92368640737296) (lf 2617319431) (lf 2617319431)) (node (lf 11342758024) (lf 828743701672427540) (lf 11342758024) (lf 11342758024)) (node (lf 981902380739747986) (lf 891806189405732906) (lf 981902380739747986) (lf 981902380739747986)) (lf 16712130775)) (node (node (lf 9731956875) (lf 9150368779262130241576) (lf 9731956875) (lf 9731956875)) (node (lf 102816619585683) (lf 882810542673657912) (lf 102816619585683) (lf 102816619585683)) (node (lf 121510733373595) (lf 120953259130928) (lf 121510733373595) (lf 121510733373595)) (lf 9445872513900345131196)) (node (node (lf 14429642899) (lf 136352327729216) (lf 14429642899) (lf 14429642899)) (node (lf 1423205656265465914) (lf 7748263089678137262088) (lf 1423205656265465914) (lf 1423205656265465914)) (lf 1892455) (lf 3490079)) (node (node (lf 1564833) (lf 9150548944137946316878) (lf 1564833) (lf 1564833)) (node (lf 13289160840) (lf 846758097833033748) (lf 13289160840) (lf 13289160840)) (lf 16040911023) (lf 3227987))) (node (node (node (lf 1122313) (lf 105562780467216) (lf 1122313) (lf 1122313)) (node (lf 129205167022219) (lf 1098983322371915796) (lf 129205167022219) (lf 129205167022219)) (node (lf 7852499029) (lf 828760191729549360) (lf 7852499029) (lf 7852499029)) (lf 141303956283577)) (node (node (lf 44533509398541) (lf 9150449844055423057960) (lf 44533509398541) (lf 44533509398541)) (node (lf 101717107957927) (lf 945863686705791044) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832853149) (lf 8707755016679445807160) (lf 14832853149) (lf 14832853149)) (lf 2023663)) (node (node (lf 10537361547) (lf 136351656640566) (lf 10537361547) (lf 10537361547)) (node (lf 1581247) (lf 1098953083654111240) (lf 1581247) (lf 1581247)) (lf 108807751488355205487820840) (lf 3359023)) (node (node (lf 12953329821) (lf 860278797419986952) (lf 12953329821) (lf 12953329821)) (node (lf 1053962173398212746) (lf 7453331363877431509012) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 140753663541484) (lf 3342685)))) (node (node (node (node (lf 155655) (lf 3482023) (lf 155655) (lf 155655)) (node (lf 100616656707719) (lf 1098983321566609416) (lf 100616656707719) (lf 100616656707719)) (node (lf 184725470322766) (lf 945837292588253204) (lf 184725470322766) (lf 184725470322766)) (lf 16309182643)) (node (node (lf 5033517067) (lf 100066027552796) (lf 5033517067) (lf 5033517067)) (node (lf 96218744414351) (lf 105015708942384) (lf 96218744414351) (lf 96218744414351)) (node (lf 990909030104334484) (lf 990895278289027120) (lf 990909030104334484) (lf 990909030104334484)) (lf 9298289549712696230074)) (node (node (lf 5570453523) (lf 7896071250339426730030) (lf 5570453523) (lf 5570453523)) (node (lf 136901614297257) (lf 1098987173548294214) (lf 136901614297257) (lf 136901614297257)) (node (lf 876645) (lf 1062957271447568452) (lf 876645) (lf 876645)) (lf 3187075)) (node (node (lf 86322065875085) (lf 8855401031261475225664) (lf 86322065875085) (lf 86322065875085)) (node (lf 178127595274309) (lf 828739301008605196) (lf 178127595274309) (lf 178127595274309)) (lf 9224444023324234301610) (lf 3547567))) (node (node (node (lf 4630618117) (lf 3473789) (lf 4630618117) (lf 4630618117)) (node (lf 57728185999399) (lf 105012756545548) (lf 57728185999399) (lf 57728185999399)) (node (lf 12470512453668972421138) (lf 7674728331454972461094) (lf 12470512453668972421138) (lf 12470512453668972421138)) (lf 1135043461982863588)) (node (node (lf 1206980094170578948) (lf 136349911810076) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 62125695639569) (lf 134153237332016) (lf 62125695639569) (lf 62125695639569)) (node (lf 712789) (lf 936859778536783920) (lf 712789) (lf 712789)) (lf 139105067245757)) (node (node (lf 117108525670533) (lf 131953610063926) (lf 117108525670533) (lf 117108525670533)) (node (lf 102816351084699) (lf 1062964968028889170) (lf 102816351084699) (lf 102816351084699)) (lf 7047258181) (lf 3490065)) (node (node (lf 8117414157133615939732) (lf 136353804124246) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 15503843527) (lf 7231871355800711905300) (lf 15503843527) (lf 15503843527)) (lf 7584211051) (lf 3293515))) (node (node (node (lf 2617434119) (lf 7084333429808762830864) (lf 2617434119) (lf 2617434119)) (node (lf 1400875) (lf 891817739512496148) (lf 1400875) (lf 1400875)) (node (lf 1744981) (lf 1062942977795948586) (lf 1744981) (lf 1744981)) (lf 16577781975)) (node (node (lf 11745222795) (lf 1376296) (lf 11745222795) (lf 11745222795)) (node (lf 102266796662930) (lf 1098983324787834936) (lf 102266796662930) (lf 102266796662930)) (node (lf 990912328639266970) (lf 1099008059235991600) (lf 990912328639266970) (lf 990912328639266970)) (lf 9445872510601273245884)) (node (node (lf 963870385950048390) (lf 1785946) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12685107357) (lf 747672308155727880) (lf 12685107357) (lf 12685107357)) (lf 7047274535) (lf 3227941)) (node (node (lf 1237135) (lf 9298276019115222040654) (lf 1237135) (lf 1237135)) (node (lf 1486246157188972619) (lf 936830091722620948) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 62129856946281) (lf 3178841))) (node (node (node (lf 9740061023700435124228) (lf 9150449830861283524624) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 15906201741) (lf 882796792805621798) (lf 15906201741) (lf 15906201741)) (node (lf 7852433429) (lf 97863514603568) (lf 7852433429) (lf 7852433429)) (lf 136905708437688)) (node (node (lf 82209907429036952849072136) (lf 131952670539816) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 135801968418983) (lf 107759119401023) (lf 135801968418983) (lf 135801968418983)) (node (lf 16980353237) (lf 936849884542795832) (lf 16980353237) (lf 16980353237)) (lf 8658067577)) (node (node (lf 14698111123) (lf 105565599039546) (lf 14698111123) (lf 14698111123)) (node (lf 1581121) (lf 882780300735184904) (lf 1581121) (lf 1581121)) (lf 13282196226605860028456) (lf 3162419)) (node (node (lf 1581217) (lf 860285394489851912) (lf 1581217) (lf 1581217)) (node (lf 100949364644900102929465358) (lf 8707709960891962720276) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 140753663525072) (lf 3195235)))) (node (node (node (node (lf 1138821) (lf 3195253) (lf 1138821) (lf 1138821)) (node (lf 819750800968704134) (lf 860280996711710732) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1712335) (lf 1098959680724336660) (lf 1712335) (lf 1712335)) (lf 68727597867093)) (node (node (lf 13624254603) (lf 116558702215196) (lf 13624254603) (lf 13624254603)) (node (lf 1071961176664260774) (lf 107764957872176) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1761367) (lf 909834881834975280) (lf 1761367) (lf 1761367)) (lf 70926889558125)) (node (node (lf 14161191059) (lf 117659421818926) (lf 14161191059) (lf 14161191059)) (node (lf 136352328261814) (lf 111063493050442) (lf 136352328261814) (lf 136352328261814)) (node (lf 942187) (lf 8707773038774536716358) (lf 942187) (lf 942187)) (lf 3318163)) (node (node (lf 121506572230797) (lf 117661569302606) (lf 121506572230797) (lf 121506572230797)) (node (lf 1459221260487139332) (lf 1062926485121531916) (lf 1459221260487139332) (lf 1459221260487139332)) (lf 13429788193594314408036) (lf 3260741))) (node (node (node (lf 9463472261) (lf 3383707) (lf 9463472261) (lf 9463472261)) (node (lf 7046832169) (lf 860278798225293332) (lf 7046832169) (lf 7046832169)) (node (lf 133605361361107) (lf 7453376409769309945894) (lf 133605361361107) (lf 133605361361107)) (lf 1135043461982748884)) (node (node (lf 9731940485) (lf 95668786282536) (lf 9731940485) (lf 9731940485)) (node (lf 11216124826914795094032) (lf 891817741525762098) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1794139) (lf 945870276460675120) (lf 1794139) (lf 1794139)) (lf 141304224719037)) (node (node (lf 116558232961156) (lf 1523770) (lf 116558232961156) (lf 116558232961156)) (node (lf 9224227824150620029082) (lf 1062970465587028060) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 893029) (lf 3293461)) (node (node (lf 270363) (lf 136355548954736) (lf 270363) (lf 270363)) (node (lf 127008023109831) (lf 9002758786880050085908) (lf 127008023109831) (lf 127008023109831)) (lf 7449731119) (lf 3539279))) (node (node (node (lf 10134560903) (lf 8855220860888101011472) (lf 10134560903) (lf 10134560903)) (node (lf 1342130966160039946) (lf 945860935041040404) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 5704933397) (lf 7453367404769078444074) (lf 5704933397) (lf 5704933397)) (lf 2039929)) (node (node (lf 13892968591) (lf 138549740404776) (lf 13892968591) (lf 13892968591)) (node (lf 1089973376620322962) (lf 990895278490615868) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1810525) (lf 7674692312553558081592) (lf 1810525) (lf 1810525)) (lf 909407)) (node (node (lf 2214764553) (lf 131955623329876) (lf 2214764553) (lf 2214764553)) (node (lf 139101174472861) (lf 7453250292487068925960) (lf 139101174472861) (lf 139101174472861)) (lf 16577781959) (lf 3162407)) (node (node (lf 1318945) (lf 9298239993616737894484) (lf 1318945) (lf 1318945)) (node (lf 12175328519692063694858) (lf 1062930883168043028) (lf 12175328519692063694858) (lf 12175328519692063694858)) (lf 62129722499121) (lf 3293529))) (node (node (node (lf 92918464454789) (lf 136349106503696) (lf 92918464454789) (lf 92918464454789)) (node (lf 15839084684) (lf 91266445205542) (lf 15839084684) (lf 15839084684)) (node (lf 64327135043605) (lf 891813885987192880) (lf 64327135043605) (lf 64327135043605)) (lf 8389615707)) (node (node (lf 114908697043081) (lf 8855401018067335692328) (lf 114908697043081) (lf 114908697043081)) (node (lf 9076653869361651826838) (lf 1062957271447494724) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778331) (lf 1062950674377801784) (lf 778331) (lf 778331)) (lf 8658034753)) (node (node (lf 8043618171440365453450) (lf 9150566947541339553850) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 96718788228421268288241712) (lf 1098953083654569992) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 7315742763) (lf 3424567)) (node (node (lf 160535408869380) (lf 882780300131205128) (lf 160535408869380) (lf 160535408869380)) (node (lf 131405666967755) (lf 8707745989688981749780) (lf 131405666967755) (lf 131405666967755)) (lf 7986896947) (lf 3228009)))) (node (node (node (node (lf 1204363) (lf 3252619) (lf 1204363) (lf 1204363)) (node (lf 1035927981531652230) (lf 801717705861644300) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14027448465) (lf 846767993437683750) (lf 14027448465) (lf 14027448465)) (lf 139104933028083)) (node (node (lf 13624369291) (lf 7084369465202851627036) (lf 13624369291) (lf 13624369291)) (node (lf 35737416622121) (lf 111063492804656) (lf 35737416622121) (lf 35737416622121)) (node (lf 135804116164759) (lf 107759119401008) (lf 135804116164759) (lf 135804116164759)) (lf 68727329235005)) (node (node (lf 14161240211) (lf 138550143057966) (lf 14161240211) (lf 14161240211)) (node (lf 1531963) (lf 945870277333106768) (lf 1531963) (lf 1531963)) (node (lf 1990885) (lf 1098993765584797778) (lf 1990885) (lf 1990885)) (lf 3211529)) (node (node (lf 103914654638221) (lf 138552290541646) (lf 103914654638221) (lf 103914654638221)) (node (lf 125358554259588) (lf 7453367388276404027404) (lf 125358554259588) (lf 125358554259588)) (lf 1639378441600868452) (lf 3211591))) (node (node (node (lf 13221601413) (lf 7084252365015470014480) (lf 13221601413) (lf 13221601413)) (node (lf 57727649128457) (lf 81370236190740) (lf 57727649128457) (lf 57727649128457)) (node (lf 120410953375891) (lf 8707773021182350671910) (lf 120410953375891) (lf 120410953375891)) (lf 7986798647)) (node (node (lf 1171471) (lf 95668786282536) (lf 1171471) (lf 1171471)) (node (lf 63225878470707) (lf 105015306682418) (lf 63225878470707) (lf 63225878470707)) (node (lf 121510733439179) (lf 1098992666072973360) (lf 121510733439179) (lf 121510733439179)) (lf 139104664527037)) (node (node (lf 450583) (lf 1572928) (lf 450583) (lf 450583)) (node (lf 35738222026781) (lf 1099008064269221996) (lf 35738222026781) (lf 35738222026781)) (lf 16443613413) (lf 3490077)) (node (node (lf 86441664369572614215221262) (lf 8043735292514105196622) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 14027382921) (lf 7674611227969055965204) (lf 14027382921) (lf 14027382921)) (lf 16175194287) (lf 3293521))) (node (node (node (lf 13355835527) (lf 116557896908816) (lf 13355835527) (lf 13355835527)) (node (lf 15772016811) (lf 105013293416468) (lf 15772016811) (lf 15772016811)) (node (lf 64327135158341) (lf 7453376411968333201450) (lf 64327135158341) (lf 64327135158341)) (lf 8658034793)) (node (node (lf 44531361898509) (lf 105564391079976) (lf 44531361898509) (lf 44531361898509)) (node (lf 65424767508519) (lf 909834889686761540) (lf 65424767508519) (lf 65424767508519)) (node (lf 1567303803656110108) (lf 7748515317645549535288) (lf 1567303803656110108) (lf 1567303803656110108)) (lf 2105583)) (node (node (lf 10330428900450144256008) (lf 9150449851752004452406) (lf 10330428900450144256008) (lf 10330428900450144256008)) (node (lf 532543) (lf 936823494652854280) (lf 532543) (lf 532543)) (lf 66528037642343) (lf 3162411)) (node (node (lf 270353) (lf 860264503768612872) (lf 270353) (lf 270353)) (node (lf 128657491869899) (lf 7748461254658811691028) (lf 128657491869899) (lf 128657491869899)) (lf 111225898279995991998988336) (lf 3178845))) (node (node (node (lf 756683911430455428) (lf 9150539902853831098384) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1433647) (lf 882810541734133802) (lf 1433647) (lf 1433647)) (node (lf 134704470319301) (lf 990893079265738800) (lf 134704470319301) (lf 134704470319301)) (lf 16980599019)) (node (node (lf 936828446616682632) (lf 105564793733166) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 66524816023607) (lf 936857580520210502) (lf 66524816023607) (lf 66524816023607)) (node (lf 14832771233) (lf 9002902928456405270596) (lf 14832771233) (lf 14832771233)) (lf 17249050817)) (node (node (lf 33537050976269) (lf 131954281152576) (lf 33537050976269) (lf 33537050976269)) (node (lf 106115557171361) (lf 7231790286609372577804) (lf 106115557171361) (lf 106115557171361)) (lf 16846266603) (lf 3277117)) (node (node (lf 30239724199943) (lf 936823495659749384) (lf 30239724199943) (lf 30239724199943)) (node (lf 131405532717255) (lf 8707754996888236507156) (lf 131405532717255) (lf 131405532717255)) (lf 16577896691) (lf 3178861))))) (node (node (node (node (node (lf 90117) (lf 3375473) (lf 90117) (lf 90117)) (node (lf 10847144912192706764806) (lf 74773770788872) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 1071971074416623758) (lf 8707800032884510294036) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 16577880243)) (node (node (lf 5033271307) (lf 92369446043676) (lf 5033271307) (lf 5033271307)) (node (lf 61026049810471) (lf 93465468461098) (lf 61026049810471) (lf 61026049810471)) (node (lf 134705007206549) (lf 891816085010481200) (lf 134705007206549) (lf 134705007206549)) (lf 16846250203)) (node (node (lf 1812111379) (lf 102266258800686) (lf 1812111379) (lf 1812111379)) (node (lf 8120639529) (lf 108858631249990) (lf 8120639529) (lf 8120639529)) (node (lf 140752254009504) (lf 945863680867319876) (lf 140752254009504) (lf 140752254009504)) (lf 17248952513)) (node (node (lf 85837127663781805736280076) (lf 8855392024062220468288) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1153027620231151776) (lf 7231871351402665394188) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 16846250187) (lf 3473729))) (node (node (node (lf 4630585349) (lf 3375485) (lf 4630585349) (lf 4630585349)) (node (lf 7046766631) (lf 936825694683004940) (lf 7046766631) (lf 7046766631)) (node (lf 12470404365078758055954) (lf 7231952430489609371686) (lf 12470404365078758055954) (lf 12470404365078758055954)) (lf 136905641205973)) (node (node (lf 9887580933094851559428) (lf 116558702215196) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 62125695688721) (lf 6980100144) (lf 62125695688721) (lf 62125695688721)) (node (lf 135254360244374) (lf 108858631045168) (lf 135254360244374) (lf 135254360244374)) (lf 114852675792889672121417788)) (node (node (lf 5704491029) (lf 105565330604086) (lf 5704491029) (lf 5704491029)) (node (lf 103916399648939) (lf 990907373118521426) (lf 103916399648939) (lf 103916399648939)) (lf 1876069) (lf 3326221)) (node (node (lf 121508719730829) (lf 138552693194836) (lf 121508719730829) (lf 121508719730829)) (node (lf 1468229559387742214) (lf 891789699013197836) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 16980484325) (lf 3162443))) (node (node (node (lf 4764803079) (lf 7822176171160722800656) (lf 4764803079) (lf 4764803079)) (node (lf 101166412513416) (lf 860290892853379092) (lf 101166412513416) (lf 101166412513416)) (node (lf 1089988771796639890) (lf 909820588183650346) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 16712130743)) (node (node (lf 9731956871) (lf 9297942731852075089960) (lf 9731956871) (lf 9731956871)) (node (lf 133603213631667) (lf 882806688410271800) (lf 133603213631667) (lf 133603213631667)) (node (lf 138003542139035) (lf 1098999263142838320) (lf 138003542139035) (lf 138003542139035)) (lf 9445872513900345000124)) (node (node (lf 12282159239) (lf 1687630) (lf 12282159239) (lf 12282159239)) (node (lf 1423205656064114716) (lf 666607514862911496) (lf 1423205656064114716) (lf 1423205656064114716)) (lf 7449944167) (lf 3522847)) (node (node (lf 1269911) (lf 9298122896727891165262) (lf 1269911) (lf 1269911)) (node (lf 13960265864) (lf 882786895388868628) (lf 13960265864) (lf 13960265864)) (lf 16040714415) (lf 3277139))) (node (node (node (lf 1140924423) (lf 7822284257551779889168) (lf 1140924423) (lf 1140924423)) (node (lf 1053944579064422538) (lf 105014500917286) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 6241820693) (lf 846774590507466800) (lf 6241820693) (lf 6241820693)) (lf 140754200477940)) (node (node (lf 44533509398537) (lf 113260972589096) (lf 44533509398537) (lf 44533509398537)) (node (lf 135802102669491) (lf 945863680263340100) (lf 135802102669491) (lf 135802102669491)) (node (lf 139103053766869) (lf 7674755362948341383224) (lf 139103053766869) (lf 139103053766869)) (lf 2023615)) (node (node (lf 12550643867) (lf 138550679928886) (lf 12550643867) (lf 12550643867)) (node (lf 1564859) (lf 7231952413996934955016) (lf 1564859) (lf 1564859)) (lf 13282160193960349040680) (lf 3506479)) (node (node (lf 1319069) (lf 860280996443275272) (lf 1319069) (lf 1319069)) (node (lf 1695823) (lf 7674692292762348781588) (lf 1695823) (lf 1695823)) (lf 132507124990160) (lf 3318163)))) (node (node (node (node (lf 155659) (lf 3539313) (lf 155659) (lf 155659)) (node (lf 127005875314855) (lf 1098953083654496264) (lf 127005875314855) (lf 127005875314855)) (node (lf 184723389923344) (lf 9002956945263654748180) (lf 184723389923344) (lf 184723389923344)) (lf 9224480056519836713138)) (node (node (lf 9597722763) (lf 102265050841116) (lf 9597722763) (lf 9597722763)) (node (lf 131403384971431) (lf 101161445556272) (lf 131403384971431) (lf 131403384971431)) (node (lf 1098999269653364884) (lf 103361072824368) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 2072701)) (node (node (lf 10134659219) (lf 8855301942174068244526) (lf 10134659219) (lf 10134659219)) (node (lf 136902151184553) (lf 1098987168514957382) (lf 136902151184553) (lf 136902151184553)) (node (lf 942181) (lf 1098986069003403332) (lf 942181) (lf 942181)) (lf 3219847)) (node (node (lf 103914386186389) (lf 9150548936441364922432) (lf 103914386186389) (lf 103914386186389)) (node (lf 178126521409540) (lf 846753699786522636) (lf 178126521409540) (lf 178126521409540)) (lf 1941613) (lf 3178821))) (node (node (node (lf 172037) (lf 3506557) (lf 172037) (lf 172037)) (node (lf 57727112241161) (lf 76972794044428) (lf 57727112241161) (lf 57727112241161)) (node (lf 120410953392339) (lf 7748515307749944885286) (lf 120410953392339) (lf 120410953392339)) (lf 1135043461982863572)) (node (node (lf 1206980094371930116) (lf 8043708243428550230044) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 62126769446929) (lf 134148203995184) (lf 62126769446929) (lf 62126769446929)) (node (lf 991319) (lf 111057654333488) (lf 991319) (lf 991319)) (lf 139105067180253)) (node (node (lf 85771907383428) (lf 136351656640566) (lf 85771907383428) (lf 85771907383428)) (node (lf 138001260044443) (lf 1098993770618060882) (lf 138001260044443) (lf 138001260044443)) (lf 860261) (lf 3522833)) (node (node (lf 8117414157133615939724) (lf 138552827412566) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 13893165191) (lf 7453232284685629177876) (lf 13893165191) (lf 13893165191)) (lf 7584211047) (lf 3342667))) (node (node (node (lf 4764917767) (lf 95667175669776) (lf 4764917767) (lf 4764917767)) (node (lf 32438747488267) (lf 891794096455729172) (lf 32438747488267) (lf 32438747488267)) (node (lf 6241820755) (lf 1098971775351783466) (lf 6241820755) (lf 6241820755)) (lf 16577781943)) (node (node (lf 13892706443) (lf 116559507521576) (lf 13892706443) (lf 13892706443)) (node (lf 133053390700723) (lf 882810542942093372) (lf 133053390700723) (lf 133053390700723)) (node (lf 1126020867820241050) (lf 7231970451485188653106) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 1056863)) (node (node (lf 1543675913) (lf 1966192) (lf 1543675913) (lf 1543675913)) (node (lf 16980091067) (lf 6789149491433807593480) (lf 16980091067) (lf 16980091067)) (lf 6912794663) (lf 3260709)) (node (node (lf 1564823) (lf 8855401042256591503444) (lf 1564823) (lf 1564823)) (node (lf 1486237360290619402) (lf 945837291111579668) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 70926084186217) (lf 3211609))) (node (node (node (lf 92918464454791) (lf 117657408552976) (lf 92918464454791) (lf 92918464454791)) (node (lf 15906349197) (lf 891817740720455718) (lf 15906349197) (lf 15906349197)) (node (lf 64327672045637) (lf 1098976173398310960) (lf 64327672045637) (lf 64327672045637)) (lf 140754200477880)) (node (node (lf 79724190736521) (lf 136350717116456) (lf 79724190736521) (lf 79724190736521)) (node (lf 7010591510958326464662) (lf 107764958167108) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832803997) (lf 8707800052675719594040) (lf 14832803997) (lf 14832803997)) (lf 8658067569)) (node (node (lf 12550627467) (lf 7822284280641524072506) (lf 12550627467) (lf 12550627467)) (node (lf 35738222010417) (lf 936823496263729160) (lf 35738222010417) (lf 35738222010417)) (lf 1925227) (lf 3195187)) (node (node (lf 19596115972) (lf 801715506838388744) (lf 19596115972) (lf 19596115972)) (node (lf 100949364644900102929432590) (lf 7748515297854340235284) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1990771) (lf 3342691)))) (node (node (node (node (lf 1204357) (lf 3277173) (lf 1204357) (lf 1204357)) (node (lf 1035927981531660455) (lf 765688908842614796) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 16174948559) (lf 9003074038853966594068) (lf 16174948559) (lf 16174948559)) (lf 112434676557187077582389332)) (node (node (lf 11476787339) (lf 117658213859356) (lf 11476787339) (lf 11476787339)) (node (lf 1071961176664260750) (lf 107758515421232) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 5839151175) (lf 936856480001851440) (lf 5839151175) (lf 5839151175)) (lf 70926889558109)) (node (node (lf 12013723795) (lf 119858445107246) (lf 12013723795) (lf 12013723795)) (node (lf 136351858475176) (lf 111057654505546) (lf 136351858475176) (lf 136351858475176)) (node (lf 1594336947366314084) (lf 8707800060372300988486) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3326211)) (node (node (lf 88521223348365) (lf 119860592590926) (lf 88521223348365) (lf 88521223348365)) (node (lf 15369674949) (lf 1098955282677366796) (lf 15369674949) (lf 15369674949)) (lf 1639371844329750628) (lf 3293509))) (node (node (node (lf 10000343173) (lf 3441023) (lf 10000343173) (lf 10000343173)) (node (lf 3825541129) (lf 747678908379611156) (lf 3825541129) (lf 3825541129)) (node (lf 120410819158163) (lf 7674737338654227218470) (lf 120410819158163) (lf 120410819158163)) (lf 2023543)) (node (node (lf 10537279629) (lf 6715398561528040243240) (lf 10537279629) (lf 10537279629)) (node (lf 11216124835161333628944) (lf 891810589130145842) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 51133398278219) (lf 990906273405468720) (lf 51133398278219) (lf 51133398278219)) (lf 141304224653533)) (node (node (lf 954848892909928580) (lf 116560715481146) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9224227824150619963546) (lf 129749620686943) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 7852564549) (lf 3424537)) (node (node (lf 778273) (lf 138554572243056) (lf 778273) (lf 778273)) (node (lf 1035945575865442438) (lf 765693303735009300) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 16175194347) (lf 3178833))) (node (node (node (lf 11208302727) (lf 9150368766067990708240) (lf 11208302727) (lf 11208302727)) (node (lf 1342130966965346314) (lf 945837291984273428) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 51132995625029) (lf 7674728333653995716650) (lf 51132995625029) (lf 51132995625029)) (lf 8121147509)) (node (node (lf 7600842263877932630150) (lf 7084369471799921393704) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1499191) (lf 105015977771068) (lf 1499191) (lf 1499191)) (node (lf 68725718605853) (lf 846777891995222072) (lf 68725718605853) (lf 68725718605853)) (lf 115457138689183988937637950)) (node (node (lf 172041) (lf 138552693194836) (lf 172041) (lf 172041)) (node (lf 16980091037) (lf 801715503818473480) (lf 16980091037) (lf 16980091037)) (lf 16577781927) (lf 3211559)) (node (node (lf 270365) (lf 9298276037806919712880) (lf 270365) (lf 270365)) (node (lf 129207314800843) (lf 1098959680723877908) (lf 129207314800843) (lf 129207314800843)) (lf 70926084153393) (lf 3342681))) (node (node (node (lf 9731907717) (lf 138548129792016) (lf 9731907717) (lf 9731907717)) (node (lf 129754989936780) (lf 1062954526560845862) (lf 129754989936780) (lf 129754989936780)) (node (lf 121510330785989) (lf 909828284765110320) (lf 121510330785989) (lf 121510330785989)) (lf 8389615675)) (node (node (lf 114909770817677) (lf 9150666016837537234984) (lf 114909770817677) (lf 114909770817677)) (node (lf 9076653868811560468630) (lf 1098986074036666436) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778327) (lf 7305793462074738245692) (lf 778327) (lf 778327)) (lf 8657969217)) (node (node (lf 1286173) (lf 113262583201856) (lf 1286173) (lf 1286173)) (node (lf 96718788228421268288241696) (lf 6124985642184786214924) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 7449960491) (lf 3506487)) (node (node (lf 19596607492) (lf 891817738707189768) (lf 19596607492) (lf 19596607492)) (node (lf 114912858300559) (lf 9002893894868871446548) (lf 114912858300559) (lf 114912858300559)) (lf 8255332403) (lf 3260777)))) (node (node (node (node (lf 80273610948740) (lf 3449251) (lf 80273610948740) (lf 80273610948740)) (node (lf 1384489) (lf 882810539720867852) (lf 1384489) (lf 1384489)) (node (lf 1974481) (lf 882796790993518630) (lf 1974481) (lf 1974481)) (lf 136905641320661)) (node (node (lf 13624500363) (lf 7822257242551085383708) (lf 13624500363) (lf 13624500363)) (node (lf 26941189333009) (lf 114354578513968) (lf 26941189333009) (lf 26941189333009)) (node (lf 135804116066455) (lf 1062957271447273520) (lf 135804116066455) (lf 135804116066455)) (lf 68726792364093)) (node (node (lf 14161436819) (lf 8855392014166615818286) (lf 14161436819) (lf 14161436819)) (node (lf 33539064487979) (lf 990906273606893648) (lf 33539064487979) (lf 33539064487979)) (lf 1925351) (lf 3293449)) (node (node (lf 121506840682637) (lf 117661971955796) (lf 121506840682637) (lf 121506840682637)) (node (lf 1630279) (lf 7674728317161321299980) (lf 1630279) (lf 1630279)) (lf 16175177963) (lf 3227975))) (node (node (node (lf 13221666949) (lf 6420223621556246741008) (lf 13221666949) (lf 13221666949)) (node (lf 101716168335497) (lf 860285395295158292) (lf 101716168335497) (lf 101716168335497)) (node (lf 133605092909203) (lf 8707800042780114944038) (lf 133605092909203) (lf 133605092909203)) (lf 7986667575)) (node (node (lf 3154255887) (lf 7600842277067709333544) (lf 3154255887) (lf 3154255887)) (node (lf 1378133375436873746) (lf 97863514972210) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 138003542139091) (lf 990907372917112880) (lf 138003542139091) (lf 138003542139091)) (lf 139104664395965)) (node (node (lf 712727) (lf 116561118134336) (lf 712727) (lf 712727)) (node (lf 68723839311931) (lf 6124949611188743929864) (lf 68723839311931) (lf 68723839311931)) (lf 15906676933) (lf 3522845)) (node (node (lf 1319067) (lf 9298113889528636407886) (lf 1319067) (lf 1319067)) (node (lf 14027366537) (lf 8707628896098669903892) (lf 14027366537) (lf 14027366537)) (lf 16040943823) (lf 3342673))) (node (node (node (lf 11208417415) (lf 117657408552976) (lf 11208417415) (lf 11208417415)) (node (lf 12550758539) (lf 81370840555540) (lf 12550758539) (lf 12550758539)) (node (lf 46734814781461) (lf 7674755355251759988778) (lf 46734814781461) (lf 46734814781461)) (lf 8121032761)) (node (node (lf 26939175837705) (lf 7822284270745919422504) (lf 26939175837705) (lf 26939175837705)) (node (lf 30239992635415) (lf 909834883244310596) (lf 30239992635415) (lf 30239992635415)) (node (lf 12839492372788973043740) (lf 882806689014251576) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 2105535)) (node (node (lf 3959660571) (lf 116560447045686) (lf 3959660571) (lf 3959660571)) (node (lf 516155) (lf 990866690986606600) (lf 516155) (lf 516155)) (lf 66528037642341) (lf 3195179)) (node (node (lf 532513) (lf 630578720997998600) (lf 532513) (lf 532513)) (node (lf 119860593516682) (lf 9002839851673342902292) (lf 119860593516682) (lf 119860593516682)) (lf 111225898279995991730552880) (lf 3244381))) (node (node (node (lf 1138699) (lf 9298113855443775946768) (lf 1138699) (lf 1138699)) (node (lf 26941189349415) (lf 882798991828877354) (lf 26941189349415) (lf 26941189349415)) (node (lf 117112149942421) (lf 101162049536048) (lf 117112149942421) (lf 117112149942421)) (lf 16980599003)) (node (node (lf 936836693155233932) (lf 1425454) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 3825655849) (lf 945864786217418822) (lf 3825655849) (lf 3825655849)) (node (lf 17248690337) (lf 909834883848290372) (lf 17248690337) (lf 17248690337)) (lf 17249018097)) (node (node (lf 51129237020685) (lf 136352327729216) (lf 51129237020685) (lf 51129237020685)) (node (lf 141300197728441) (lf 7305577262904345001996) (lf 141300197728441) (lf 141300197728441)) (lf 15906726091) (lf 3350935)) (node (node (lf 56628540203047) (lf 945860934235734024) (lf 56628540203047) (lf 56628540203047)) (node (lf 113813078204559) (lf 9002902902068126203924) (lf 113813078204559) (lf 113813078204559)) (lf 16846332147) (lf 3195245))))) (node (node (node (node (node (lf 155653) (lf 3408241) (lf 155653) (lf 155653)) (node (lf 100617059377319) (lf 1062954524547579912) (lf 100617059377319) (lf 100617059377319)) (node (lf 1712209) (lf 9002947938064399990804) (lf 1712209) (lf 1712209)) (lf 16846315731)) (node (node (lf 2885804043) (lf 92369446043676) (lf 2885804043) (lf 2885804043)) (node (lf 91277957943850287122169870) (lf 1098983323848310826) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 134704470204565) (lf 909830483788398640) (lf 134704470204565) (lf 134704470204565)) (lf 16846250171)) (node (node (lf 3422724115) (lf 105564793733166) (lf 3422724115) (lf 3422724115)) (node (lf 106115288719529) (lf 1062958376529264710) (lf 106115288719529) (lf 106115288719529)) (node (lf 17181573280) (lf 9002956971651933814852) (lf 17181573280) (lf 17181573280)) (lf 2105537)) (node (node (lf 85837127663780156267462668) (lf 9150539929242110165056) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1153027620231119008) (lf 7305658327697637818380) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 16846250155) (lf 3506497))) (node (node (node (lf 1409392645) (lf 3391869) (lf 1409392645) (lf 1409392645)) (node (lf 26940786663433) (lf 945832893937762316) (lf 26940786663433) (lf 26940786663433)) (node (lf 12470512451469814947858) (lf 828753597881057318) (lf 12470512451469814947858) (lf 12470512451469814947858)) (lf 139104664461525)) (node (node (lf 1206973497100812292) (lf 117658213859356) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 35737416572945) (lf 129755190755376) (lf 35737416572945) (lf 35737416572945)) (node (lf 1108003719927611542) (lf 1062958370958917680) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 139105067245805)) (node (node (lf 10182981046450943836164) (lf 1490998) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 103916399648923) (lf 115461539561554) (lf 103916399648923) (lf 103916399648923)) (lf 7315726437) (lf 3375377)) (node (node (lf 6936696433977169445004) (lf 119861129461846) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12027736550504854511622) (lf 747678905225494548) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 1135039063399416036) (lf 3195211))) (node (node (node (lf 2617368583) (lf 8855193839290336739344) (lf 2617368583) (lf 2617368583)) (node (lf 101166412513416) (lf 882810540257738772) (lf 101166412513416) (lf 101166412513416)) (node (lf 1089990970819895442) (lf 936842186350526506) (lf 1089990970819895442) (lf 1089990970819895442)) (lf 16577880279)) (node (node (lf 11745239183) (lf 100066832859176) (lf 11745239183) (lf 11745239183)) (node (lf 133602945163411) (lf 105015709335608) (lf 133602945163411) (lf 133602945163411)) (node (lf 138003407855771) (lf 129749620686896) (lf 138003407855771) (lf 138003407855771)) (lf 9445872513899808129212)) (node (node (lf 14429642887) (lf 1736788) (lf 14429642887) (lf 14429642887)) (node (lf 1423205656265465884) (lf 6936642379230459625480) (lf 1423205656265465884) (lf 1423205656265465884)) (lf 7986815079) (lf 3178789)) (node (node (lf 1269903) (lf 9150566958536455831630) (lf 1269903) (lf 1269903)) (node (lf 13960249480) (lf 891794094777827348) (lf 13960249480) (lf 13960249480)) (lf 8855513644349823500462) (lf 3293523))) (node (node (node (lf 1140924421) (lf 7896071233846752313360) (lf 1140924421) (lf 1140924421)) (node (lf 12684976269) (lf 860288695038050342) (lf 12684976269) (lf 12684976269)) (node (lf 7852433477) (lf 882803388063301680) (lf 7852433477) (lf 7852433477)) (lf 1153058410315284664)) (node (node (lf 82208726765350394861289480) (lf 116559507521576) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 101717107859607) (lf 990899682979577924) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733455517) (lf 8707773031077955321912) (lf 121510733455517) (lf 121510733455517)) (lf 1958079)) (node (node (lf 14698127515) (lf 8855392018564662329398) (lf 14698127515) (lf 14698127515)) (node (lf 1564855) (lf 7674674271766769500168) (lf 1564855) (lf 1564855)) (lf 13282196222757368004648) (lf 3211569)) (node (node (lf 12953329809) (lf 105012487651336) (lf 12953329809) (lf 12953329809)) (node (lf 44535523139655) (lf 7748479269057321205780) (lf 44535523139655) (lf 44535523139655)) (lf 1153054011731837136) (lf 3514795)))) (node (node (node (node (lf 1161938600137375748) (lf 3424627) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 100617059360903) (lf 860268902083624972) (lf 100617059360903) (lf 100617059360903)) (node (lf 1513271052884099088) (lf 9003001981259928535060) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 2007157)) (node (node (lf 10403029131) (lf 105563585773596) (lf 10403029131) (lf 10403029131)) (node (lf 131403384971407) (lf 105015977410608) (lf 131403384971407) (lf 131403384971407)) (node (lf 1098995421161226388) (lf 1098981670956531760) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 68727732084845)) (node (node (lf 10403094675) (lf 9150449847353957941294) (lf 10403094675) (lf 10403094675)) (node (lf 105565532897448) (lf 936859779543466058) (lf 105565532897448) (lf 105565532897448)) (node (lf 876647) (lf 9003074065242245660740) (lf 876647) (lf 876647)) (lf 3285391)) (node (node (lf 121506572230805) (lf 9150666030031676768320) (lf 121506572230805) (lf 121506572230805)) (node (lf 178127595151364) (lf 936825693676109836) (lf 178127595151364) (lf 178127595151364)) (lf 68727060930667) (lf 3195205))) (node (node (node (lf 4630683653) (lf 3539325) (lf 4630683653) (lf 4630683653)) (node (lf 3825606697) (lf 1062926485121916940) (lf 3825606697) (lf 3825606697)) (node (lf 133605092925651) (lf 882796793409601574) (lf 133605092925651) (lf 133605092925651)) (lf 1117027414004498644)) (node (node (lf 9731940491) (lf 9298113862040845713436) (lf 9731940491) (lf 9731940491)) (node (lf 11215908654132681310224) (lf 882810542271004722) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 991317) (lf 1062960569982206000) (lf 991317) (lf 991317)) (lf 139105067180221)) (node (node (lf 954848892909928580) (lf 138550679928886) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 7010609527555859234970) (lf 120959097700444) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 7852630117) (lf 3178773)) (node (node (lf 8117414155484147122316) (lf 131956025983066) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15503909063) (lf 7674593213570546450452) (lf 15503909063) (lf 15503909063)) (lf 7584211023) (lf 3359055))) (node (node (node (lf 4765048839) (lf 7822203192758487072784) (lf 4765048839) (lf 4765048839)) (node (lf 1342104577880973322) (lf 909808494965243924) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 5704933445) (lf 7453313361573549899818) (lf 5704933445) (lf 5704933445)) (lf 16577650871)) (node (node (lf 11745222791) (lf 117659019165736) (lf 11745222791) (lf 11745222791)) (node (lf 133053122240658) (lf 882808887433527356) (lf 133053122240658) (lf 133053122240658)) (node (lf 1126020867820175514) (lf 7305757431078695960632) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 1007711)) (node (node (lf 188437) (lf 2031736) (lf 188437) (lf 188437)) (node (lf 12953559197) (lf 747672311913824264) (lf 12953559197) (lf 12953559197)) (lf 16040911047) (lf 3309861)) (node (node (lf 1564815) (lf 9298122900026426048596) (lf 1564815) (lf 1564815)) (node (lf 1486246156383641610) (lf 990873288056373268) (lf 1486246156383641610) (lf 1486246156383641610)) (lf 62129722695761) (lf 3227993))) (node (node (node (lf 9731907719) (lf 119856431841296) (lf 9731907719) (lf 9731907719)) (node (lf 12617859212) (lf 936853736994242598) (lf 12617859212) (lf 12617859212)) (node (lf 51132995510293) (lf 846777889042399280) (lf 51132995510293) (lf 51132995510293)) (lf 140754200461496)) (node (node (lf 114908697059469) (lf 138549740404776) (lf 114908697059469) (lf 114908697059469)) (node (lf 9076653869361651925158) (lf 107759119622212) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16980353181) (lf 9002947957855609290808) (lf 16980353181) (lf 16980353181)) (lf 8658067521)) (node (node (lf 14698111115) (lf 113262180548666) (lf 14698111115) (lf 14698111115)) (node (lf 70922862534705) (lf 990866691792273416) (lf 70922862534705) (lf 70922862534705)) (lf 8255283307) (lf 3227955)) (node (node (lf 19596607528) (lf 860288693024784392) (lf 19596607528) (lf 19596607528)) (node (lf 100949364644899552838074382) (lf 8117450179329202356244) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 7852679251) (lf 3178857)))) (node (node (node (node (lf 1138823) (lf 3309941) (lf 1138823) (lf 1138823)) (node (lf 1035923583082487942) (lf 105012756086796) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14027448465) (lf 7231889380094826070054) (lf 14027448465) (lf 14027448465)) (lf 13724918087124272316500)) (node (node (lf 13624270987) (lf 131951865233436) (lf 13624270987) (lf 13624270987)) (node (lf 1071961176664227982) (lf 108864469516336) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 135804116164807) (lf 945863679390810160) (lf 135804116164807) (lf 135804116164807)) (lf 68727329366109)) (node (node (lf 14161207443) (lf 131953073193006) (lf 14161207443) (lf 14161207443)) (node (lf 1116998273120780456) (lf 1062960569982378058) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1892581) (lf 9002956972751445442630) (lf 1892581) (lf 1892581)) (lf 3350935)) (node (node (lf 103914654638229) (lf 131955220676686) (lf 103914654638229) (lf 103914654638229)) (node (lf 14295801989) (lf 7674674273965792755724) (lf 14295801989) (lf 14295801989)) (lf 1639378441600868458) (lf 3342661))) (node (node (node (lf 13221568645) (lf 3506559) (lf 13221568645) (lf 13221568645)) (node (lf 7046897705) (lf 860280997248581652) (lf 7046897705) (lf 7046897705)) (node (lf 133604958691475) (lf 8707755006783841157158) (lf 133604958691475) (lf 133604958691475)) (lf 8121147447)) (node (node (lf 10537246853) (lf 6862972514117985091624) (lf 10537246853) (lf 10537246853)) (node (lf 1466419) (lf 936846585403932722) (lf 1466419) (lf 1466419)) (node (lf 104576584825608357357961242) (lf 114356189265968) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 141304224653501)) (node (node (lf 116558702747780) (lf 131953878499386) (lf 116558702747780) (lf 116558702747780)) (node (lf 9224227823600260169882) (lf 134153237332072) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 958565) (lf 3490073)) (node (node (lf 221199) (lf 138555109113976) (lf 221199) (lf 221199)) (node (lf 14027382981) (lf 6936741465019331723284) (lf 14027382981) (lf 14027382981)) (lf 16175194343) (lf 3211601))) (node (node (node (lf 13355786375) (lf 105562780467216) (lf 13355786375) (lf 13355786375)) (node (lf 12550791339) (lf 990896931314827284) (lf 12550791339) (lf 12550791339)) (node (lf 64327672045651) (lf 882798992432857130) (lf 64327672045651) (lf 64327672045651)) (lf 8121131113)) (node (node (lf 1187857) (lf 9150404808059149271080) (lf 1187857) (lf 1187857)) (node (lf 31339772796967) (lf 891820491177246788) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725718556701) (lf 9002857885863061717048) (lf 68725718556701) (lf 68725718556701)) (lf 2105595)) (node (node (lf 466965) (lf 131955757547606) (lf 466965) (lf 466965)) (node (lf 1135012671898730652) (lf 828737101985349640) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 15503777959) (lf 3309863)) (node (node (lf 2214830097) (lf 107764958093380) (lf 2214830097) (lf 2214830097)) (node (lf 129206509461643) (lf 6936804515414115024916) (lf 129206509461643) (lf 129206509461643)) (lf 62129454063665) (lf 3391835))) (node (node (node (lf 11342520453) (lf 7896161305839299887120) (lf 11342520453) (lf 11342520453)) (node (lf 129754989936780) (lf 1098983323579875366) (lf 129754989936780) (lf 129754989936780)) (node (lf 134705007206611) (lf 936849882931986480) (lf 134705007206611) (lf 134705007206611)) (lf 8255332411)) (node (node (lf 720655664502898824) (lf 100067235512366) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1515577) (lf 1098986069003329604) (lf 1515577) (lf 1515577)) (node (lf 778319) (lf 7748515319844572790844) (lf 778319) (lf 778319)) (lf 17249050873)) (node (node (lf 15944730714125) (lf 116561118134336) (lf 15944730714125) (lf 15944730714125)) (node (lf 96718788228421268288176160) (lf 666609713886167052) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 7181262891) (lf 3359035)) (node (node (lf 1368103) (lf 891787499385962504) (lf 1368103) (lf 1368103)) (node (lf 131405666967751) (lf 7453376399873705295892) (lf 131405666967751) (lf 131405666967751)) (lf 7718199347) (lf 3309929)))) (node (node (node (node (lf 1089541) (lf 3539321) (lf 1089541) (lf 1089541)) (node (lf 3288670247) (lf 882782499154460684) (lf 3288670247) (lf 3288670247)) (node (lf 1712273) (lf 936839987327270950) (lf 1712273) (lf 1712273)) (lf 139104664576213)) (node (node (lf 7453250302387237781643) (lf 105563585773596) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 62125695688745) (lf 114355585286192) (lf 62125695688745) (lf 62125695688745)) (node (lf 135254360342726) (lf 1098986069003108400) (lf 135254360342726) (lf 135254360342726)) (lf 114852675792889672658419804)) (node (node (lf 7748434236364146507923) (lf 8855401021365870575662) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 32439015923739) (lf 114356189388880) (lf 32439015923739) (lf 32439015923739)) (lf 1990887) (lf 3178765)) (node (node (lf 103914386137229) (lf 119860995244116) (lf 103914386137229) (lf 103914386137229)) (node (lf 1468229559387799623) (lf 882782499758440460) (lf 1468229559387799623) (lf 1468229559387799623)) (lf 16980484331) (lf 3260743))) (node (node (node (lf 882786900221427845) (lf 92368640737296) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 101166412513416) (lf 801722103908155412) (lf 101166412513416) (lf 101166412513416)) (node (lf 133605361344659) (lf 828755793683021866) (lf 133605361344659) (lf 133605361344659)) (lf 16712130803)) (node (node (lf 5301739535) (lf 7895990182247599030312) (lf 5301739535) (lf 5301739535)) (node (lf 1378164161762451474) (lf 1062954527366152242) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 121510733439131) (lf 1062964968028782640) (lf 121510733439131) (lf 121510733439131)) (lf 139104127525053)) (node (node (lf 5838921751) (lf 117660629778496) (lf 5838921751) (lf 5838921751)) (node (lf 68723570860061) (lf 6789032397843495747592) (lf 68723570860061) (lf 68723570860061)) (lf 16443547845) (lf 3359007)) (node (node (lf 1319063) (lf 8043744299713359953998) (lf 1319063) (lf 1319063)) (node (lf 13960265924) (lf 9002776801278559600660) (lf 13960265924) (lf 13960265924)) (lf 16040943791) (lf 3162451))) (node (node (node (lf 13355901063) (lf 131951059927056) (lf 13355901063) (lf 13355901063)) (node (lf 15772115115) (lf 1062954525352886292) (lf 15772115115) (lf 15772115115)) (node (lf 64327135158293) (lf 8707773023381373927466) (lf 64327135158293) (lf 64327135158293)) (lf 113643749955258445950943288)) (node (node (lf 44531361882121) (lf 7896071247040891846696) (lf 44531361882121) (lf 44531361882121)) (node (lf 65424633258023) (lf 936856487451033668) (lf 65424633258023) (lf 65424633258023)) (node (lf 14832853205) (lf 9002893914660080746552) (lf 14832853205) (lf 14832853205)) (lf 2056439)) (node (node (lf 6107144219) (lf 117659958689846) (lf 6107144219) (lf 6107144219)) (node (lf 516151) (lf 74773770403848) (lf 516151) (lf 516151)) (lf 66528037642281) (lf 3244331)) (node (node (lf 4362346513) (lf 860268901815189512) (lf 4362346513) (lf 4362346513)) (node (lf 128656686538890) (lf 7231970434992514236436) (lf 128656686538890) (lf 128656686538890)) (lf 132507192107217) (lf 3277149))) (node (node (node (lf 1006739467) (lf 8855401004873196158992) (lf 1006739467) (lf 1006739467)) (node (lf 26941189316623) (lf 891806191083634730) (lf 26941189316623) (lf 26941189316623)) (node (lf 134704470319253) (lf 1062950674377408560) (lf 134704470319253) (lf 134704470319253)) (lf 16980598971)) (node (node (lf 936836693155233928) (lf 116559910174766) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 8120639543) (lf 945864779774967878) (lf 8120639543) (lf 8120639543)) (node (lf 17181671632) (lf 936856481612562500) (lf 17181671632) (lf 17181671632)) (lf 2105593)) (node (node (lf 51131384569877) (lf 138551351017536) (lf 51131384569877) (lf 51131384569877)) (node (lf 869299194305118368) (lf 7748299120674179547148) (lf 869299194305118368) (lf 869299194305118368)) (lf 15906726059) (lf 3375425)) (node (node (lf 10846928735012546469894) (lf 945830694914506760) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 1071971074416656582) (lf 8707773011286746021908) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 16443662547) (lf 3244397))))) (node (node (node (node (node (lf 90119) (lf 3457393) (lf 90119) (lf 90119)) (node (lf 127005338443943) (lf 1062924286098661384) (lf 127005338443943) (lf 127005338443943)) (node (lf 62127843434513) (lf 8117513229723985657876) (lf 62127843434513) (lf 62127843434513)) (lf 16846315699)) (node (node (lf 2885902347) (lf 95667980976156) (lf 2885902347) (lf 2885902347)) (node (lf 91277957943850287122137102) (lf 101159298072624) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1098999269653364932) (lf 945859281344233520) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 16846119099)) (node (node (lf 5570207763) (lf 7822284274044454305838) (lf 5570207763) (lf 5570207763)) (node (lf 136902151184567) (lf 1062958370959122502) (lf 136902151184567) (lf 136902151184567)) (node (lf 843877) (lf 9003002007648207601732) (lf 843877) (lf 843877)) (lf 3162371)) (node (node (lf 85837127663781805736230924) (lf 9298113881832055013440) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1613893) (lf 7231889365801174908940) (lf 1613893) (lf 1613893)) (lf 15772246187) (lf 3522881))) (node (node (node (lf 106501) (lf 3416479) (lf 106501) (lf 106501)) (node (lf 57727649128487) (lf 990868890211549196) (lf 57727649128487) (lf 57727649128487)) (node (lf 12470512453668838203410) (lf 7231970444888118886438) (lf 12470512453668838203410) (lf 12470512453668838203410)) (lf 9298276040563618513108)) (node (node (lf 1206980094371930122) (lf 131951865233436) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 62126769446953) (lf 129749620613168) (lf 62126769446953) (lf 62126769446953)) (node (lf 8120885333) (lf 1098987168514752560) (lf 8120885333) (lf 8120885333)) (lf 139105067245789)) (node (node (lf 117108525670547) (lf 116560447045686) (lf 117108525670547) (lf 117108525670547)) (node (lf 138001394393259) (lf 115455701016658) (lf 138001394393259) (lf 138001394393259)) (lf 7852597349) (lf 3457297)) (node (node (lf 8117288054694580748428) (lf 131955757547606) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 14430101703) (lf 6936723450620822208532) (lf 14430101703) (lf 14430101703)) (lf 1957999) (lf 3244363))) (node (node (node (lf 4764852231) (lf 9150341744470226436112) (lf 4764852231) (lf 4764852231)) (node (lf 12349415560) (lf 882786897200971796) (lf 12349415560) (lf 12349415560)) (node (lf 1089990970954113170) (lf 93465468076074) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 16577880247)) (node (node (lf 13892722831) (lf 105564391079976) (lf 13892722831) (lf 13892722831)) (node (lf 133603213598867) (lf 101162049855544) (lf 133603213598867) (lf 133603213598867)) (node (lf 1126020867820241098) (lf 134148204068912) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 9335178535360133824700)) (node (node (lf 14429905047) (lf 1753174) (lf 14429905047) (lf 14429905047)) (node (lf 12953559227) (lf 9002677715489687502856) (lf 12953559227) (lf 12953559227)) (lf 7047274567) (lf 3195173)) (node (node (lf 1564827) (lf 9298140911126400680014) (lf 1564827) (lf 1564827)) (node (lf 1663051) (lf 909808493555744788) (lf 1663051) (lf 1663051)) (lf 1974385) (lf 3342675))) (node (node (node (lf 2751602697) (lf 8855301925681393827856) (lf 2751602697) (lf 2751602697)) (node (lf 15906349227) (lf 882810541465698342) (lf 15906349227) (lf 15906349227)) (node (lf 5704818709) (lf 936846584397054000) (lf 5704818709) (lf 5704818709)) (lf 1153058410315284664)) (node (node (lf 82209907429036952849072140) (lf 117659019165736) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 135802102669479) (lf 990899676537126980) (lf 135802102669479) (lf 135802102669479)) (node (lf 139103053766813) (lf 8117504242315940200504) (lf 139103053766813) (lf 139103053766813)) (lf 1153058960071049406)) (node (node (lf 12550627475) (lf 9298276005921082507318) (lf 12550627475) (lf 12550627475)) (node (lf 1564847) (lf 828737105206640648) (lf 1564847) (lf 1564847)) (lf 13282196226605860044840) (lf 3244337)) (node (node (lf 1319057) (lf 74773166424072) (lf 1319057) (lf 1319057)) (node (lf 61028197556239) (lf 846758100785922068) (lf 61028197556239) (lf 61028197556239)) (lf 140753663541456) (lf 3162467)))) (node (node (node (node (lf 1106053) (lf 3178869) (lf 1106053) (lf 1106053)) (node (lf 127005875364007) (lf 666609717040283660) (lf 127005875364007) (lf 127005875364007)) (node (lf 1513271052884099088) (lf 1062930883168501780) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 68727597867123)) (node (node (lf 11476770955) (lf 1277980) (lf 11476770955) (lf 11476770955)) (node (lf 855780147877691534) (lf 107756703440944) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1098999269653250196) (lf 891820483057057840) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 68727732084829)) (node (node (lf 12013707411) (lf 116559910174766) (lf 12013707411) (lf 12013707411)) (node (lf 1116998273120780456) (lf 990902975072010314) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 942183) (lf 7674755370644922777670) (lf 942183) (lf 942183)) (lf 3293443)) (node (node (lf 103914386186381) (lf 116562057658446) (lf 103914386186381) (lf 103914386186381)) (node (lf 1459221260487139332) (lf 990868890009862156) (lf 1459221260487139332) (lf 1459221260487139332)) (lf 68727060930661) (lf 3227973))) (node (node (node (lf 565253) (lf 3359103) (lf 565253) (lf 565253)) (node (lf 3288670217) (lf 1098983321835044876) (lf 3288670217) (lf 3288670217)) (node (lf 118211795902611) (lf 8707745999584586399782) (lf 118211795902611) (lf 118211795902611)) (lf 1135041812513980628)) (node (node (lf 10537246859) (lf 8043744272225569259548) (lf 10537246859) (lf 10537246859)) (node (lf 11216124835161333678120) (lf 882803389875388466) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 189124053745748) (lf 1098989367538040880) (lf 189124053745748) (lf 189124053745748)) (lf 141304224719085)) (node (node (lf 116558702747794) (lf 105565599039546) (lf 116558702747794) (lf 116558702747794)) (node (lf 9224227824150620029098) (lf 120953259155548) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 7315693637) (lf 3277077)) (node (node (lf 8117414157133615890572) (lf 136354072559706) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 14430036103) (lf 8707610881700160389140) (lf 14430036103) (lf 14430036103)) (lf 7584210991) (lf 3490127))) (node (node (node (lf 9597689991) (lf 7895990169053459496976) (lf 9597689991) (lf 9597689991)) (node (lf 1342130966965370923) (lf 936830092729516052) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 7852433491) (lf 7305793452179133595690) (lf 7852433491) (lf 7852433491)) (lf 9150697582724241866934)) (node (node (lf 13892706439) (lf 131952670539816) (lf 13892706439) (lf 13892706439)) (node (lf 133053390676114) (lf 891816086688284732) (lf 133053390676114) (lf 133053390676114)) (node (lf 1126020317460381850) (lf 7453331383668640809016) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 974943)) (node (node (lf 188425) (lf 2064508) (lf 188425) (lf 188425)) (node (lf 16980123837) (lf 765686706665242632) (lf 16980123837) (lf 16980123837)) (lf 16040911015) (lf 3326245)) (node (node (lf 855771900466610318) (lf 9150666041026793046100) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 1486246157188947978) (lf 81370840170516) (lf 1486246157188947978) (lf 1486246157188947978)) (lf 62129722695729) (lf 3277145))) (node (node (node (lf 11342520455) (lf 131951059927056) (lf 11342520455) (lf 11342520455)) (node (lf 15839232170) (lf 105014501376038) (lf 15839232170) (lf 15839232170)) (node (lf 64327672045589) (lf 882806686598234160) (lf 64327672045589) (lf 64327672045589)) (lf 8389615731)) (node (node (lf 88520417976457) (lf 8855392010868080934952) (lf 88520417976457) (lf 88520417976457)) (node (lf 9076653869361651925142) (lf 1062957277017636932) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1135028616763703452) (lf 9002956965054864048184) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 8658034801)) (node (node (lf 14698373275) (lf 9298113878533520130106) (lf 14698373275) (lf 14698373275)) (node (lf 96716463925156082222497824) (lf 1062924286098735112) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 7315742795) (lf 3359031)) (node (node (lf 160535408869380) (lf 882810539452432392) (lf 160535408869380) (lf 160535408869380)) (node (lf 114912858300615) (lf 882786897804951572) (lf 114912858300615) (lf 114912858300615)) (lf 7852679219) (lf 3211625)))) (node (node (node (node (lf 1204359) (lf 3342709) (lf 1204359) (lf 1204359)) (node (lf 1035927981128999046) (lf 860285394758287372) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 16174948559) (lf 828753594659766310) (lf 16174948559) (lf 16174948559)) (lf 13724936101522781798484)) (node (node (lf 11476885643) (lf 138548935098396) (lf 11476885643) (lf 11476885643)) (node (lf 8781505959233624260750) (lf 108858027065392) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 118211661586583) (lf 990899676335603760) (lf 118211661586583) (lf 118211661586583)) (lf 68727329366077)) (node (node (lf 12013756563) (lf 136351119769646) (lf 12013756563) (lf 12013756563)) (node (lf 136352328261800) (lf 1098989372571549770) (lf 136352328261800) (lf 136352328261800)) (node (lf 1925349) (lf 9003002015344788996178) (lf 1925349) (lf 1925349)) (lf 3178761)) (node (node (lf 121506840682645) (lf 136353267253326) (lf 121506840682645) (lf 121506840682645)) (node (lf 15369543813) (lf 9002839847275296391180) (lf 15369543813) (lf 15369543813)) (lf 1639378441399517284) (lf 3162439))) (node (node (node (lf 10000375941) (lf 85771570872336) (lf 10000375941) (lf 10000375941)) (node (lf 7046766601) (lf 105013292957716) (lf 7046766601) (lf 7046766601)) (node (lf 133605361377491) (lf 7674755353052736733222) (lf 133605361377491) (lf 133605361377491)) (lf 7986896983)) (node (node (lf 702640716170477700) (lf 7084333443002902364200) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 32439284424723) (lf 945860937054306354) (lf 32439284424723) (lf 32439284424723)) (node (lf 104576584825608357357895706) (lf 1062963868517138480) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 139104664527069)) (node (node (lf 1237015) (lf 138550948364346) (lf 1237015) (lf 1237015)) (node (lf 1548349) (lf 134148204068959) (lf 1548349) (lf 1548349)) (lf 827461) (lf 3375389)) (node (node (lf 778267) (lf 7896161339924160348238) (lf 778267) (lf 778267)) (node (lf 13356277897) (lf 7453250299084138692628) (lf 13356277897) (lf 13356277897)) (lf 16175194319) (lf 3244369))) (node (node (node (lf 11208351879) (lf 1179664) (lf 11208351879) (lf 11208351879)) (node (lf 11745452171) (lf 990873288258060308) (lf 11745452171) (lf 11745452171)) (node (lf 51132995624981) (lf 8707746001783609655338) (lf 51132995624981) (lf 51132995624981)) (lf 8121131065)) (node (node (lf 26939175854093) (lf 102265856147496) (lf 26939175854093) (lf 26939175854093)) (node (lf 31339772698647) (lf 891820484734795844) (lf 31339772698647) (lf 31339772698647)) (node (lf 1567320846287716436) (lf 7674728341350577111096) (lf 1567320846287716436) (lf 1567320846287716436)) (lf 2105591)) (node (node (lf 466953) (lf 105565330604086) (lf 466953) (lf 466953)) (node (lf 1564735) (lf 882780298319101960) (lf 1564735) (lf 1564735)) (lf 1108016365720617126) (lf 3326247)) (node (node (lf 4362346525) (lf 12818645087) (lf 4362346525) (lf 4362346525)) (node (lf 129207314768011) (lf 7231952420594004721684) (lf 129207314768011) (lf 129207314768011)) (lf 111225898279995991999184944) (lf 3490139))) (node (node (node (lf 11342585993) (lf 8855391997673941401616) (lf 11342585993) (lf 11342585993)) (node (lf 15839232140) (lf 860285396771553322) (lf 15839232140) (lf 15839232140)) (node (lf 121510330785941) (lf 945857082320945200) (lf 121510330785941) (lf 121510330785941)) (lf 16980599027)) (node (node (lf 7674566190327676371080) (lf 102266258800686) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 4362543159) (lf 909835982755938374) (lf 4362543159) (lf 4362543159)) (node (lf 17248788689) (lf 1098981670956892220) (lf 17248788689) (lf 17248788689)) (lf 2105597)) (node (node (lf 33537319477269) (lf 117660629778496) (lf 33537319477269) (lf 33537319477269)) (node (lf 96718788228421268019740704) (lf 6789068428839538032652) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 16040960235) (lf 3178813)) (node (node (lf 30239724216359) (lf 909801897895477256) (lf 30239724216359) (lf 30239724216359)) (node (lf 131405666967695) (lf 7748524305053594992660) (lf 131405666967695) (lf 131405666967695)) (lf 111830139851395719213236274) (lf 3342697)))) (node (node (node (node (lf 872488965) (lf 3187075) (lf 872488965) (lf 872488965)) (node (lf 3825541159) (lf 891789698409218060) (lf 3825541159) (lf 3825541159)) (node (lf 1728595) (lf 91266444820518) (lf 1728595) (lf 1728595)) (lf 139104933028069)) (node (node (lf 1155085) (lf 7822284264148849655836) (lf 1155085) (lf 1155085)) (node (lf 35737416622097) (lf 115461539381296) (lf 35737416622097) (lf 35737416622097)) (node (lf 118211594469526) (lf 909835981346619440) (lf 118211594469526) (lf 118211594469526)) (lf 114852675792889672658419772)) (node (node (lf 1220629) (lf 9150666020136072118318) (lf 1220629) (lf 1220629)) (node (lf 67623924949035) (lf 1062963868517261392) (lf 67623924949035) (lf 67623924949035)) (lf 1990891) (lf 3244301)) (node (node (lf 121506572181645) (lf 131955623329876) (lf 121506572181645) (lf 121506572181645)) (node (lf 1468220762757849094) (lf 8707745985290935238668) (lf 1468220762757849094) (lf 1468220762757849094)) (lf 16175177957) (lf 3293511))) (node (node (node (lf 1105927) (lf 7084306408210998558736) (lf 1105927) (lf 1105927)) (node (lf 12349415590) (lf 860288693830090772) (lf 12349415590) (lf 12349415590)) (node (lf 1089990970954121427) (lf 882798990016774186) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 16712130791)) (node (node (lf 5301985295) (lf 8855220874082240544808) (lf 5301985295) (lf 5301985295)) (node (lf 1378164162030886930) (lf 1098983324385181746) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 138003542139083) (lf 1098993765584617520) (lf 138003542139083) (lf 138003542139083)) (lf 9445872513900345131228)) (node (node (lf 12282159251) (lf 131954281152576) (lf 12282159251) (lf 12282159251)) (node (lf 68723839311901) (lf 7305541231908302716936) (lf 68723839311901) (lf 68723839311901)) (lf 134156258156740) (lf 3473695)) (node (node (lf 1319055) (lf 8855401038958056620110) (lf 1319055) (lf 1319055)) (node (lf 114362498449544) (lf 828743699055116308) (lf 114362498449544) (lf 114362498449544)) (lf 16040911055) (lf 3195219))) (node (node (node (lf 13356032135) (lf 138548129792016) (lf 13356032135) (lf 13356032135)) (node (lf 129204361715851) (lf 1062930883168428052) (lf 129204361715851) (lf 129204361715851)) (node (lf 6241820741) (lf 8707800044979138199594) (lf 6241820741) (lf 6241820741)) (lf 136905775554745)) (node (node (lf 26940249612301) (lf 8855301938875533361192) (lf 26940249612301) (lf 26940249612301)) (node (lf 93696104730989123407757334) (lf 936856481008582724) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16980353243) (lf 7453376419664914595896) (lf 16980353243) (lf 16980353243)) (lf 2056431)) (node (node (lf 10537361555) (lf 131953610063926) (lf 10537361555) (lf 10537361555)) (node (lf 516143) (lf 1062924286098276360) (lf 516143) (lf 516143)) (lf 13282196226605860044900) (lf 3309867)) (node (node (lf 10805813393) (lf 666607518017028104) (lf 10805813393) (lf 10805813393)) (node (lf 128657491845258) (lf 7305757411287486660628) (lf 128657491845258) (lf 128657491845258)) (lf 141303419347153) (lf 3293533))) (node (node (node (lf 1812045835) (lf 9150666003643397701648) (lf 1812045835) (lf 1812045835)) (node (lf 61026184060967) (lf 945860936517435434) (lf 61026184060967) (lf 61026184060967)) (node (lf 134705007206597) (lf 1098979471933243440) (lf 134705007206597) (lf 134705007206597)) (lf 16846315739)) (node (node (lf 936836693155217544) (lf 131953073193006) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 4362543145) (lf 990900776048754758) (lf 4362543145) (lf 4362543145)) (node (lf 14765654176) (lf 8707800059272789360708) (lf 14765654176) (lf 14765654176)) (lf 17249018049)) (node (node (lf 51131384569869) (lf 7896134310629814681664) (lf 51131384569869) (lf 51131384569869)) (node (lf 1153027620231151800) (lf 9002677717688710758412) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 16040943819) (lf 3408193)) (node (node (lf 10847144912193109426215) (lf 990866691188293640) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 936862535504150670) (lf 9002920916466635718676) (lf 936862535504150670) (lf 936862535504150670)) (lf 16443662515) (lf 3342701))))))
set_option maxRecDepth 524288 in
private def p24835 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f9439447358fca1cd2006c77b00191d3e3bd874e8e471dec391470f8fc61c3a3efc7e30fbd1f463f187d08f731f8c3dc47218fc61c823e2c7e30f89201e40488068bef206c2fb4801904e20923eac8270fa91f9e41887e68e2720c438947ad90621eb23bac8310ee91dbe418876e8fd7200440947dd90021f723e7c8010f9d1de640087788fb720643ed47b790321eda3d3c8190f4d1d9e40c87668e3f206438f47cb90421f2a3dac8210f691d9641087648e87207c3a14707903e1c1a3dec81f0f791b4e41a86d28fd320cc36947e7905e1b4a2fbc80d0bed144e3f485128e871f9c28947418fd6144a0dcc74103711cfe39f81b88e7b1d0c0dc47138e7a06e2006c71300191c3e387800c8e0f1c1c0064e278a5a07ca712c03b09020e62190c35b064112d627884b487db13d41f643eb89ea0faa68ec4671a390e160f483849bcb0d8c6f24dc98aea37226dec1e51b7936963048da49ad314c46b44d8783c6361a148c36705210bb61b282ec85e30d9417842f386ca0bca19ac36306690cbe1b1832e865b0d8c19642eb86ca0baa177c36505dd0dfe1b0837e86a307841a84d6186ca35823d4c03b0f51388e0198def0255388601880789c3f203c30a473390361cca149c211042e153c1494e1d822204ca70dc02d071d386628e86288ee3206c3b84e178b72178270ac2550659205639888149c2714ec1cc4e1182da04d2707c05300be0f02706c05f0aaa0eca705c0cd0192006a644c4e90a012e3e5e68c8902f22e3a694c16b1a513826227846908ca2faa703c45d1a011cee3c4873a9c0b16d42d985209c07057c00d48d386060c0417e88d29c03014c01980789bff03fc3c54dfd97e611446824dfb981a341c22d8d169bf31b5c36e86be9be718246f94df782c202bc0d24df58c920eb42514df38236110a198c36306612566029807891ab256417f82f711a9256647082fb12b137c60888444825b00cc0968def802e01e26f6c053042d37ae2a9854f0dcd37a612a832e921b0a8c4864de78222110a6f2c67d0661378e3fa871b8fc61c6a6f0cca7195e0f9465c4ddf81760a1a199c363066537761b1867d0665376e0b181aa83bf077c05980fa852b0d9c14a437d86c207841be4dd98a521592126c0810499375e1488dd58b8216f42904dd388361c0428243858e0a0e126e8c529071d2cf659e8b5501ba2e2259ec0e101c62cf26e7cbbf02a62d52495c94112460c04495494185ee0bf44a04dcd8dba1b5433547118aea1c446e44dcb86c617ec2ff832e9b93022412943918a5e0e423c9c7e30f251cc63f187309b8f14e435c86289b8b146c28e86889a73155469c438186c21c140f483809b871c146e0c1e9070536fe2d7835f054602ec1424805904a209c4024dbd818a03ea1a8c3511b771be41c14db98dda0dca364c0b3015e1b2402b801a9b6f14bc1c64db58a5a00840f94db38a5a1a5c2cb4db18eb21d126d7cd9b0dea1b9a6cbc1e71b2d36ae3828daa852f0a5c04a80d107b91da6044825081ff207c3b440f981fe06fc07c4dad82a62f0a424c29d054e21226d5c1e90a0936a606380f69a1b14d42988d0c9b4f148430c85a49b4b046c2234da380460e326d0c05901a20eca6cfc1450036057c0e74d9d8efa1d8641887609b3719e433b85209b3307946cbc0c501f9365604883dc9b270d841c24d91836a039a6c7c1e501fd348e0688d229b1b02441ef4d8b852a100402f83b29b1319fc21884ca9b0f13ac2804d858c12046c16641af8bf2148431f862c835b06b40dd81ae92af0bfc17d89569b0714ac0f84d818a9601341d14d7f812e146c1318167003535f61108d7b83de1c66034874710421c626bcc037025535de087866c9aeb079c382841d0a0919b601b819d025519a633686d70cd135ce3fe87489ae308dc0f74d6f8e121e2a6b6c23103dd35ae34a846f0c2d35a601381f29acf15c42c94d658f1e1ff640c87fc9ac71a5c30b4d618c9a051c17747a38f46207c3c54d5f8c0e1a1c1674d5d88ba041c0924d5b8a6a07ca6acc64d028e1282397c1250e9620043974d578f46207c38e4599837e06f414a86e105e104d633d84ca825f04d4009812e8b2b166428485948bd3352c09545e38bc61b642f44d558ade165a6a9c58701360f726a5c10d0216073a3a8cd4b0ea1348e2e184008eaf0d9c14946c98312064c05781cf02161d5a363c6c70daa1b223abc0b7003606240c98d228e2b1c543ab479f8fc61e7a3cbc81f0f451c2638487969aa300046a7c549040135363cb8d4b903e1fb23acc81f0eb135263b587a49a8f000c622c57104a11f0e2b8856f18a11c3638687c2988300043f7c54707411c2e38587ee8f33159428786128ed71c2c3cc475f988a0ed462047538ea620843b54711879a1c443af4d458f46207c3fc4d4390421d4a3d4c53d090a0e62147c367051d1c4638887a89a831d4c410875a9a7f207c3a8475d90321d7269ec5490ac91c9e4048726828b05040a2801a9a77050c09f801a87070d841c14d3980be085a1bac35906e918c608782cc8c5718c428c862a9a6f17542e88cf09a6b043c699c5ff059934c60de81c3035534be0df81c5035534b617083109a57147416182189a531b6c36a825b0665349e36d8d2580ae348e02d81ce90a70a8415588529a4300e41cc4d1f806e04ca68ec44d08be301a68dc4670715) (q (ReplayFast.packedGroup 6 0x17fc1654937867224da535c0810151299e241819f025d298e00c813094631a2c317471f8e3e1d2247ac36506c20c42303c8f5043629bc295860714ce00bc6c189e18e9a1e4c1c64897833e347a446c6b70c5521762fe86b70c5d181e5378f2711ea1b941b2836706c22234539889713c201dc1888a630c0e173c49f88ff053e217244bc88d14e629bc2958f2711ea086c1b283610042360c3a3870b1e7215942b485470b9a29b4535488d911a23d4120853b1e452236537852b1e4e23d410d836506c229d4518802b1b061d1c38583110ca215942a3815314d60edc4f0488b911a222c19d889694eb29bc36d86e3090a29d43318f3b8caa253279cc65106213cde2a38f3580860e8a799c6db0dc619aa798c5471bb13cbe2fa810908493cb60198f2b88fa3ca608881309e4f08fc47a4f2583e61854532c7eb0e9523d61b28a6506c2248c462836711e93c66345817306a923d678c88f494cb0d941b0830d14c93c8e01a83989e4317bc30a4f1f8bfa37c2532c36114ca0bee17d82f7118d3c761b2836106193c6e36d86e30cc529b61da8a6c9e330a645314f1786ca0d9c78ac05304210d6e1ad86730fcd3c4e3b7877c9cb71bcc0ee82ab1cb53c460178f0f871239a673481ee9e1b10ec25246078df61782301c6070c053ac600d8e0b1d613c2e01581ea9e1318743128dd49e0f1d5c14a8259040e1482782c6d709453c0e0df84009e0315f42d24eff8dae1b842f04efd87360f0277dc16f0d0e132a77cc6fd0ccd030e06080c300353bde2758ef58dfa1eb2718ce3106ed37761a58ddc9a4f192c179463b869a0e0a16fc6d91a4e0a5209ec63b027a0b7a778c30b1de13bce3a7874096df33141178b6e9de31bfc6c94eef845a08d46624b5596aa08dc1178c7a96ab2d541188b669ddb05142514eeb85fa04e431a82de9dd311d4267415f82be069208ac119022a073a773c42b09393b9609c813b12b93b8e0f184eb09fd3b861b18163039d3b7e0b183329dbb1b542f34edb8b8603442014ed9876e090276bc3b7048d3b560ca8d4a9d5b3ab41c64ed38bfe18b26dfc1dd1b7e1bcc768c7610efa0dda401c7e7100536460ea87290e723642767c72701cd3b3621584a09d9714e43144ec98082080a75dc5c31d753b1e38285009d8b0d346e147738ce21a8a39ac7350ee53b0e09f82ea9d83043c1644ebf828e128a75ece0b05293aee06882948f63005c095473d8e7a1ec275cc169039d1c9639280e89d6f1b5436c84cd038a1002757c3051b261b5c36c8eae9d6b1cec0c14eb38e761a82758c2570ead144e38585129d5f081414a81c905e139ce1a38e729baf03446eb4ead8aca3aae385878c9d1f16e47474e038806073c1d58e029d5300e47094ea78d0a09741994ea5806635f400d4ea39afa01e2750c1c501f93a7e08781309b2f01dc6cb4e9d83ce1bdc2824e9b8a2e147c3164e9984b638b274bc5171b193a561ba81831d271ce43c24e919cd20e3a747c7010bcd13b637b84ec9ceb06fc2824e739cea09541c181bb037e39ca106c20d1c5b0b0400d4dbb8dee38b2190c15b064105860af816100350c8619e83208e7f07946dd47278e4e1cfa401c8030bb13a360af812703513a2e39187fe9d131bdc33e86c49d0f191437346038c061b9a742c70307050a162d882849d0714ac740c1eb0aca39fe38587469cfb16141314e7b8d0a0cca73cc33f0dda0dd273bc3930a7d39d612a86d50db20ccc0e28e509ce7394436f8332864319cc1904e6f8dda39ba738c7030bcd39be1ba86a31cdb20043bf4e6b8e161fea734c74f0f2902c637b8dfc80e301c405880f89ccf34ec1784e65880a13f2731c687099d39862cf85209cbf02c4056801a8c7303fc3a182bd0c7216ac3f34e2b8b5a38aa72ec037016d396e1ba8e3101cd396670285e69cab1a0472a4e57818603f272ac167058e0cd2729c41b1b5520b62d782a11059394612a8756905b38d440585d88e771cec41641df818a077a727c3a90a41393602982149b2336440c14e4b88361c046f444ed83c613b42814e4983c61412723c4051b5539160b284cc9c8716b41f444b782ba134c33884b69c8335cc2cb4e3f82de1a1c2664e3d874e0ffa71dc123030138e61d384031c6f1b842514e3583ae38ce37983749c631ca43c24e2f818a1d5a716c4ed0f5938ae05e83e89c53201c2ed480b8f0e202a70fc1e70a0138562328c6e9bfb10746f4c1e70a091eb60f185008e4b1eb43924ddf8b721d5a6ebc5c30ead1cae074872b0bb536e638687909b4f1ef470f4d8b8ce212d21c2c361070935f60278051039d1b4e0dc86d28e571cac4054d6d802a01e26b5c3a70945358e05e80e89a37032414748d58236182416748d38d4214b435146c9806e1b22424c3671b1520d629c8da68f33149c3cc483386ce375a418c0211af920be7048dfc904f14b46b548258a6a358a410c3631c29207e0118dd08e230224388481b86be377a40cc3671bd1204e46988d4901b0aa4424480986b236e23b4c5750ed116660e085988fcb00ac6ad47e38c7e198a3ebc52b1ad90dde1ac8376850b0d7c14242df86ba0b7a143c35f050d0dce1ac837286e30d641b8436f86b20dba3c4c02d1a3512de27884b687d313d41f4473d8f121cf23c3c7890f0d1cae3c4872a83731f940dc47398fca1ce23d7c7e50f5d1dee3f287d68e53) (ReplayFast.packedGroup 6 0x8745484ec18bda117408387450e961ef43f586150956109259cc2b514092c5e1b183651d812b260f88a7f843a087c5444a6d86c60d9c5584a2f86c60d947608f851e7a28bc528844d005e0e3c3ca874f0fae28da517cf85005e0d141118d830e9a1e4c564836306ca29fc5368a2e94ff00bc1a282231b061d343c98b1714fe0d8c1b28367011e098c28f82ca94ff3cf453f845b071d2c5e01783450446360c79e836306ca2c5c5368b2a962f0d142a4836306ca041c22d82cb0bd617fc3a287bd0e86109c2b8857509622ce47aa8b169f0b3cf45708a1b068a152411182b506c60d941b382c91d820b2c5028101003229142f5851f005611741318d8314f21d143de8743084e15c42ba84b115de3d5456c4f8394f23e0613d8a909eff0d8c1b3857d15613df625983ce9ef707b47bccd730b253dde2a385cd0ac53dd62a38f738baa158a4ecc9d90046007c50d49d993de00a44ec4f6b8a8e158a735c5250a8e17342b18e6b0b253d766a483cc9d030d8c1b38ab69cd317f42904b098ca21852564c471071d2afe040808314f227a456c4abd8a663c4255bc27704da15f4131471b86ca0d8449543458e360d14303c52b0a6e2baa1a2c71b068a181a500c51b0b4927ce29c86270a3e1692483c2ab0546241a462c5390d6e189a1b5c4b9087d0bee17d88c4868b0d1436d86e306d6198c47a436b8db61b8c3328ac912990d164f9834500c23d641e04345868a14e41b08a01157e39a45508ac50d722b4c1b58938868b0d14542823515790d1655b8f5906c60d8456a8aeb155a2c2434586b90d6e2b2c5728e8113de3c5c55f821b15222b041b581ed125e1d2c18d877914f20d14134817f14353a062a3836506c208dc01081f10e8e1c2c2b2865112560c445604b0995d63d6456a85391cd227bc0108b089cd31b6c1b286e306ce014c55f82190a3a19ac3144b098a8e14e411b81f10e8e1c2c2b185650b8e19442d28b058a3e18a2580c5fd022211f42214afb801e005c0984abf84763c5a55ec21b1e2e086c1b283611eba08c411b89e4956f0d8c1b2836714ef0b2c164851d002e0862502c36306ca2bcc5368aac93e727cc5758a77140a2802558c08f04c528160178aa1045e28140f74a77805e3c5c10d8a7694cb020405249f394ca27cc4f089ef15de3c5c10d8a910b9e27ec0f64a85805e29da4f9cf5906ca0d9c2a085470432014c4f949e1805e27840f94a65846e3d643b78ad514ca2c1253bce69071929960178f5903de1d343a387930e160e3c53285cf1529299625685689413146c10c4a058e9a1e4c6d1476f8a8e010c010876e93d30d8c1b389e38b0e026c13147c58b9e158a3b7c1ef0e8a1d1c384870b074612ac2b2471b8c0e3d641b1836506ce1c6c28a85230a2e146429e853b0426086410d803f002a005c029826305a2278c1c9876f16122cd455f8b39150a151c010857103de1d143848743074617d4248844316551dbe1b1836505a20d9c131876f15622ae453b8abd0a8e00842b881ef0e8a1c243a183a30bda2ada3b7c36306ca0b440e586e30946110c3e289e90ede113c57d49e98caa27723e2c5ef16022c940108493089e04240f887c50849278e5048a0513e628044f189e90ae2151c32a85ef0a27144c2b249fb9cfe158a4eec5470aca1fdc3a789418042360a3b7cb0115622c2401085ef0caa18545328d828e37181c38d876f0dc63d640e584a306ca0d9c1cc800f002600ec01a821913ba27cc28e844313f6124c228899a8edf181c1b28367128208642a082110e361b6c0e08e811ed61dba740c6db03823a047b5c3bb0a093a0610d8a011d0200047414f658fee1d3c6c149418e36181c01f805312821dbc78e8e819eb227cc500854707861b8c36d821b13ca14ac2b28e810fda198c38484791eca0e8a3b7c71b12820bd43b74f65892627ea3b7c6e30c0e3d640e584a306c212ac4bb81db0edd3a061b3836112f6245c20e829f10e1250650086db06ca1b8c1b0866b13da196c4a04a498a5608d4740495d8aea0f3238dc6070e36257251fc00f0731258615582a3120925064a089608e371b6c0e0871b1c4a140238dc0210e36054c7b2471b9eb22924021836506ce0d840a98a590a8e14ac25581570952159451f87f50e3601a41888f6b146e243c14f89749493054c5244f718e0e1d140f84f6f90c2212c150886e92bb1b8c3038f590396128c4a3476f86ca1b8c3038f590396128c4ae836112ee1b6c0e086f11dd61dbc3be8c891b0e0dcc4d5833f11493db61b1836514d93d6e2938f5a9ed7010c22483630db60d9437186630c3611e4165815314b2294451d8547092604242fa83a3084a3da6386879c9ecf14ac2b287f70e9e07b27b2c23714b13d8e335892a9ec313d405f81b89ebf1d1c0f74f5d861a2b127adc5ef1e811f163e2874c956f12442218ab68e1f1c3c3a64f5986ca0d9c7abc55500be0862564cac90cb6195c59a4ac9958a19545644f558af636327a9c53103e635cc6aa4f51802a02da7a7c7450e9a1d243cb87210ffa0f3405284070b253d3674981809e97020c3a6872101513a4674881f29e93151c1ce4f47897236327a2c0890aea0f3a7a1c08301513d0632a84690c293cfe29e847f1a413cf61b18365023618241684f398af61692793c68b0b4929d625c84ee94e724fc14f88fe94df14942e7859294db))) (q (ReplayFast.packedGroup 6 0xaf2506c5fd088d27862ff832c8c5317fc314472f80561cbc0f844b3896627845064f9d80020e3a7cdc7e51b6336c43b44f998f3e1d327cbc53d1a413e563ca874f0fad3e4e17086309f23117430a4941846e25027c7c23b1bd9224622988909f1b0b841654f738a5608c47b94f8b8fda157a7c4c7091b013aae16683349bb33aac6ec46138d2a184a099c01902653e1e00c812a906301044184a658e4629924fdc9fb03dd3e16041817301513e0e087812a9f03009c3eb4f7f840e0a521d0c3e507413df60198def02613dc62a48041045608026b8c52b1ae13d3e39380e89e831aec317473d8e7a0fa279ec529046e1592793ce0d07813c2e01d8e129d9312cc1a04e958bfe3a4608782ce9abb004400c817302550e86026854b074124064808372902b17b440a8d5c9c531e9c1e64db38a76389269ec31906a934ae2ff82ce96130aac584469f9cda1a7a59cc2f30621205640a86169267043c4994285817e0a12592c7cb0f192c2637985ad03ba101c579c37715c338a43c14ac99cda1a82560c27b04012a363f587f294db15ec1ec4a5d8d0e05bc1994a558a0e0e3a517c56f0a5e28ba521c6fb0cd528ee7558562946b0b8469582cc9463149c7a04a17809a0802508c5c71e4d28360418f7c93c31444213499d810615bc7a7493386920b3a493c655095d2246259899c904f15ec1ee47798a3608523b6c58707bd1d762928f771cfe07ba3a9c51107a11d0604180a48e6f15bc2e685928d23356416643cd810615bc1e646398a923b222f9c5470ac90cb617082cc863f0ecc02a83c484b7096c0b5832c85bb14dc01781ee85b736e41c742d5843a07ba13ec36306c206842f9424f8a6e2782125c4b91be107ee017838a83ef14dc0178ac9068905de0fb81770a6e00bc2248e9083ef05dc22482b5068a0d8c1b28361155a286c522802b020a07ec16a82db05ba2b040fb824b04d62bbc0f9874d0e6204940b9824f15e60d543108310849f00ac15a8aad020a286c1328a7903e61d34398812503a61d243b3874b0fd61d1407f8571066e27541a283570bde0afc30b8827063a0c7c348877903062a4413e8737043a18e4157424b8a6209ac57741f7955a0d1452281fb05aa2b04082802b1596092c0f985090a1614c45778f7f14f20c6c78582bf03ee1db43ae824e84972b2c5568a45020a00ac224836506c21d143a6874b0e8e1ef439887eb0e1604940be8ae51e3a092c57983110a6a17bc584424b84360414224834508ea2b842fa84250956181c69e8aea83f70d147c2810500561d4c57981fb159607ac08284490e8a1d3407f8731057a04942fa817d15c211d457241fb805604141a2874103fd05de0bb81fb04951d4e29a85ef03e20af407f874483ff22443a281f10a16141c15e875303fd224669f80ff16491d061328f828497286c1b3824b11fa099453c8f810689092e522846908c62bcc3a08ae483f705dc4488a0d08ce0ad450b824b1422041429b802f068a0d8c1b28367124e24cc47e82b903ee07c43a2874f03f5092e08284670495275e73c89018e261df2125c34506c60d941b389271266092c47e4891925e117c497846714aa1d042328a60903b075c74a4779857a0afc16a831d03063a4c404424b849614dc01781f703f23dc21a0c10906811d061b18361034617ce35d8354868317d4213417782ee2b2c017853706821d343c9838f08ce290a2f8c6b70b2314e43174341868a07c410e8a8c82ef0ad40e081c702ee286c50b8a0d034a00bc29b81f30e8a1d3c1a041fb868a0d8c1b381fa8683041459c83410be20c6c2c88a108be30d141b1836711ee07e4383807b1d0116461a2836306ce0d8415c833911f207ee0fd81f90e821c1c2b5807b04c50d06233889082ef0ad440e8a45056a2ab41a2836306ce05dc53c831b1f0223da0bbc10500563dfc5368aef0ad6145c28f853103e61d143a780ff06821a2c0bb4341868a0d9c3178af30bde1a5c3a082bd03f624020bbc02b13aa14c40f987450e961d243ac80ff0ef21ff40bb8a7914da15ac54885910503173c5754177820a0d141ab831b0ae2093c12982bf06820d0c15d859105060a0404385f10be61bcc0bb82db0da5207640e892f8a6e24860178e90903b20742338a3a903b2074233892090bb14e442e49218a6e00bc51a8f7f14da29742b585170a3e07cc3a487fd1b66165c5188a60903b14dc017834506c60d9c18d81f311ee1d143a5874704f61de43858a3706360d8c1b28921068a0d9c47b82db05aa0a0413d81f9020a1c1c0438a8906c60d94490834506ce23dc0fb81fb06c224bc1ab83110ca2076c09183430dda0ddc3c2856513ae06e23c3c78710393c3e6ec87f50f260e223bbc0ff0eed09f61a2835704fa09fc3694ec18de20dda6b2c6db06ca1b8c1b0866306212ce61b1836506c22484491833911112c960ff850f057925a619e8968962f1c1c3964a0586c60d9c1b089050676240a38dcd3f04010ad615a871b0a6e14d45024a518026006405b4a2f871e35942c9471b967200bc58b8f3d068a28bc10f8b2514a23db453084590bda07c43a587eb0e352c965178b3908ce0d14017821f1e1d1c6e30a86510e3528be59c8b17145e3e1c52c802f1e7a3db45928b351d8207c27c3c345043a086c1b28361061a2a2259ccb171e7a0d145708a4500562ce476081f11f0b) (q (ReplayFast.packedGroup 6 0x4122314c5390c512e562a6901487e315fc1f883d889c7138c35f4911a15a244481990b69223244449c4b65972a036c5b24911929a41fc85685b50b661b8414f84ad216a148448784ab20ba244285bd031215941fe4a690ad20fe42dc25685b50b661484370885920ba216e255885aa16f42b485ac59f2061417682e8dd290bf217c42a50b38376374a858c04d040542be4f182709c77135471d50ada0fe427e42b909f129542ae0de8500a15313a436150a789c23912852c031016d428e12382e50481428620d84fc923711cc69685b0920f241c48d89829073076c0e98838a13f0a8c47d491b853e246a426c84d10c542762958a84909b21dc150884ca13715dc2d25099869e370a845c16306920cc2808c5a30a4129ce845801a931329446bc4961874e3afa48fc4ab109d247608d8444921b137c35f4909929a0c0442a487d809a404242fc85f067e20da432c96114e5213e43e8865109d21f643e82a3053e262243ec90905562472432c865054221f2429d09910a6263414f891e90a7214c486509990fe214c43445bf8dc216fc2dd509784de0e0c04781bb20f942560888486a1273a542444f51801e3d42848ca51059d423e2cf85e2a11b14e42d2508b8dca404e0899012a113079c063841901f5421e177908584760bca1b9c6f106e5420e097811ca10318b435f507f8db237f249fc54d0765245e1508916912b225449f471186361c42836c6df0dc210d4836507d8dbe0994198907a9af700846bd507b8b02098a4b8c51512e141660de905892e3145c2e2493582ba056c4b84895912a0ce449a50798dca1b7c36c9070a0ef0cd41aa50758afe0f72839c08d0116073a838cdeb043140be817877c9d4306ec750506f9caa381282bc1bd20ad41b630e860aa0d705740dc506989d23b1a833c31f077941963d78784a0c710dc30550618a3a147c2e2505f837a374a82ec42d0eef06f425043438eee0d0a82dc2ef05da050c10a5059839203f282bc1c901f5415621684a08e77135439d5053893a11e41e05051874e1272827c0770489208e0a38822a09b0bcc80bc8d51ab1208e6fa901686b70d6c339833d10461a8238cc0210e3225022dfc3a7207d16ee2df85baa09707a47784cfb973a365467d4d97883a365a824ce0d0785411e0a382f31ab2411630485209d5f06f471b4599860a3abc1028598a08717f431650418d7618aa81fc42d093940f6290903b885a356281cc0d3039d407e251901f09391cee350873b030140de118821d169940d64008772830b048c0c250338bba36aa818c41b0bc540be31a835aa05b006400b80d2a057051c1795029840a08fa813cfef142d40960dd84caa04713a42475021862208fa80fc14108892da61178b6896d708c45b5501d899a131c0b4844296d708bc5b5501b89be133280cc5471d05378e6f18f6aa02f3afc80ac3a70b89404e08b81ce8d1b1a343f350118a960e92807c16f02ce11126d8cdb103dd4036010894100861c62805c4111b551ffe0a382f08e371c6c3a247f98ae2164c3fc87ff0eb21d3c6a381ee942f152c50b4f5f837a1412607c117181d1d963b28f5e9013075c19f88088fab1f543bf471f804e029c38f81ee8363057475a8772830f1b642804185830a06c40c35009805607ba803c471125d40167068da1051d24a6000838c85fb253417e89289a6f34dc67585cf19d1400e02d8216a00313747634fff91aa0bca7fec8f3095623c27fdc16f0669017e02f82149fdb016c7f647518ea2158a789c6f103b63c4a607c325059d300e2e78cfe980330042ea85d1181d300660185cf18013fe636c86e10cd53fde1dc84a29feb18d409c86d29fe7014c02882f29fe318ac29f4d41991204ba100cd4104013fbe3aa879f1b013fb617282169fd712ac6c04f139dd63c4c1b94fe98e120e8a7f3c1a1025d3f962a485629a370fc46a98d1a9bc7378c0344415882a03f27f1c115088d3f8636c86e10cc502ae1f88d52814f02ac00180a69fbf03141474fdd927e3f6e180894c9fb312ac1d14d1b8b8a346c1ee4fd787e23652537c50d14dd3f5638586550ad10afe2f78105057d28ee51d838c9f3f04147cf4fd38546158a424cda110913ab62948eac9ef714c47bd4f079baa3c1a76ec6df1db93f462bf83de9f7719147dd4d9d83ba36727e7c0270eb9184e29686129f9b00a41c64fcb8a6e3c42416c6f310590a5e1b382969f93009c0f74e1b8a52386a7bbc5251eed35562978d548e6f149439b4f6186be3d826dfc2ab1b7d0b7e06682de9f8b14dc7e2485d88ea21727e3c7031b2518e611586389e1b19147864e7983ae39e2644c6f719113c7e23e8f1e9f8b00bc1c64fc38376071407d4c338a8e152461949218a6e11b4490481588ba20527e0c22d16a93efe299838e9f7b12e41ef4fbb828a006c1d784a29d7f193475f463b83c218ea7dcc08f01161d5a7dbc019002603cc0cd80b69f6b05942654fb383c613fa2d8c6e10dbe182c70243ed8afe0f8202cc059039d02fe05f85b107d9367614f836f1b3a206a465c471119529fe53f83449f63093c50d49e5868a088410e89e49f5f180c1674fad818e073a7d5c5551b353ea63ed87c089cf161c04d84e707bd1cfe1a7873e8b7716ec2904fa78dbe10027d2c0bd080e16b41f54ec783d23b1a7d1c6f50cc53e861f28994902b00ac40a4f9f8bde) (ReplayFast.packedGroup 6 0x29d629d8aa3166635a4013853b1666148c27a87450e9a1d244ce87090f7a1ee43fe8b1308160374501853b1666148c27a84f109e60e4c1db8b03073a0e7c286850f0012165c214868b14ea2c9a207ca830a76103c551cb3309e2101455185e30ba226b43d9c4e11f65103e54180390a762ccc50584051546178c2e88e3d016e2a8c27a85d101aa103c3dd874f0fca296c71e84f30f66269c4ca8695028a0e9c59790c5093d38f627a84f3080a024404589a71c7a265289bc4f50baa3e040709138a1a708c40f68fd59faa1d1a541ca830a462bb427a8a930baa08c4204913703d907c611a81f08f6713d42e890d308110f2627a84f10baa10243d987b90f2e1fd41e4850d1ee545663de915687971e441c440038f361c243d3878b0796000c1c64a8394162a0c291915589e6119432a8389164a12ba8a6c4f509e24532541ca0b22b2148c5018a83165e11ac8aa80e315452a0e291802308b22c9c28c8a8322b645760a98a5a950713d427884b91626368c3c5879715ea0f2c5998083011228ac1348a82a2b34564505515b88ee37c2125c4770495451e2789146a2b345647e2878b0e121e543a784f509e61f9452d915d007e01548ad515d806601e46dcc21b2175116622c8db8a2b70e7c581515988ca035429191549b730e3c6dc915789e213cc2f68420a2ab13d4205878f0711454e0778fac9b1b00c46c683fb012213040e780ef016d3ea627884f30bda11548a98fa90841454e278869508aa135a8a8c0910035453e047801aa28f1a5426b513b8f7a1f2259bc7cf0f392c2e04580910801282e505914695eb13d4278856f0791282e59b8af5141644c43dd4af5966e451c3d9870922762bd47a483b716153d2627a84f31e91451e8a38b36a29b020c1e5514b89e213cc0838422a2931e5c3ec514789ea10242ea8aaaa28b044400d51438e123cda8a0c4f509e213cc4c989a509fe0e9c0de849ea27f1c0427e513d80860e7a508c4f509e21efc3e087b50fb6102450884d6a2772aac29b84f51f8a1d943c687b508160aa45425139881e44de3db87488ecb13d43b242bd8bea0af289ac6f906fd44ce2b783ce85ab14dc16a51318e9e2502897c3650c861b9a730c59b1cc144b62dc870e8edb026c3b64f039e0613fa895c1bf080544a66928218a24f192425151258c060b2a792c5351e4903360668216a24718444a646018c0a180437344a58c8a1b9c30284a4a243106c2f3511f81921d5a3b2cfc50f1e1022157c765055d1e3e3db878ea23b17ec2fc86e6a237363434285870665446631f863d0a4140462ce9010a22f16b420385d881d30774074511583ce1c146c9504d828e4132889c4e909f944463208662a21f19046b5c3a71ad6355e0e484028e831d046ab83cc81d338c4074510d855642f2885c3a70785442633d86770dba3e8c310861f203e0eb46cd51078c423e8a882c6f50d7d440e30c8fa2a20311e41cc50e58c82128a21ec43d099d237e37e841109f922fe41f88bf108a0a7c46f49079986117c64e484d920e213210fd0e5046a087a840c5510dcd3dbe28b851f210121964328f6e907f20fc15582a1107520fe45b82a3107d43fe37e8500a10319e484048e18036382c0298294908f238442382ab11e5309610e822d184943f60ee90d0941b123c5068488a1f707741ba50f99c62039a87bc5fd087d396e2038e5aa1cb439463d50f58b060f627ffc1471d7e356402f8ffe95632ac413750f38daa1b7433150f18dba1a9c7d150ef8dfa1412387c6fb0bcd088611080410e1e07aa6f1c0430b9e149411c8de282ff05ec0bf8bc0a1db14ec2d250cd85164332460c8c10542238240ac53510293f362948fcca1d714bc7e650c5833e4312281c6f70a0520e60ec8838a0ab191482a501b8cf6406a81fc645207d43a62988fc8a1cf1bf46fe47ff8c9a1ffa02fc55500bd3f5e2bf8fd69e1b0504786473d89ea1cf210fc21f183d43961118c16a1c70a9c870c2a111712f5e2a6852086072f5c18182ff12f5437e07883bca1bb195c32d8cc6897b12f40b850c7a18e11942338bd2a1b7221446b833911b138262bf83d8905f20bc7048467089a302a86cc2991229433602990cca1af070c26550d59706088c5ce50d38f6a1fec2ca4da983ae42e220cc1e7083236a2860c41d01f1202e40590bc97b32f6486050b9a17242f2626c56f0ae2313285bc23716bd0fd62a683f50b89202e40590b6a1a338cc85cc80b21712576044895ca06f38444134bd9845e40da5ebc8eb060223625b3cbd717b611645ec4b4d8a6a33225a5d0d1169608d410f8b4c96972d2c5b350d1846608dc1108c24a19f14ac29885371a1143362a78214a19733242388bd09697088c5a550c98a9233be1118e8299b33364238845b19dd336666e845d19b1431e64e84691785431601b84771c39430686290c116b9431611b8221183d430e11a8b5c91232f1c5e68bc311222f2a860c23704462d2230bc5ed0c2d140e2748502970b010c0208b84923b182448e4e358a6207c2570c6f315c238d285fc6e5022a1102603cc0708b22fb285ec6f306ed42ee29b8a84a1731bcc2ec50b78de6175a07bc1bd039203da85ac257015a09c2856c11b091941fe12a816306920cca39ac73502b1417612a834b04dd412604f826c896b19c40ae84d3096940ce35b850092e325c484d50159ab2)))) (q (q (ReplayFast.packedGroup 6 0xec626a8eb31c750eae1cb840507560ec41e985fd074e2c2a1e9c6e108920e9c80f43b1880a0ec21e4c5391f150eae20283ab07630e9c20143ab872e10141d5853d07620fe41de43ab872e10141d585fd0b750ec61cb853d07620f2456d8aed0b9a1fca1e4c3c915ea2c4c2e6876487931e5c3c58fc487630e5c29c8b1516660f2455343ab8dc22c2c25083f916510e5e30484051ad614140e081bf037a16fc1d5839707620f4c37085bb0c8b10dc25043d38f961b9c200864507a61482304c5bf080a35ac27e84dd09ea263c2028d6b0b7e13f426f83ab141613d488886089ad710142df83ab0dae36246b584f5131e35ac37b86fd141613d43044d8989ba3b340de84fe9ad70eac6abc4050c231b6436b8d6a876314741d88d56875713cc30883ab0dfa26a21d5c4f509e626442df840509fa1374279899b080a14140df85bf09fa39246f48dab07560e5c50584f31b1238946b88d23080216dc42781b7036613cc4bb88a5067e39e47498e3a9c4b38947374d89880a16fc27e84df0fa713cc4d546118b7e0e5c50584f509e610143e98d890c22393c27e850509be06fc4e18e3d0801393e5058d890c2213cc37b89aa9c7b38f46b84d8989ea13cc4c887d30b7e0e5c2028ee709ba13f427f8eb7037606fc1e98d891c9e100a773c4f313351f4e32885bf141613cc20286d909fa137c26e87d29cdf11a452d4e638db20ff271ec449073200ec2308fd5097211a42278a529c6b05a400d4d7188ca11842278ae709722b8a267c0111f0d0f5e215903f1dce127c36e86490386051429083d7099d355e2dd83fd08060f4c0e48b37a24e1482594c1c303923e9c2674b0b893e12740e486e1080516fe2df89c68eef43bc32087768b7f13d42788993161616fc8284b0b8b7e101436b8505037a127c1d3891789ea245a2dfc5bf138f13c427989a4938b1bdc88945bf89ea101450585bf074e245e27889928b7f16fc48b84ff08e60ef248bc4f509e206f40df84a30dc2100c4c945bf89ea13c42df81bd037e128c87286e1080626e425689c48b7f43bc28286d70db21bdc2518d5709ea13c42df89b88feb119457647df82de398a3e9c9a9135618444cd45bf89ea13c42df47cb8cfe1a0c29047bb922e26c222cc53308b104ce00881328c13266430889968b7f271430889c689af00e404880b68757282c1d585cd0a4e13d432a84090f6a1ee43fd87f50abe14342c9400389ea13c400144c788c22b9a205cf4913e90eae1cb8b2909ae102c1d583991d523c2c01a8a0f0863054c4ed43ab941611241d584d108e61f7c3dd83b70fa639ba1d5ca0b08920eac1cb83b7006a13d427884050caa1eec3e487cb0e122cdc4088f4908f6287c5258f5b1566046c30484311ae22842218c5bb07fa100c04880cf819e006a1d5c449072e282c20286550f761f243de91570862122c5128b37007616fc7d48b0b07560ea4290867f1b12131c086809900352c2e5088d95098e132436e81c3094110c650584490f761f243848f490caa0e5c202847b086238f450f443180720f0c2df8433086210ac50883ab0b762c2c00d4a1189ea13cc4e087b78dfa13f22dfc4f509e23d5427e86d90dfa3c0c4e2440b9652135c2058397141600d41cc83b708921edc2df8a1108e61f7e3ef8b378e121ef47a4915715f9284620c8afe8b7f0e5c27a84f109e61014268848b1422264c4d285bf225613fa508c4f509e610c4215899109fe16ec89547b7872e00d41cc8449076e282c2028e2508f638d48a08fa91422455c57e84199e922cdc3dd440b9652135c1cb8a0b09ea101420c8e251e16112423d8e3522823ea4508915713fa03743dd840b0f6e1f327d4c5790af6131a71ace35164535a689d915688332ca426b8d6914163ea420c84491cde434e3e987ba9cdf11244ff87bb08e61f248ac89fc8833135c6b48fa9083121ae23489de8833027c50586cd09ea13c40d984f3080a434c4cd8991134a10646d58fd510d625dc27084df01c222944d5833f1cdd434e27a84f1074e263c4c98fd509be2664308840f132d3f562348a569f530e5c50584f509e610142688e3d08c2266c885898e9c7b13d427884f3091638f44c889a509fa0ea42188eb71f1715ec2904e3d89ea13c41d38d718856264a6b4c4050785135e26b8b311652282c279865508c212bc3e487091e922c1c6b483b7140d35a650584f309ae2cc42308655095e1f4e89887d289af2ca41cb8a0b09e6389452f865508d212bc3e487d30e121ef43a78f4909ae2c1c1cc83b7003a35c45034b299ad22ca271ad1570f7e1f2c3dd4d699416149c8aa4b299416149c54985d521a52a8e27a84f1011215d41e84a838dee13f253acaf52292451a3f9c4f515ea10243da87a4872f2a0c29d84050bc60e5a207c6fd22210e5e1cb8a0b0caa2a0c20785cd09ea13cc20289a7132a26c47f0910e881f103c29d8523154e1754118865514ea15a43e787f294eb1eec230844f08d22cc45948927a18a297a3ddc4f3124d103e29d8523081e1eea3efc4f30f92249a3ddca2d0b9a1eec4ed8021046e3f5471a47bb876e287c2a38f490caa1c247c5440f8a7644dc2078aa689af112423991571651103e27a85cd08121eec3a78d68872f2a0c505840f14560e4c53a8b2f0a762a8c59983971f522c9c34a84f11c7a1d343ef846109ad38f63f28e1d14b5) (q (ReplayFast.packedGroup 6 0x1112073c0bd03ae0d6427a910d16121e148358783100e1e143d7872905561bcc0ee91170b5a02f429283e901ce15bc05085971a8a44ca41fc2f7054242e20d8c4d303611b3e28b86ce90770aac42c481d846e40323fcc531043a09ec2e887f88faf11fc82047658f5201123adc4b91e3d1cf61a783828e5f120409942d18c060b42392c5190b491c1e155840721a11a6e0f087648ba7123c7de848c8ae7051c3268d6105e6158610283168a1311fc276c53d07310dce019914486af118c2308bd285f31bb40ae84d310390af605e8e5a856f077415580bd0e4a3e9215ac70306fd0ab61a7913485471bfc31d429d8a2a14743174281860e190c335424d99b22d9a110c9452246253a0ffc1090579077e2bd83de8187030c46c8905053a25e2061d0e321b223a2053c7b31f6613ac0f185050dae01cc0ff86db1b5643bc27681df014e030c11080b320ad088611084a10946247402a8161094601540598173034a073c1a480c10c56006c08082811eae09345ce8ba121aa2de429584690e5d0a066b090851ffd09367ab9021061e24ac5cb8b8116ee2e2410e88ca818702cc7d981e30a0a1b5c03981ff0db6063482b84a1039e044406142258a6e14ac66d40a78f663ecc27581e30a0a1b5c03981ff0442392c87784ed044a27cc05385370a6a14ac68540a7804e03540b980a6844b009c3d98fb309d6078c28286d700e607fc11090ef09da03540b98225014f07cc3a68721014d089629b862b1a1908861cc83b70a32407a0ffcfb309d6078c87781f883fb12b425589cc83f307e425684a9135107e64cd84ab134107ae6ac8d3882f33afc02f87fe81bf0d9c38085b90dcd028e32182ee809338142f04045952201244df804515de1b9436d836715d617842e788fe80932a440248a1b01460d9c1b189e315b20114577856f05020202051ca91068a089c57540818a623de48744049808a2bbc1b3836313c62b642b7809f04ca2b2c0bb804915220d1410e804515de14c40f687490ffa0d8c1b08f7b0b2e0a8434d8ae5033e25a444e404995220d1410e826515960114577853103da1d243fe836706c6278c56c856f140a165a022c04515220d8c1b38049137e15f413482631436009c00c8345043a07ac3a2874d0e8e1c8438580df155a02046ae802706ce0d8c4df89e315b2020c1a2821d01460a8c57586071fc902061b38363137e278c56c8083066e0d140e0836506c229146fb8179020a028c383829f03f22262024c04506c60d9c0248a7913c615f41348ad904c6286c0418a1b004e00645488345043a037c556808103d607fc3a280091a7e07f206fc36306ca0b22040ca1b15220d8c1b388f7068a087401381eb0e8a34fc50b8ad5056e08844f782f90e921d9c3a68721055a0ce40514049866e0d8c1b3824904da027c15a8aad063623da022ca91068a2b2c1338a79137e01144f78041044a09ac50d89d9010101165488acb04ce26fc53c834503ea27541ab8aeb044e037c1358a1b047e2afc0138f8105ea14243a2874d0e92013402480450eb21c843b38ad5049a0be415682b10146174c0eb815b12010be607083b915b9037e56580df04d6286a06fca91068a2bac1138acb04ce26fc53c80df15b21da43ad87591a861d146a887d681bf2afc04f8a91068a2bac113854913aa0d8c0e6835703820d941b38361078e27a453c89bf116a22cc45b8607004e1f5c04087450e9a1d1c0268049008a1d64390870b15aa09442b980df01aa03ec051840507de075c0ad873d1175037e45b88bf107620fc2d080df0ac2230c17c86f1205e0dca284ca79068a26fc10e8508937f0d1413d8a78936f352c4d3c033026105fe2b8859682fb05fc5ba817d1715269606d8de2884f041c22e85ed084d25fe29d8f38927b00e405b40818102142649e85090a0e08061008250927b07bc26287450a1a224e3ac82508e3714ac11b89dc898b1c6c0f744c3898a130c24447f3805627ea313c16503c613840d4462381763b3a30dc641093916fe311861b0a410f4e1b385c10dcd0eae452853d09fe13f40dd86fd0fe617f423c8626872f0e5c1d58916872f10146d583ab072e183436684f5036e06cc36588a50b7e25fc0dd893d0fe60f4c2158892927b0eac1cb860d0d9a13d40db81b30d9624f24bfc5bf072e10144528dab0756183436684f5036e06cc36584ff127b137444945bf880a0eac27a87b311410f4e20288a51b560eac1cb860d0d9a13d40db81b30d9613cc4bf89c3067e16fc4db84dd09fa2844380830107a626fa452c6f709be13f2449c973133216fc4c747f389961b5427e47d389be04d20b6c16d1c691e1e01891508ecb0d3474246cf8a3e18ba34fce050e1d197675a86a087571b3c1d587050dee1c04279865d0eca269c4bb89ab0d3e1374256899a8d3f0e5c30686cd03661b2c27984051f662294180833f07a70f4c34f83728ecb19741d586fd09e626a2367c65d138d0f4e1cb860d0d9e06cc36585cd0ba20f4a32ecd57075518260f384fe86eb39b41ba43ab9cca18241d584dd138d0eae30483ab1dcd18262028505037a06fc71c43b1838214120b7c16f0d0e0cc21d5c3ab09e213cc2028dab09fa39244d283ab09be1f4c1d583970d9a06dc0d986cb09e6224c30683b1067e24f22dfc33f07610eae2028e75075513561de8f2307850f4e1bb87870cb9) (ReplayFast.packedGroup 6 0xd3c1bd81710dce1f2c2618ff090ef178c3c7c8c912960aa415388548aa3015471040a3a19e268460084671e2102561dc80a3076e2684039809510a22732051c073012a01f400983b900aa028c2a880791b56439c18a4551877236ac03b83b90bc62192051c073012a01f41dc85e305fa028c03b8305061221a2051c073012a01f442883b90bc6015405142fd85b2046c6ac40a3827e004c051811b1ab223dc7fe40a385e60b643218ffc812b08ec02f40738772178c4c6807300ee2194039823f0772081417e85510f1e050400c8073047e08147ac807700ea015404a833704ee02dc13781610512028a3c7c05500e601d400d823f040a0ee44d28337012a0bf64b28d36812b01cc11f81f5012a26341dc85e313620bf44bc8f1312bd01ce2a883a70f1e07ac69c8d610236017c02a88d500e60954710827080e7015403990b500351e3e2a88095131a0ee402a885100fa1ffc00980790282178c4098d3711e612b44774551812a01542a8893f0b8624422a8c095131a0ee402a878f10a201f411f8013003221dc4e5899b06ca399c761813f0aa20b0408b83b31d76454c85749cb90ee1e3c11f8851131a0ee42f188bf1d7626766a9829090ef1e3c03e8019002608fc4288095131a0ee42f1805510ee0ecc2a88e671337178c4098d371ff921de75d8401018e22fa3c7c3b91c1a1e3c691887700bd1e3e706899b00be375c04d83e3076e0ee44ce822d1a6e08c466d8ce919e200bc204878f1b6d267669c8055012a0ee42f183b71ffa26744d0801b1a762814600810f05de01e436b8dfc933702541dc85e310ee08144b28d3713072534255895492cb02544c6892a90ef01dc04a898d0772178c43448498956272a39ac40107ab06fc877436b8dfa392209ed0ef03c602da04ac9fb00ea27cc7fc8dcd00aa025437e912f1d623d5a068c6fd0cd5028e0f181ce812b02541dc866913e615547ac8ff91b9a43bc37e81bb037a06fc335911d225e13f43208f5710921d5c2c385bf06d6047412a82ca812b028c08f83b7077219a44fd807500ee282c4f98ff91b9a26342f1805500c2025406883d503ea260c426887703ba0814758896513de0bdc09c89cb0e6a04f2068c47d142102564fd80750cd23cac4fd807700ea27cc7fc8dcd0cd226341dc85e300aa0254068812f07ab1bf424184fc812b155400c81310b7e0f5404a83b31ab2266c7ab40d18aaa3d6400d810b024e27bc4268e0d04ee36840ca8e02814727ec03a89f31eb23fe41dc8449025e04c400c8111021e042c4f780a31c1a3d5c0688e031daa064c13b4a1180aa0dcc70e8f1f218a02447224a0b849e2682502c4671f9527ee4f98ff91b9a34e437e912e93e7015411f807d002623da4f7c1410ad927a61aa8276812b024c04a858893bb026c13843d581960f524ecc6190c3e14824eac34d06f9269e8678a85134326842ea8c02934333f42e88d0885031bfc140499d80660ee469b8155180126361dc8daa91df23bc6fe842f0dae128243fc1e701f521a648f8852908f211c43f82a9054e21a243fc87f054a2632478c87711de0a944c148db85520aac46d48dd854a25e245ec8f1117a0a8446e47f98c82193418947b9802601e2159c02f1f2a3f1203ec07d0566214484e45958aa219041d943898a520e22159c07d0772178c42883b7056633fc2ea87b918ae16545cf80e111d201dc43747b980fa0edc1598c2f0a920ee467f885104f6433c7b9871f8fda1fdc69f874f1aa207ba2cac0550062453a206c27b0ae2353c0038250856701f42e7852510a20acc05f81ee856701541db83b910a201f415980310b9e14942068c290a92158c00d87ed011e1d64629827b1a8d10360158055076e0ee4428807d056600c42068ba9003602bc095440d876e15247b987ed0fe234fc3fe8d510e6e09ec01880550f0e006c0478c50856714941598f8103de2e0c5cd801d0a923dcc3f687f11a7e1ff46a8873704f62e644d38b868567173c29280bf8e9226843a3407d90a20ee41db839b219e1fe45428cfd185a2ba45768d09173a03842e8807d004e43a438f874d0e9226743dc87670ffa103415882b30b2a02fc83288088ff30edc42883b900aa00c400d808f139a33f46168d090ff231524e6d0cf1509269e04d801a87c30ecc28d83e090a30edc1278850921704444d3486789063f9a428c231043a30b2040c51f0101212e1d6903c901b2034433885085330a9414c884a90cf0a6c14c886690a32144152890a938f031c06083dc88770eb40a084a1087614824e1c0290a52152451d49bf84623092099c0af026526a62dc8910934b09dc047826e93431c2c3fe8a6f0ac5266e12f875692d31b5c37085e687ab0f5420049018d6e423247fc3b90bc523de87380789197374c38081bd1cb2179c82a88c38b6e24fa45dc6fd116f190433548058dea1b04369c6dd1f451a7665c84651925175e52186e10e1d15b632084a086db1a7440285d685b3193481542d784ba09fe342833481030964419407da1d21d243b3874d0e421d1469f8531004e03842e8871f014a0ac41598081000e01f403f827f03ae0db4286856d04060b5c16c86d283d707ac706459788ea165a3bcc3df11661de245ac01f134922ce3b68dd707b50fce04a83f307b52276270812e913312fc87a400d8086124c00687c70849165e2fe83e98972))) (q (q (ReplayFast.packedGroup 6 0x6a629c22f2175314627f84fd037a3c1208ec13f02392fc629d80e096e32fc4117823116e13036693813f088d302e29e9100980f06240e748978906225a5f5c0330bd1114e6038453181611ac5f5445388a611545f94c07980e30325f8ccc7046e2d82265c3dd07b6160c2654a8d839e05842f4423385ea08cc7e090c28ccf18047f14615a232199a2e8c5d117e1149e2938615151a1592617c10302ea04924fdc9fb0e8930b62a5874298531d1c3858f6a984b11347e547b1801e1ec2601c0331f0512ce3cb87bd096530062498bed1ed23cba5f8c22f126d2fbe019812a97db124c6c04ba9805633ba5cfcfdb12712e768478e58973700446b64b9980623a8a5cbc05f1d7d2e3e23d8f0a971736143ef4b878e02104e2db84130bcd1f5623f83c48867134c3ea405d8866049c244405980ba01625c1c161034d202635d85fd201e37923eac15d1b161f544044b81821a06240954b7989ba14040de8ecc96ef0d4c0d64b679fde232a2b4cf370e121fb42568f308acf15a428385669653153484048b39aa622cc704911e963f0eec7714b1d925e306a2f7c02b0bde3c9258dc5af1b392c6657283b2871700a41c54aad867e2ab245fc461117d257e229895e90a30da442842b7880e0ada17cc33f05f1138e33d84e283e314ac0f842d5805e0b52527c08f20f90b060b382c0887b009c6ad416982d210f231ec63d22050e5e1cb8a4e953b0e5c54e4adf872e2b7a4fcc39713f12c561cb8b1c961b0e5c58d4ab5872e2ad2511c39714452c2e1cb8b1e960b0e5c5864af9872e2c62579c39715f12bbe1ae8ff48e3308dc38c4aeb85ee3c4a574cdd720092b96063840095bb06f41794ad98822442a56ac7011b0d03a605e80e89597111c2454ac99dee0c5a55fc6d50f591c1e0ee8706955b134c3504aa783ce3222548c123111d0b0616083348da718843694a1b8b5a286a542c0911cb929e623f8e128bbb17742ef911c94df152429582230ac923c61ab8bcc91b718fc2ab43718dda2b241b848bf88ca113c680484388c2117c2258d0482fb05f45c7480d901a22fa2a8c8f111b615444214a4583b60dba50dc6f315e5284637d8e16904339440e2882094171bec3314a018b4a09ba332c6fb0cc927ee3cb895c93e71b7c36149d786b205744eb482b8c860bc2414c6dd0d851a8e180861783b644322ecc9a90bc106e63de880f0c2d06c6180880881af057433884f103621a8c41588290372201c06b85d8939b1b5c280473d8df21cf24e5cd1d17da114468047078b5a1c1a4d3c44b17d5268685d8c6e933b119464a499b8dda03a24c6c27704e20d1c13149659e9a43ea0c0c1d702ba0602350c6710dda1a82068c64301a1257e017853705b63b22214c4f309e210a242ac5310ade3bcc0f9485190aa214249bc0210a623de40f749058dfe0dfa47bc48d0d761222479c52f1b4523be6b7838e91bb1b7436a86669197152c858421f937e087a460c9d50c761bfc189472b8dde02f420385ad0552157439548bd8dc20a42446c25504d9222e38090a0826b34ac46a811702691816302843e90c734e475d4855867e222a428c93711151fce33d910708890a6e35986ab0dcd0a6614c8905053621822eac60108890f562c2832704c505e63f988c680fb079c877407380e601f41dc81790df6179c37086630b4214e402a85d480fb01540bc807d10a23aec4c68073077221541ea829490ab1b8436c85771ff224fc33185390ef20c32428c07d10a226340bc90e7117d1fce87088ce8f730eb4734856c8c8b15dc2bc86e682f301541dc807300fa21440bc88e90b42167c2eac8cb1ba61c040de81e30bce13f472c86e1118619142774563a0e640e214fc8c7107a0a7c4584179877236ac0bc43158a2a28020bcc56300fa05e403983b91fbe0314134887e82f301f442888c1062a0c5c2e3807d10a205e425588bc862b01f442888c100e60ee41db8813062a12b43dc85d51f96336a3dcccd719d214ac788845f0caa1124673888d19d91de61d6864d208d01f61dc805f1d1e01f41dc87519b561e3a38fc5390c5f17f431745938dfa198a2b1c56310aa0aa44634563854e0aac41e4551854e218a070cdd50a4215f43ab407d877201dc02f80c510fe01dc69c805f00aa397c09f807c81471bd433540958aee15f4717407d80aa0064062807706ce0ee40778eb9022a1de469181ea80e70ee4039807d00ee36ac873831680fb01f41db83b9141501f61dc8073014601540198079047601f40878dab021602541b58e4906221b5c8434095877201cc051809500aa00cc03c823b00fa36ac00c80b704ee09c412a812f138a0d5205fc19f1f65028e1dc8dab0772178c43783b90146178c46e40a380e60ee42f180a3047623a2051c0a3012a0edc8678ebb04f22a1405f8bef1a1200ac0f787490ece1ff4158859301c215ac2b78cfa817f2a142a880bf03de00040158ba90a921d446a74551985e15445f844c39d7641d44ce40a380e60edc1dc80a3043608ec4d384c28aa315243f944c3812a09e41db90cf07722a146148cfd0a921c7c2b140a380aa1ee42a8809500e60edc1dc805500fa155403c8e010022007426188ef0146093c67e40a38ca2433c11880a303de39fc2b448ef84ee0de418b48778a2e2c12261ce011f1e0b9c7f6836704ee09c412a8289219a073c43b8307069a) (ReplayFast.packedGroup 6 0x161413882770dfa13f487781c106d636ac1de8f250d760d5412a825d064e2ca42df84ef0fbe17f42218641172a1b9a2c2c317060631d463e8eff145d16062c2858119ed0c8e1918d2a920f241c1de4f399bde3df47718bee920f36ac5c3805500f200cc79285391e7243bc37e81c109fa1adc483865f1e093ce66d58f31862e3cbe1818eb69e4b3c8c18b83030bad3c8e7f086fd0cd243cc789d12f061917be86385ee9c6f0d943218644973319845cc44a59c6e1292788c51b012a3932782c6450b49072e0e586489b030d946c04e1598de38544974cdd925e336e66d865519b9333e37088f0999b18f480848d78b4622b2341d07507ba0f6c3418cf690c7218c76d47ef91ae236419d88ec8f1b33347d08cce8b9731f45c48c7518f6157e7e78c70871b101463e8b8918de31ec63880290a5e0e342a3878b0f1a1c2438587ef0746124442d84ab0abe172c4bd4a659aa61e545328c3c9e073bcc18189b118fa31d477fc5cd18f52ea62a38ba88b97172c0744dff9bfe229a734c76d02de278a0a0c4a3093a05042cb445b98de2efc22d8c7692af255c17d49078dfa01541dc8ff90cd6165479c8734913f227c4834e159c2a31fa478cb9b1bde238440648ad8dea39a244fc46508c2325a44dc89b115a0cec44f435786ae23c42348cc2907f243c4cf8975107e256a764cec919313bce86e8c7b0caa31fa773c24f19393b566ea82949d93088c60d4eb9849e326271cc1d50e550a4e78b80531e2a0314149410798ee2e246398c79020e2efa473c78f11d223ac4208c750956101c4738e3911c53ade1278c6e915326d44bd833f11513ad68468e3b8afa09b2392c51f0e49216e42d88709bdf004c6f74e2b891e123426e84469bff26cc4bc8433135937ae02f855515d117be49785ee985f112471d4ba984623a0a157c52b04620aba5ccc65f0c8a16fa325ce670c8e192c7308efe970f106c0f549c383ae270a3f9c6770fe520fe0ed883e8b6716d42d949c7804a30ba404c53102fd139623a880880bb139402e40818a2e02022bdc57b138d19fe2038e2a82d319fc0b443df897211cc28b83df003214642224a0b80ea01bc00d49d783ea37aa4b2c1d512c91ee63dc90e481cf101c073436d8dd60db24e1c4f113ad1fce36e87f28ba715ec2e9483f8b5e20fa3bcc2ab21f91a7e3bc8ebe8baf2efc637900718fd0c7e2a48ba8853f066c14f41eb8bc6392c5cd81eb006201e402a80b70b3e3b8c26a429f83222e620f5c5e30b3e166c2d081eb0df61a7c88c85e70a3a16dc2d98a0b09aa1c7c1db8777063d07ae6d583171c9607ac1db803500f20144029821f12d2128c2eb8dfe83d736ac2eb85e30b3e166c2e38303170e0ef44e1805500be155410b8e0d1d6a07aa14cc299053d3ad66b0820f20890b1e00d816782ce0b1a428c851127128be6378c7d18e62efc0178467145d3196246848f09ca111a2f7cc9d18ca17bc5e14d519a760bba682c4571aa23412191c271064609da759cd5304e133a61188ce8926724cc7c142c185820d5247bc34b11aa23da755c34b04c50b1e163833282d700640b58eaa9d1f253449c885119a5270e6ad89c29d0f0c2c1aa42c784ba0b1c1984e859eae0902703c145094137ee0e78097812e098a238cdfb08e2381c2294a0d8912045450646498c921b9a73fd119220d39b688c8fa29cd344646d386a50dcd026604c83da9ccb075c1bb4e5b80be2d2a72bc67b0dcd395636f86c49c9f07d41098deb868a37aa1b8c67106e12e5e5cb82d89c8b1a1c83784409c5b38b41084e3f835606b40198160820f115c0834e3d8386027469d4e3b9be620ba71ac33302ce12cc197411786ca34ec00d81cf022e0bca5aac01b104e05a259bc019104d08ce1198b54894b129459b4e038282380a6ffc8eb0956239a4afcc6f18e631e4630895f18ed270e5c48c7b18de087c4e18c169b47352c08a848c947700bc2a48223147507fe6ff81fe811315d404483e51eba0e82194c3630652368a195c365028e19340e7832b0dcd0526320814892ef25ec25589769c4b25a41774b4d8a622d32710c15502ae2d0a709cd4305dd38266a182f29c0710bc24f4de380da395a0e5c6e30396128a6d3d1190cc5368e0e7811309651a1e3438ffa9a1b446450545b38b6634326cfce0f043103d60e081cd01e9367610c8305048d362e0698d9e81e737ac89440ed81e603b40e74d89a03a10fa62ac2c118a936066a186e69adb0c347fc4d6b8dea44ba6aec5b906ce1bec88c86e69ab701cc1de4d579bd6085a6a8c46d08a511c622984711bf51a062bc86810a41192674386490a41353e38091209a8f395419a86850a4135161b38b291b411f2e3e590629a87192c323852082db1f2c0b684cc9a4717042de8d0d8b7e3f82684c6f50cbe0f4c4ec4d018b061b9a67bc65f0cc21b9a66ac57d0a41024e04980d299a7334c32d865719ed334e66a865519a533fe2ab8d9a99fb07140df81a899f7066c0c881ce8ac3158418842c7858e1482677c6af223928ee2948a3a99db0b847ab4ce780ee091a521ca430cd214e488c465d82ba19c432e462f8a7a11e4317483790b2048c41b4cd99b361afa07dc1c1039a03ea2c4c25d0b11335e29a9008992b369c212472d828a127a301c7cf095d12ce30182cc820f041c0bd802509661cb40924c5791aa38fc6d24c5582d6)) (q (ReplayFast.packedGroup 6 0x1b403983bb076e02cc18b821f10263c54149886304aa09a41328d531a6e22543c68cd0843f011c07780eb1e2e397c80980ad098507ae02381e101d603bc0368e4b00e60eec1db8031062e0a0428c81eb102631ec63a8c71182e161c63e821f0a81161e6388ea9043e397c08a8e0318ee124c46641eb815a07ac73345418b9a3ddc7fe87ed09223e2228cc3170502011c0f080eb01de01b403983bb1cbe352c08a90130a32204c78a82931bda2efc63b8c6110c609a46a985410bea31f4639802b10a9146602381e101de03ac0368e5f202602b403983bb098700c46a881eb8dae37a20f0c073077636ac023803100f2014c03983bb062e087c0f58047006201e4027805111cd01ce0398313070a07820ffc5151c3107860f0804701e2356c0ff43519c96130c06141ff8606011c0f080eb01de01b40398313151231bc0598beb1cbe045422d892e83c301cc189804700622e6c0f089d5016d07860f08b9b008e00c405b81ff11e21b64372829f0f5907fe0f0841b03d61e3a0f0c303008e00c403c805300e60c4c637821f217501ce02381ff00e6437c0ff804700622e6c6f780791a760d440f081ff0b960d42238c2cf20c23eba1a8c31708e107fe1a8804705a60d9403680ef01d602cc5f58d75062e0c0c63d8c6f177e14a40168e5f022a404c22d8c7718c207fc1c743518b0e011c0188079173634ec6f785ef03c33d44027803103c20d4434d863b1dc21b5c36c8ff311c20b3c28f851904c628022f7c5870b97011c0188079069a3d422c3c047006201e41b28317060631bc7a88047006201e40298583053e2efc63c846d043e3f2a2c1c0310312064c7514471808e00c403c805300a22e6c178864b199d029e1728a8c808f029c20e804688a711c4229846f1a09160637e86f70c5515ee18b830d0dfa190c331455d9dee0d52023c047170e241a1c6c2311f95011e023838d1735153e28f83d887d33ef428f83e889870a4c7ef438d883a029a193cf1d14fd0a061818a8882eb370c18b4047814e10740538def0776011c1b08175006638047be8bef00f20784028804f1d4a3b840c5818d06fa0e0c36b86ff06260bcc69588d5090d05d6023817505020c9c1c686ff014e0eec4a2824f0c762a445e1438d86260ab43154327814e0eec0ba8327008e10140308857124a0d7409c81d908223b1c77b84dd1286223c4a484f5017a358c0ae8726864f0c4c75b894d0cb63ae2140c175008e0d8405383bb1bde0a0432886ff1fc212cc2f74281862605f6779894c82eb029c023828107762e1c75c88c9129a15744a540a9891e13a43928e2a808f029c0be804701523fe46e683bb1a0102a605382f5080a2e1c03080a911b223a442086f301d2104447140a9814e0eec0be830d06ca011c13882771e4619842c081751aae02a20bac5fb064e3ce41aa868909c23bd2054c24f1d91012e37980e8808f029c1dc83bb080a018418b830315162a1c6378b8918e231f41c690eb0052001c01f804700961e5403c872300662efc05480a503aa05d47a743239f9632020bec8c9014e0ee41dd8def170e130c10f8ec9062e0c3479186fd064638dc29c85830b4a24047be8b770c7a1ae4221817d1a3a228a261c0a707762e1c7988f171e461bf4261851b1c6e37b2261c5390b4a20d41fcc54f11590c8e37e8ebf061a22da17dc45f08ce2f32053c0a70b96277417d84c3014e36f42e5898c85f72e1c05383f905f6172c1db83228987029c2e583f9170e0bec5cd803504e2161c03c80530af6130c4c645cb87f200d40538b8712fe14ec4e283988af72e6c4f483dc897f08b485d432381863b6c75942fb85f6422417d80a71d6615ec43f42fb87f200d41db8323014e2e1c5cd807900a6087c25f85cb070a0fe4191803500f2014c10f8051060620ac17d44bf92fe22940ef43f99b560fe484484be94cb14e430c85bb115912fe6ad83f921ce0fe406a8323014e0c0c6378b89005229947e243f9970e12fc4f48323014e0ef41fc8f2f1b9a340637e912f12ae3ada4c6c2710b0e2632517c6f91cad27a60398edb1019160e310908c8aff15fc68043239b560c8a25fcb9b014e354c413827087c30b141794323862e3c8c37e84fd06460f2601a850886470c5c1868f230dfa13f4053807d1bde165c6ac90ef037e06f45cd864306ca0ef402a83e107f20ea467b911d0b061a9c25f83c90d120c8c1798e5100bd0f861de83e120ce12fc59446cf90ee42322dfc8e311d2101c42045859eca29ba07dc6cf2119029e2df80a71b562e1c43f80c50185029e72685bf00fa36ac18b8de90dee1b5c43f80c501823f0c07d81e71afa029c82b8585076e00d44f48a2f043e0bc440985ca945f3c5471682ee8b0b39342df807d1b5637a437b8609170e28bc31584830b0939362df807d1b560c5c6f486f70c122e1c726803514f243b47798f11043e23aa726c5bf00fa37a46d583170dae415c726821f05e2204c4d04e4d8b7e37a437b887f018a2e1c18a8e4c9e9b35ac1864d5780a643346ab4f398d5243ca6abd12f1aad3c9631e8dd511593c0e2d7880a9dff04445f74a2f862e3c0a3a8c10f215916fe5c387510b7d241e4a58857055223222dfcb870b7e00d403c805100a6013c6d589070dfa13f428490f31fc23c4c33449079b560c5c10f88e7862e0c0c47345bf9bde2e1c4838dab1e72) (ReplayFast.packedGroup 6 0x1aac35986491652419a04dc26d07523aec6cd809b0802032c0678167156d2e2e1dc809295d31bd48198da693cb121c1ae8446853716742d183651a8603ac14d43f587ea3d5c7d58d8092d7274c20389c88e2f141c7f4871691cb0a4456c8ae90dc210ea46bcdad16ad21860e085008a33150415585188d03064c43044bd97160b2a192c681064a0b0c19a42c7858625aa04dc9e301360b1a1aed095091d04e66c0831081af01144f28fca8153251443290c68127024c6e1826b015210746c740a981263b146e1834f01ae02a4183894d01ae36ac20888571192019c46b40a99b860d1c0f487051d8a0d841898ec711c236ac1e08663082234e4320859517b2005c3d884bd015220bc47240d79c8e36ac20883052096370c19b858b129a3b1c2688b772002215c492888f1296253c4a1894906ba04e40ec86ef0b5a035a5bbc4ad12892d9e1b0830522520902575c8331e1a2b66705828e93ab0c1474249079b46319214dc29b120d16fe40685bf11d216bc45c495b8dfa3f8433190f3052a19046a241eb9b420a52049c1eb0126256c2aec72513ba03ec6e383630ab9256e5bb895b048215ea4adc0930b16275456c889f866e188e4a1894b10ae1c1c49c413d92ea2bac4ad40938c46024c0f58241027a2772311c57b01260902195c1e31dee361c275862281272e6c2bd8b7716ce024c136821b03ea0d141e283c113aa383c20888cf0656078c05780b51b150cae1368b39129a21948638fcb193a195464c4093812615ea191c6fd1b4d024e1348b6703d6024a04bcc81191a11941914093843615f40fa8345078a0f044ea8e0f083a10447ab83f5028e024c195889f17d6078c0d58ee1012d227e432889e97d7219410f83228657051c27b84f9065637ea5b3cb67173707d41a281eb13b92e1e20e8e5c96cf2d9c2bd4b77883a0f125b5c4f71e092d9e0fa834503d6277410283110dfa198c32089d593aa0f122c1ceaf0a0915862c1832283d715841e0859d0b4607aa5b2c51d1b4a30322b0c59d0b46158412083c507820fd41e083c50dee27547ac8b648ac316742d1856104812d967d586489097212c7ab48cf84820c247ab48b1993208dc5ab478d919e231c41e8dbf116104a6094878c9077254441d893a967b02bc05a801a94ef0b8453b49dd8e4a0c544ee80fa967335e459bc9890216043407643f983ea0d142ce85a307f115860fa83450ac107ae18b830d06ca07aa1fcc3f919991586792856096573d5c1df4a8da1763272545cd2505ca40e2305d0111b36182a4b5c25b12d52a1e102824091fb09b4356859d0b460c5c18882411a86082c17088fc917b18a443b8e09062106960e281bf03490f8645e83e094ff09041849128864b070c19282f294c743cc19a4a0196d632d411b8b5893f7348c705875693e7330411b8b5a93d326340988d3b021e0bca1f0c833051e07241f08e0a93bb2e6476546239a62188c36b8b3893ab104479349d193f607ba4e7cd351b0a1222425c84b1c19262e4c586e6819f032c06749cb8db227ca168d01305a120a636b8828937f40dc536443f887e110c59b901c934f275c808489b913612820b4c169059126360088a629317275c2e249879f9601124b7c09d028916fe2df896e930b1954864498188ca1134595496f910a23646d488e891fb182c80844c58a921312478c93b11fa25440ee88f0920f168c483496b9a760bca483c6c30dbe33fa302c67b0c0921ee4c389d113761c1c43d48bf932626b4203886c9087210c45f49019abe3ed2473c6d711cd22fe45f8d07089a345a478c5af217105960b284c891cf1b7437086488c4706b46ed8e9086bf0d7c31148e186c2197c76386451201235e42b88c91296250c71c888e919b253c447833d126122de29c859d1e1203aa456cc2719e6332c6008cf491371b7437086e30c9114865948520912b306c4658c8e90ff230c6a748799c960a6243ac97d05ee258a431c1c91c792186093818900b2006a42ac61d0c4a1482424c1610ac520d683980b69057180421f478d824e3ac2216c42d09191cae00b81708e4f106c1e246ff9c42373a333c48d1c5640b4333469b925e2d5a344cb3d16ca31d215dc105057512f600a8017097a01620b8c01502e23492325cd4305d9180e03381d90e5517be3c886550c05154e6ac8d39093a127c2a9900280970a044bb89830096216a2e5cd1d1396118c4d345838b06226c4c3833d12d5161e2498b668b07226c19f833912dd15363788ed10509150643a84ab10f1146642489ce8987130c68c84511821130e227846918110d4620380e8832f21842038972831b00cc0cb818d1d450a7e14f84ab0952261214fc98b095a2602149c655063d0a064cb84ab1321087e49c888f067e253a0f5cccd0a9a22b20f0c59d11ad03be6ea829a81d71abc3528d8080db170c49f404780da439c023803100f203ac03686ff0c763d42075c06d01d63ccc0238031173603bc05b40eb9736011c01880b701d6160c09ec365061903ae0238b9b006202dc03680eb0776027c0bb80ef853e3bd2075c06d008e2e6c018813c80e706640c781ce80db01cc1dd8dab008e07840368073077607ac10f8e5f062e03ac7258367018503ae02380ef01d60a044098e4b015a0edc0188115052634dc39689bf1ff90a4e134835085030d948098ec2843f078472581eb008e))))) (q (q (q (ReplayFast.packedGroup 6 0x3afc05c80d3882225c205cc07513d20ea409f9087185e251204ec58b0126026c02a80330aee0c5484680d304ce02e41de804700ea08ec39286e10622218c8438c0f0ea2282c1d4809d07ee25c205cc337077a1014023807504761b8403b806105ea3f9c20885c5051e032405c81c91dda0c448438c2f10f60a7c1f0899b0a81045e3ac8d3f0ed2313c50b8c1481a701541de8093013600cc2bb831504da011c03a806f04761b8420884f90b8a095c14681168153099c1928354812f14a478740338126034c04d8055077a00cc04b826702320a8c0f5804700ee08ec14880a88233101402387250b1608ec18583091d0e0a441b189dd21e611dc0b58d851416046419a40978126011c04d809300ee034c04b81eb006608ec0d041eb8e4a3bdc2c841a183420a8c054cef701510686148829504d2069204bc093008e00cc04980d301361c9418a8055043608ec03a830b0612025c2c88b990892261a04bc3bd080a1c9403b81a104da0a4452880b7059a096c4288865012d0686392858b03423614165825508ed06860d08865043e025a0d0cebb10421652019c09301a6026c3928315008e0c2c18486310066099c0f581a11de907ae5f78355021a351c19a853921e500ce04d872501a6024c02383090c620c2c037823b00aa0b24019826d033e02bc5058373024e03ec1954033812600cc023809b00aa034c11d830b0e4a0c2431882c904361944134857d080242342d2852309d63ca44a281eb049e07b43a3870b0ba6113c5d08cf91a16009c5d445d39a0629bc61542c9843601dc4c48eff025e2fbc1368449021a15f484690f30662214416445199dc62132069c09b0e4a024c03b8047043608ec0698ecb0ba6099c148863b0892427c58e8fcb0a3118ee5bb894c8ba7370c04d87251d96034c0498047047601541de807706220d9475f81f90ba6123c20884f709f2137433345d38e4a3b2c247858b1d760a4412a84eb0b2b21443114477891a20bc41f40d381361c947658093008e01d4037821b00aa01dc06983731dfe3ca40578129089211dc200834d094a2a3479d8fcb1931100603781e31c7d034e049804700ee034c4c480af033e282c1ae832b90862512069c4010126011c037823b043601541de809b0e4a162c195826705220cdc03b8a8d0442121c0d08bef0032380c4c1885b082213e406982811a961c1c1b089768657370c04b83111d7e07e4195821e8803024c04d87250802011c03a823b0c62300c0878e91060a04c41a4832a8803024c023807500de08ec02a83bd00ee10041338291094a0d841bc834d0bd22fbc00c841101a5129618888531d7e247a200c093008e08ec10d805501361c946e183111d7e07e4224832b043e0b267e588ac83d71294773406d86c60b2202ac093008e01d411d81eb077215dc36f86d90dc2026c8468fe100aa2e541d480191c0e10bc03643a980ea282c12b8ad880db011c11d806d20fe18ec826831080db141427e81bd037e13bc250828f08720ea202ac1eb013615dc8468fe10126011c10d83b90db2169c02a858b05ea01b44888a8d03f2260c6d58d870a0a13f426e897703a2134440590bd0de619543bf89b5115240d44d741eb812601dc0f58b8b0136165420089dc8b2b024c02381eb061608ec5c5805501361c94355895b01521bf433191110b2a38ac39a80190ba51aae0f5809317160154355836b0f6e1bf426e8bef0cc600642ca81df0e691aae1b5812e83d7026c36781eb171636aa0f5c1eb0126011c10d82f50b1621945468649929a215c47d8939129619540ec8f028c7b2624057868085fb36ac18841eb9716026c6d58093008e08ec03a8ebd06220bf418a81ea8a33326464e829317851296227899c88e342ec64c43e18a320a7a055c3111f06421a04dc09300ee02ac37a809b0b3a168c2c582f50c7a39fc6d383f9077a333435b86a51a12101446d86e50b7642646dd8ae9025e06ec0de84a5087e26fc3e9829b112220dc2e588f08537213c254884c822f045c18840ab81360ef420880931b76426403b829b0dca1b64370859d0b46011c11d8075015609a47eb80b714a20f8404690610b8a377480d86ab191206f418884711a4d02ae04980470476026c1de841121320a6c36c86e10b3a192483085c501561ae435e834b062214040dd81bd1a4e23543e984870d5502ae2ce829b01360ef420880930c921714830804700de01d411d90990dca1b7c36c86e10b4609b40558d7f20361aac2748c89215206f418884a51a4e3a645b290928d57407c0fc4649808e01d411d90990b46375432486ab04ce0f82355c06f00ea1b7c36c826d051a095c50586ab1e1242a2355c4110b46375436f8b550b8236ec36c86ab0a021b0c0dd81bd0bfe43dc84146ab8dc2168c35b84f9217e29cc30540cf819e1e1c1ff43e187c20c42324c07515d63c341d4c257141504e62ce85a30d5a04e214dc09b01260ea484c86f7008e08ec14d8310887729443c3409b8126026c2ce85a3077218f45eb81e108030704877409b812601542ce85a307721bdc6dd89c509fa141435e86ab037a06fc0e08047165208ec03a90110136100413488e508751006136840108772e540fc407780ee011a200c6e100da095c21d8fba875316742d1834f0d5a1ad409c41678476011a04dc6bd077201542ce85a302ce026c6c6840082cf) (q (ReplayFast.packedGroup 6 0x10dc6ac443b8836103602a815f8802057c33444018b3e166c68643f78b3e166c88c866487c3087c66941c38386127a1d0c47f0d6e03ea1bec61d0d4a1abc4d34227844e10321aecf5108750cee1b08a2e8657120c82043259be63912175c4d30cb90b7e2d485ab0e850b067fb824685230efc2aa8240851f2cac12041c3838607244b742898d1220dc42f8bd484af436c46c88e311d21c1c420424d8936073a0efc23b0789069628e864720b505966ea875680ab01540afcdc3017104a622d8944815707d41a286c880ab02ac392805502be0bac1be81e3051206940ef878f049a09a401b80af0312375c4138129214e059436a8d871e5104a60f185010db20b7c0948f0b1be2210c41d424d86ce09b4697824704ae352c50541df98da093463f41a585120d9c0f1837d033e13ac0d281df04d90a261be886518da31fc0d2824d98f21a644a741df8f1e091c11f8289136d06966d98e14830f0a3c4a6415f81561c9418a8055129a0df417581e30c4e37dc0ef82c104f2057c13480b5034a09340c381e0849b25342758290834b31fc5df8c731f3630f20afc62703c60df40d681a502be13ac5f884450bae093441d42c186fa0b02175c05506fa2e7a166c94f12720cec49842c9860640a449542c59cb60f02160c8651de50a4e148894c80ab370c02a80b904b70a4c4a640558172096c02a42a385da0bac14ac6d72155096e814886502f90156055829500de02e43928315047e0864151805504b64292151c2cd05962944446429f87820f1420883b280ab02e4136894d19a6015477942958172091a12dc25b1d1d02ae37b8dc10172253405582938f1e3bca055c94d0172168c77988650522322405581bf0b823dfa148c4ad10750a3e18088f8851b252c42b82ab127109fe34f8ebf19da2e5a12ac0b9006636cc763424f9366101c4cc4197832e25e2070c8610c8902e6006803301c225fc29d909b049e02e419b858b0c45093e208873483db099c2c58dd7113d05ae1db88ce8173003437e80b9006605ac29d87b71dea43b484d83150af615f471b826d00723d4452881ab02d907867dc875719fa02da0b5c0b9001a1bd487986c281730034019853b0b1602e4070897f2136169439285790afa1bf471b826d1d5200e477180b70e6a05ac2ca40e1806614ec0f6800c817300cc006853b03c2093c84d85a5062a15e42be80e11d5200e42248473076a3c6c37e84eb225e3d445288e350356449405c424f8a7607b62ce8e6c83c300cc00680e11d5209a401c84eb14a227ec43240e18066003429d8fe11e36078471d85a4819b169418a872501020334070416d8776090209fcf99074103be42d898312ee1c1c140400d862e0c441b2800d0c7600cc29d858b048200d41dd83b700de03bc4bf909b0b4a1c941fe85790afa3b8c09f82e30c8a227c0b641a1979232e465a8293183905b613680b714a234a4167413f82da1652077c033001a09041dd89c50c7502266558c1f188e022465140cb819611cc62840cb893a127c36b8f5e801b07d41a280cb0c760034019853b072a0c4410482e105ce082c17280ef0b4a1c942bc857d0c8a05b409f826b129a21940d08ee310a202720d0c41109f6212441a413f84da04fc771835482db315416b413f92fe0e5429d80a716d613ec245816d17060b0422340ef83ea0d142ce89c50dee366c208898a819718ec00680330a760d9c1888205048202041d485a51a8604fc179811b058a03bc24540ab8dee366c85440a7876a3afa04dccbb179a1174661400d8af6026c13381a100662e3c01d853b073236cc2c580ab0b4a0c54392909b001a09041dd89330b4a3ecc127400d9f2607d41a2823b08920bd412781270316065412a8d25062204a400d8d59014e01ec06583b30c9231ac65f8ca716c217d40848021001904e64bd89b10e0e265a055c26704d6167435a83531cfe04e409588fd0dc202aa04dc0330a76026c2d2857d03da0eec13680bf131107b6019853b013616942be803b0732046412040b990a202e20d5ceb1043106860d0826700662e3c01d853b073236cc0d585a5062a1c940f6808104820eec1db87b7094907b60fa823b068a07b418482550c62093a12ac127031606544fd8a7e849f04ac1aa810d04fd07b61888d59040a21a20d5c59d0d6a0d4c73f813902563e0c488906d1ba90686019853b0136169401d83990afa04640408b8f1b66068412083bb0f6d068618888531ab2247a08cc1f5068a09b44c481270d91026e019803b0a760e642ce8e7f1b662e3c1888119013636ec7c1409b86ca20a4179809b038606f40e4863d035617a208cc3111a5a082c414860a8173320c60c8c871802318a04dc9cb0135027664586551919026e41485570c15024e1a28a9517da2a7a02ac85104aa2192019c0930066015404d80b88127024c023809300aa00cc04e823b00ea0c2c1d480190dc23bb4069c94d0956251a04ec09b013a00cc02a80b992e210441de409d8066027404d809300ee0154023821b047601d405c83a88157042c09380aa817300642e18577211a1c9436f86d90dc23f841ae8eed087e14043d68843037e0a3c133825507c2158204ec09b006615dc8468fe10126011c11d809b006615dc18a8055077a346c04e80b901a601dc1d484eb14a102e601985770136024c023823b00aa0ef484686e10622) (ReplayFast.packedGroup 6 0x36066805501920d4c00681a703d619a2066c00d00aa03241a68353034e1b3c12d40c9819a032400681a70cd20f141d087b6819b03240068055046609ac0e381a08193003402a8233034e03241a786b90b3a168c35a86150f1e06b2064c0c9080a003402a8233034e0cdc2c583850cd214e416388b9110a236441688e88193069c36781a7001a015411981c706060d541338725062a06b44068847040e2fc4256853b21da07140648551019a20cc16b83950419081e42384ad1f96336a0e3c00d070906b677988ea834f166c0068a43034e015402387270fae222a0d3c41b001a0154023823304d60fdc1c281a186061a2441e412988fe27740e381a681d716840754119845e2db2007cdab017100360078055001a03ae1a786b90171003600780eb062a43b4006853b008e1bf471b80cd042604a2006c00f00aa003408c41618f520952006c34f0d72003208cc0eb00aa0c4c1b2800f008e43b408c837b0c8a0b9c094cbd9119104662ae80b8801f046437d859b01d614ec023841b1dba179c6ae85b30732003c6d5816104fe35b208cc41b1b560c5a075c1a10065035e1bc8dd28147106c380859f1cb1015602a853901ae167435286af01460d9c08c81ad01d6081c3168cef02520ccc1cc828b006a08f2094c11900aa035c05180eb040e095c08c80550a72035c2ce86a50d5e028c0d6913501d60b24103862d0bfa1684149812884af36ec09742078b3a081c42a40eb80aa14e406b859d0d4a1abc05180eb035b276488c83d281d7011c06b8119014601542ce8539053a06b4075862d0b8617fc3258d610516383419983c083c300dc09841ad808e015406b86a50b42028c1b3829d023244d435b85390b1618b42ff8cef1032170c0f087a91d5208cc0d641e180aa035c35b85a1023244d40f041ad835a095a0f0c04704661e3c0f0429d8146035c02a853906fa187476a81bf1911046606b80550b4200cc35280a30b3a342435786b70232370c188820502da13f208cc6a50b3a34242d080330d5e14e408c80eb1a8622dc7698333062e0a2c56e838282331a942ce8d090625028e02a80d70b3a14e408c80a300aa035c08c829d075a14e42ce86af0d6e08fc1be862d0bfe42ac70943ad80aa035c08c829d0d5e1a9415ac247047e01bc4eb8218853b04640238233119107864098c7918de057e22f8fca8233015406b86af0b3a168435b85390b160bd401987a90232188447083f91d520e640d68011006a3a041208bd914ca16fa08cc0d700aa168401986af0d6e14e40ba81191d520e647698011156e37940dd85008233035c02a837d02da2712051d1190145038653c87b681af035c070824700ea08fc14e820706ce057c02a85390e4a426c07d81191e0e33540df81c904da20d427581e0823314e439280fb19aa046214ec15f00aa03ec07080d7053a077c02a815f08fe1edc367429d81ae03840af8055062a1b3c0d2c23f01a2367a06bc3e100aa14e406b815f0b4a033437e8e3681af03840af8055008e035c3158591053a24142ff81a5101a084c4ab8b4b18da1fbc3c682491b95035e023805508920ad424283ad006e035c31e83c0856b03840af80550d9e241415a43e182be1b3c02a43ad82be3ad402a4207840e08fa199cea904d90b1e06880cc856b011c40686fe83bf0eec12340e182be015401980fb0a7211fc2d286cf0cbe1984070415f83be057c2cd8055148618aa0efc1df00aa11fc44541df80aa057c2cd81a114863b2c2fd85f90a7208fc0fa83450bba0ef438080df0826212a0d0c0470e4d057e0af859b00aa14e40d081df0df6104c2c8871f053a17ec6ae841b09aa05ac144c77720cd077e0d0862b00a906be11d9079147e0a3a0d0c41b034216cc38741a182be106c02a8dc3034211fc89f41a18a72077c82f88bc82bf166c02a853902be18ac2c8871f035e17fc20d8dc31a9e374c3bb84d5061a16dc0de8e0d05e5057e6e18d4f0b660c5a046c4ef227d01560af808d0b420152072c1dd1c6203920b0c41b013b353c46183c2811b370c1d6808d02be0c5c1f0408d851210342cf815f056a0e5421681a104d2058405b808d0116377c16383bb1dba0ccc428913f1a9e11cc4d485b102fa2f046458a77013a0c7c60c42c78482091c20d913f1236353a0b0cb1f0482091c6968311041608240b08e60834310d42168289056a0e54206859b0b3e057c21d89690e02374c89f8d4f09ba104c5ce81bd08e626a4536889b08b60edc0be823b062206841638851190a321c04e8c8307ca124c4e0445b881a1c042cd859f051210ec20989691dba037c1e1884b04810f861f0894c886b0a2421684eb035910b614482b5081a120421d913e856b1034144843b077a10b415a840d08760f14037887f077910b61d6840d08760f1403a806f0b3e133c1b98f830b62353a1d6c43b1dc60a2215ac42d075a39820b0c0b5015e058400d843502390a26144815f02ea1034144815f08360ad4037823b1b86167c26a859b06221a7c43f42b5881a167c144841b09aa0ad421fce710b72275215ac40d0b3e057c144841b078a0e6400882411d523b741888d2d150e2adc85983308513103415a815f087e0c0c023841b0e02392409782891d521c9a21fc40d0b3e091c11f806f0876135421bc5551cc23b744b481f5068a1c046a780df227e392483888c309de))) (q (q (ReplayFast.packedGroup 6 0x1144c3845f089a00dc5338f2916410d7e2248485130d0a66504826282f30a647258178818b0314116435b87f60ef2112c2251f962d8c4188c22849b0934373435182160c5a1a4c02721910ce62f68f90866324e4447833912610c96473849c862b17cc2558f36855f0da44ea8279055d0bfe7b28f7285fb152416a87470e161d1469f8537043a3dc47e9883081d70eec07542e381aa0032034c493008635ec38b806885af14ac11b8c2912810b262958c2920110b1e07c800c8587094c01942c189721db215ac07700190ac6441833f118d0a761e083ef07890a6e4a6830112750a4e6ea907a838f16b40e3428f847e011a144c8dd0d7d09fe0138f4b1f9106d65358e8b02fd03660da80d90305094e725800c847b08f412940cd9c960332135d01705b10526897814884b70a9c17f837684ab1bcc1a8425388220e9c3088e75080508f620883a70db2160a035c06b008d08b602380fc8427067c59c420d9fce370a104cdbb1a81081e1b083651025080e2b8825284030bdc492418b8a96062a0f6c6d91ca907ae2368fca83cb04542cb41df89ba10ac5bc85010dba40920ecc6e705c644920b8c17116b9072e634823716a5071e05e8aee838b2f3c11b8b42835f03ec8658c9a82e3054c5e7410da1e64412085d0e700ab015486040c78dce0b9c8384055821a042c02a811d1c9600cc1208b8f018d04360858055023a00dc0598d790f623e0c08883c31d420904137855502e20c445438d59149e39a458c40c79b86031c80a8310821704740598b3881e71eec4bd4055823a06740978d79099e2ce4088810d021606bc1a3873f06f607947d68d99060a09040b880f31b8a0154240828e835f06746bb812f1af2043413281e71bd2140c36a9076835b10e427740c783ce031c20a41ab92ea267c150890e823b107407c80b3023905c675081e51b322d9a08ec0b1083a06ac120811d21ce34b208ec171083a01c41208ea11b8606b454382091cbe047475086091bd21b5419883c508e606947548517156106b603e831082e31074750826502e20c141aa83350daa37a20b8c41d02e206ae6cc89d5078505c60b88354834f14ec01941a588e60e620d0c2a1123106562e782b0828b123c67d8145120d062e13d804d040105f62a4820282e3298c188416d8cfa1bdc36040a9815222c20b5c0832265058645382a1110d04f67778c7d046233c209cc99312e610cc4cc40998982026208cc231023104a62e4868c81f73f2c64d40ef84ba09ba075c00d0bc50386006827681bf063471140d7833a2622066c00d206102e60ec835e815308c45b440a38a6e14ac64c4075803201be2178e0680db01b4259405589961322007c6450a41003602a800f0d7216742d186b501d6185402a800f01d61ad435e800d00de077c27e406f80aa003c35a86bd09fa015400780eb0d5a1ad42d186bd0b3a1ae41a785a1001a099c19b858b047e275c808806f1bae14040de81bf0eae1b8416080ee80df08fc1fa81f5068a086c208906103963604300892b090e0a6c4d0400f801a003c03780a90146091c03a80e10cd1028e006800f0616015403780a9019a02e413580fb01461ea40e0836302523a1a066c53b225a1c3c0b585b309a902a6007806f001a077c185816d03ea0d1420d80a393ba02e2037c06f00aa00cc13383370b16028c6eb83850c45028e006800f00de00cc18a81a4813b13d42d6835a80df003c37d841300de106c3878b9d0b6a17f4144408d9926119c5e4406f801e01bc019866880df1004007c00f00de1b3a007c05504d6003410d808d001e028c76b809d015201bc4bf8267019a2e4c6f08c4b195e257401387ab0e9e360c66340cd819a0e145cf40cd971230f46388c730a6a009c1f289d081532e3465c8c75194214d4013865703de1d1c38585f31969028e04e800f001a086c54689a10cae253204ec06f013a21940f68054813b0e14007c06f0d9e01bc007808d80de1b3c02a800d00de0234051823f013a02a40fa834503be0cdc2c5898d025e3f9c1a481950316349420887ad0e4a0c5441386d51d2213346f88843019a40a442c813d0271033610c8d6103f102a61a6812e813b023403780a3070a112400681df0139028e0b08032811b01bc006808d03be1b3c05180a900de2534256883b12760c042eb40a9811a0e12051c06f001a02340ef86cf08920e1404ec94d173e3372046c06f001a0154019853b076a43b40b6851b0a3e15dc43b81f501720d141a68347060a0de41bd86450c9e18ec0fa8345072a0f5c7018171035501be006859f0836027426a808d047e091c0378436813b003402a841b1dba25a4046859b0b3e027438080a301be374c56a82b5037a0d541618e12813b39c404e89a90c5205f204ecedd1f8e1c0c73881bd0b72389415a408d801a166c2cf841b011a08ec04e869f05f9027604e859f001a0234037841b10fe1352046c00d083625a404e862b0b3e090405484d50aaa398421f8d2d0f961c04724808c8153003402a841b013a18ac2cd859f04ce090476e89691a9e037c2db81af1c1a0c1417083bf0b620e64192801100260d541ee90a708810276006859f00aa106c4b480cd0622027411d8d4f0b6a381477180a8813b0334188800d08360904104820b1cc240ec04e40cd81ae0152006c04700190326064822d19d1032665a823518e9) (ReplayFast.packedGroup 6 0x25dc2568de903561b5c037405b9c96003402d81c1819a439c43240c390f2030a0bcc179179d069e49c894b1286095442b4179834e0102087c21b008e2f62034c10f112d01565f3806900aa2f8a034c06902f22d1202ac05517d207040348b45043a2f741da82d717bd01a610e8bdd077601a20e0c5cf178101a610e8bdd076e2f8c02a8be9043a2f7401a806917be07047bb821b044625645d341c180aa2fa42e685310fe21ff40e08d67176907063f68709038208c45e041c18a8e01545f48bc105fe02540e08c40843b2f9c1598bc083ef173451d41f18eb234fc11341c187c6354c5f04069978201a45ee81c1168a07366dc8046838301a46298bdc80d32f9c03481c117c605e65e0805517d208e42e880210a1a0bfa034c0771689015615a8bc1168a2f9c11c805521762f7202ac05517c62d145f38179001901560f88405001a00cc0e6853b178203547258269066601dc274847308fe2d1484d8be51c5e35d403e822f00d2030c02a8ed717bd07360e68609001907c65ee81f1178107365e081cd17ba07c616184bf17a907360068be703830eec5a28179876a2f7c06a881c80d3008403441779112248c19f892c82bf0d2c0b64105806600e441a40f5934a429413b4093996a151c65040458a6214ac662403380660d140fa804501260eec1208f1c808b0d140fa80f5047e011437281cd0db607041b38361045a203400685e481eb01141a281f50db60d9c1b0823f1bfa106c40640938db60ec2022c0450ca203d2022c045146e00ac1a290c915410116022815f1551011619381f7020a28540138aa11b061d143848045151200cc1a281f506ca0d8429e83e1061e3b64049415f83ee2a8450a8027130a0d12082c345154207dc50a8651069103d602288f51511011617a82fc80670fe407a8045005204141a28033151208a42a4836506c224ac3288eac806705e4725803302ee057a0bcc177001a057e07a8aa5008a28540828529068a0d8c1b3836104e209dc11182dd13c61d2454c87fd02f103d60bb80f500ee00341b386e50db60d842f0886481eb03d41a281f504821b9436d836706c2203400685e0820b04140af8a8102ee28a41b3836313c62c445698361064e181c13f8173066105de04f83f682bf057c1248105209205da0afc105154207dc124827303ee0d9c1b0815f04a621920bcc27f1e3235520afc07701e90416022810502f209f4596832702bd05e6550834503ea0d9c1b0821d1aca05e2082c345008a2a8416a874d0e6229641fd836306c2100459a8f6d157204140f883550d76248459641f1808a00a40b981f102491006022900714b10fee1fb8a2887f33ec41fbc1f702ed0fd63798e6487c311e48214343890a18aa18dc5531bd50afe34b831b057d05160cd809109723d1c07183f30a3e051215fc343057d075e0eb8ec083e3119c02241a787c22f0c232860d0a7e00bc0fd87950e9e07c40d38bbe87d3011c5a143e18a762f4429e80410caa0f845e485cd0bc6252a1f0c3b507762f1438d8b4287bf17fc7a043d787be11cc1cc801100260fa2098c10f007604c21e9c19f166e225a1dfc9a5016d0b8e4f78690842707dc109425b83b6096a03ac01300e9084637b82e2834f167c0d34165842e147428a816504210ef60c981f7180d0b1610d82c4875b0d9454543a793aa091a067c031019d0e8601b868087070d8c71a437d83ee2ce21bdc4dd21fd09b613b826904d90b8e33d890c858f18fc3354179847e05e2158c03b08f63872157c311150e0c5a134c077083a09a407c422b85622342081c103162e271a0cac5cd126d047608e86f30dda26ca08ec9790dd625f2075c2771d5609c2020cc1117a601041598bf281c73d1c25c851f07e611147db8114808330440208b47076e0eec03b8bfb180a0034609809517fe038c0758bbc82173b8c3d98e97073103ae2b8822b1cd5038e2a38d5317a60f8c1188f730eba036e3f68709188102562e683e50e6e0dec3fd404197a6304406d8b7f0082304c2e7809501c60e0c60240959822036c5bf80411826173c11c806101d60254422881d17f60ed4602815717b600844a082af0e921d1c3b387fd0e16065439b856704f22ffc256851909ad025660880db16fe01840208c130b9e08e40758a6102ae2f6c08588e880830184075853b1d520b8c40e8bfb02ae2f6c0068aa7023a169404a805f0081036e608837d1826036c04f82c7076a20745fd42c780c20b1a1bec8b517f6173c06d809f00c203ac1da80f910dd03ae1be8bf304a603ac5a385c71822178c1c1c2d7076a2fea1becbd301d6314c5a340eb9c960e0c5fd80eb06f90e0e725800d11fd0df65f98c110b8e2f4c017852b046230a46c1437b8f6a10221bbc2370edd08ae1188bd280832ec41bb804104560ed45f9422b804208ac6c187470e1615247e584ad1e7901061158549008200846c187450e122fec7ec871a86ef00846028bb10456152417f8bd286bf03746bd41699b0a12f43ef816880b71c042ec405783ea0d147a8805700b633ea103c0af099d07de0fb82071ac907de1af8045040e07dc3a687930db6070428090c5130207ea193c21b064d0d7e36d81c10a0214140cf872f170d0bf636d83650dc60d847b1420786ee081c1af8f1d158a0d144f68a8905fa1d92103c35f1e3a3ccc1034377808e0d7e3d4821b06be)) (q (ReplayFast.packedGroup 6 0x15c09682dd05a213c40168a1d15e22b9c4f88695033629d456d835d02e606e426d8a470fc21d3c3f241b989e205cc0c4819309b606fc3ec87970f7a04948ab837315c5066e0168057033500b6168846500590646028804f077900b6109811b00ae0b741688191166227fc0168a57005e0d8c5878091150a06740c481930d8e2b440e08697024e254a016c057068a0b4401683b915fe0c94597419185ba0b440dc802f032106e616885330371084e168853300ae04b416e8a2d144e11ac0dcd1470fba0f2a0cdc4c705a106461758b32823710741a24057868a0ccc146811b148e015c078814480af015c19982d1051a046c52387e50e8a1e5c09290a5028b054c4f841258122023c1a8411b82364314199411b86660a3408d8a4704260d1208dc2d1051a0c9c57191570f7a203c2f68a3115d9015e14682d105ba2bc4296833309e2067c0d18a47159a11a434b805715c606e42134057851a0b4419981a3159a067c52382dd15e205cc234812514f60afc55780b5015e02cc0c8819b068a051408d8adb00362a8c02b80590f4a29a456b876b0319049634b84f509e200ac71388150e8a1d343a58ae30f2e1cc43f582c1024a209456d800b0ea50d964ef8a4d00060b52146c28d06660d1410983650713008c01689de86cb0b4423282eb22ba277c1688465005a0bac501428d868a0ccc0188365033e0a34095436586ca0b4423283450772292c20c8a5a86cb0b442328345066603c401882dd023e00b422c82eb16662c9c1b18b13028a0d72199c12d066628721b1caf50f460e42199c12d05a200bc23282eb145504b609682d105ba2c2c1998b0d08c2451c1b287e0866704b416882dd16160d8c56f846506662c521b1c38915f20f5c58284f5079a1eac3a7872307122be401387e51e860d8c1cb4389889e455c3e383658e9e10f21b1c1730561063627a84f310f904b616e812d031a2bc401482dd05a20d8c599418d85ba0b441da83bb160e2ccc1d08a06825b0b4427a84f3025a0ed41dd836506c2063432a84af0f921f3438487970fb63d241e691470711063627a84f31606280c021839f0f421e743cd874f0fba1e9c1e6914703190d8627a84f307621e741e9836116050f4e27986551e9212bc6b48afc876313cc38687cf22ae12bc32a8b2686cb113c1b28afd13fa2c9c1d0c6550e350d96230836509ea27d450189ff1e920f5c3cd8e2913ed0d96230846909ea13cc00f83a1079a1d043d2876b00c60e7c525803b06c90e8627a84f3031a1d14384913d07132bdc1eb8afe86cb112427a83cd0f2e1c747c28e1c831b06344a08b2e831b0f5c4a08b12825b0b440968aed06ca1fd42088376825b0b44096802906c504b6168852d09e606344f883b900ee2b5c7a486550f3a1c243e787ed095e17cc224846908c2086c096418d85a2250427a84f30e8a1d3438487970fa23d241e68ad715b619542578469089e11845238ae315ce0fbc6b8854f049504b65238ae7031a04b21bbc4f509e213cc4c889930856263a1b3c46505a10d96168802908b22c9c1b1c46505d50d861cf804314050d4653d8aa315b50d260618a92868b030c54e433389e619542578b2507110bae27982ea85bb030c16e4327889e2b8a16ec2dd00190c967df82fd9ade3d22175c5ef1f7d0b7620e8a9c85af149408787c485ab13d4279913c8447151c27a84f3044601340f78f9907490b460618aaa8587185c8328fa4856b077487c42b383aa0baa154c8910182228a153c5311c8207ba150c56f0ae22edc0a98b508137026c1508bcb08aa0102152c7fd0e6d0a8604d845708de32fa019c03307a5038e01980e2828b00cc0a2428d80662cda126c033049909f6019835084d300cc19241d9806607620f2c03303c9031e01980c681bf00cc06f400f8066003a133c03307410956019898a84a700cc1684239806620aa0c6c033031908be019872a80e700cc039422d806615fa114c0330d05089e0198a0c81db00cc0764221806633da10ec0331a4901660198058840300cc2b141cf806617520e3c03320e504560198114838300cc75241bf806635f20d8c0331b5d06b601986e6835700cc0e741839d9a10ac86b4161888600cc830860082b72f145e78b43008a0dda079c52b0989030e061815b02c20a32061c0f31b2e030a0adc0f30186365c0618e7301e6370c1a6834f10ae056c778830b037e060c6ef82671421056e4a789310ce6223c0ad81d501e6030c2cc89250c7625343748e5312963b1c26e8dab1292104427881c712850686100893883070e1414640fd801a09ba079c0f302c2030c1c2878f03ce107406240f381e6194418b8047018603f420e8d9881fb232407e81619c96030c380800d1c2d03ce07988eb02c221c415482a51362394c4bd416181e623ac72589b1054e35d44bd40f3a1ce232407980fd90ae0aa44a540f38186003450840c380b607a46e9909f1aea016a037c173025e0304110806e8183048c4a2406f8c56010202dc05b018606ac037805b154e2192037c0c100de016c0d089b28187070402d84ad01e5030602d886500de02c44be406f80b6219420e805b10ca0704079807701f2027c059806f03b605840d8833f095a1e140d587390c12134426e818302ba26b4150891280e301d40d684a080df016c061886500e2079c03b80fd0182378c00d81c101e6) (ReplayFast.packedGroup 6 0x5ee00487bf0ed63d2458a412d8f7e1dac002802d0f5201a67a48aec8013001427a84f109e6452c084842308420024080850f0bd60e943d0879d0e2a1f3c01684f3095e01a40968a47072e28f452d83bb0cb6277c5208d33065a0b4c0a0c639146504b6016848515be2abc69a819b1d2901a600781e100af003c0168f97148d001627a84f109e6113402b8423084200140db405789ea13cc3df870d0ed61e441ce839f0a0e3e72014c00f005a2ad40348b0c801f0504116812d001e015c01484f509e213cc226817b084610840dbc0090a1623bc1cf417b80ae08b40968141089a003c01484f509e61efc386876b0f2229541ce4141845a04b4016834502f606dc27c81e50282015c5298467037e2c9a116c02d068a05ec0db84f903ca05041dc822d046b294c0a989fc845b0d140bd83ef036e015c27a844d045a13744c7412d805a0d140bd81b709f207940a0800f00ae00a45258afd08ce04b458141e589720fcc0f241b7846a05ec1a284f509e610444c78377036e264211ac14103be015a0bdc14100ae08d40bd81df88ce117c52b417b801e05ec8a687970f160e2c02b417b846a050402b800f09e22c3c52681df02f613643ee87910f1108d611684df09ba13440a08057001e08d48a680c30f2e1e2c7e6824b08ce28e2125c00f00ae030c1a28029005a183436886cd09ea0d8c4c789a306da105c4cf4235845a13741a284f503be10444c7422d868a13d427884111325077e0a0805708ce29320a0c345082200b40a0848309ea13cc48b8183132105060a0834509ea13c4208899303be13d4278889d1325077e0978abf214d05060ef8141005a084e2c087ad025d077e0a08345005a11f411681b789ea13c40d983ef1326060e0ef86d7030506ce24e8295093d05061a28411023e084c01684830eb606cc1168d530282186c2fc88c5065609d20d9c345045a226404c84f909ee06cc1f983f1049906ce01680991aa6226419a860d0d9a13d40db81b30d96138426f898f114225b44cc833d0e7508b611a834484270d140168d351d2a066c1098e9f0022104404c83dd1aa6145c1ef8e7a842700b41a28d351d2a066c74f80110bfe08b46f3864d042600b469a85ff068a3a540cd822d12c2379a116cefb082208b20cdc02d09ea13c4279848308fa3bec6ac819a845b13d427884f31ab226f2109c3dd0b0208b20c1c6d50305015e02b823d0425015e02b823589ea13cc2088990833710444de405780ae2b7c1cb819b046a003c586817b005a13d4278824b075622aa125c00f161a05ec01684f109e608f41d588ae846b00b41cb8509006a092a0cdc39703362c3411a824b82a627e211ac3c90059066e2688fb280af00b40cd800f00ae0ed41a4421389ea250a02bc02d00ae06e63d48ad683371ea456f405780ae066c03b81b9001a2bc20dccaed1e921e843a78525004e088c7e48a69046a059c561419b8782015e3d4802c803b3d2416a8a02801f00b402b8a0f001e1ea450e400f8426066c50f801d001e28940dc838700ae283c511802d09ea13c427981fb0f161e5c3de83410842108c50c851100163a544e783d11df6356451083ef1379084e0cd8a1f0372015c5078a23005a13cc1dc8a2b13b6207c3c887cf095e194412b862a803b015c507802d10ce120c0078a25037213d427884f30a6e00bc1c7878b0f221e5c3de87cf0682108421184af1432144400586511d2a0f44315812f0cfa3b7c2738a20801f00b402b8a0f08fa06e40cd8a1f09e213cc795812f003a05cc29b838f0f161e443cb87cf0fba003c2578a270ca2136c345862a8373015c507802d0892117c2268a27144a227478f419b80ae283c01681b90f361e9c109844908be11345138a250bfa092c5108af50335084e0dc87090f1607ea0dccf491455003e02b8a0f144600b458085fd1e3e125412584bb14422bd45518a2d142614e435b800f0bbe3c02084c5f5021210a2096c52905b6452a02bca23025a015c50e412d88ce04b450e815313b606e450f8a2b037f0bf470d41b98772288a0cdc5f1145904b65118057877610c2016c02d025a015c1a2819b0776276a0cdc12d00ae28ac11b812d00ae00b41a28a2b05a20b74516852d076a195450f85f31a9a0b5202bc02d068a0b4402b819b07760ed44358e6f0caa11a438d8a4a833706e40df819a83830ed452541bfa1a60b420cdc2d1037210640cd8345005a0eec4fa41b980ae0d140168a5b02a60eec5014057805a0d141dd805705a2066c20f844f06c1066e016811b876a0d1202bc345005a0eec02b8709076a046c2058a02823700b41a280570e12046c1da82dd05a20b545838b0309e63d2432a8db50e9a1f442578461218a2bfa08dc345005a0eec27989fd164e3cdc1da8afc80af00b41a283bb0e8a015c4fe8941164d015e3f68745068a00b41dd803905ba0b4423d8399076a148c02b8db516662c1c32a82370be5015e50189f50832118486289fe805b0b4402b802d098e0d9c016c92f0236015c09682dd05a213c450e8af115ce1a5453a8adb005a1d143ec84db02e62a143f28a46805b04b450e82d105ba2bc402b8ae714ea2b6c34a811b09e200b426d8173150a066a016c2d105ba2bc401687e10e9e36d20cdc2d10e120d1416e8af100ae2b9c53a8adb0d2a00b427a84f105aa2b5c1f7848f137208444dd402d8236)))) (q (q (ReplayFast.packedGroup 6 0x35248994071825208f44c989ad0602075c3c287af0e52074c038886d117e358c7d280610736032e06583c080e31a2c0b98070826711242488dab138a0474094812d0c1e0c040eb877f10021e143bd87390efa0d6425a8181096e0be43388773024210943e087a7079a053432989c307ce006a096c17312f626d44548e790f0a1dfc39c877b100226bc2698181096a2ab433881210bda234c64a412989ba060a092c6f10dda274a08dc0c3196904464a884a712a903e67a68316815b003472580771bfa02c420e81e70dae1b641e183c50c1214ec4bf90ed15ca146c03b80f91bc600e405683b3034a381a084cec70621041e01c80b7001a2692080c0c3111e065c45f82f9049e21ca078c03104ed03b6117821681d715d40c540e381862efa05cc575046e0652038c0771bfa079c20e86091bc603e482c86d700e2397a05ac39319b101ce32a802b19ae3a0c3a5850f0fd628c2028c165021d012e7a88051009501a637882b4809f0bec2318bc2807b02d401e404b809e01ca024c61f0c3237546b54017923a1392002c30d008e2f640028b968027004c35c80b9002e1ac435d8e1e802717fc1a582cf002613b42ff834b059e006435d81350596235474a834f0d621ae4354804b225e003c0ec8f6f05d201a40758ebb11660122025c5ff06960b3c00c88d50d7604d474a83531fa2030c02540698bfe0b3c0898c0f00d203b403b83c481730d2c74a88f681032d2c112404b8b960aa2024c0c3173e041a00bc5ff06960b2c00b800f05d214f435886a9225e36040ec80491d2a1aec04082e9069e13f41dd8245060620346e740178bfe0d2c167801309da1aec35884fd0d7601a429e85ff06960b3c02485bb026a00641f686211baa0b2c46a8d59002e24fc14985a705a63a5419b868b080a0eec76380b905ea3e3418b821b1222038c025801f10b625dc4c1877905420a9a071c0e301e22cfc2c38b4081e32e1407887550f3e054c5bd8bed16f903c60be88cb1745038e5b98153167502e648886fe809317fc29e86b1009101a61a5806880f342ec64d8021054d01a62ff8dbb2121000e00180b880af000c094403f8006200a019c00315dd00b60018ece8047000c3f4401d80061c4a00dc0030fcd003e35886a90359002e017802b1785002637a8288800b0b8472740038012000c50181530009002600180050016119c0a9838d13cd000e002800b08ce000c0118b1480070ee400180050016119c0048b0280170014001800b15ae2bcc1dd815313e9002e08d8adf000a0ee40a240058006001400583970382291a005c0050016003c0c9802d0f520072005c005001e081c005800f005a006c00e8f3f00530ed427f401d95be0df4007401b8016003c016819f04ce084a005c003037200b2002c003001e00b400285fd001600dc23e8de7003a006c0e38029092e2b3c0ce8e1c8037003c01b802d08fa044457d801a8053003c016847d0bfa379c01b800309ea02440478e9f038e125c5598a7d0e222bda00ec1e31c39002e1cb841d072e0014016800b13be003452f802909a211d400e805680530e5c208800503be0dda00ec8f30f462bd2005c00314960ee41cb4005800600141cb8a4b0772001452d800513be294c226800b02ae2902005c02d09e213cc40f878b1a7e1ef42118109020228f469982d305c20502002c005001e00dc01684f509e213cc593844d14ce07ec5c0878b0f2e1ef421184210212002c0808511157619b46bc83d11d2a240488d8b12800b001400e8af9089a008e1c68a9c803b000c1dc8afd089a00261c68a96800b003c01684f109e600144fc89fd089a07ec3c587bd08460424080801d13d500160028008803b078474a819b1a6500262948023071e44c43ca4005801e00b42268078800713cc002800900060074384878b005227f4593881f046e15a2014c003003a1c243c58009001e00b40148b1513f2038c40f839708be044444b8b0c8053038c0148069007e000c0048a5b0a5200ca071c0030012119c0a981bf140500fe001800907120074384878b007e14a40ef838e807f000c01f4069800600241c4801d0e121e2c224838f0a5200fe52d8153140500a60168069001d000e002800f005a13d427980310052000c5938a5b08fa0444071839f007e04cc00d40e3801e000c0148a5b000a2c9c00487090f1607ec862845f165d000e0148005005a000c57c8f2d072d000e0048f490e121e2c0148005001e00b40018a5303f601e622f8a671645000e0048f490e121e2c001844903f5000e01685fd00123d24384878b005207ec22f890b14ae015c2f88003001e249c59840298012119c0df81fb0f1605543848ac7031a059c5384009801200b40028ae3001e00a44f88153148e01a601b8f2a8053002456f8aed1e921e6c3d3800f024a001457180f1214a00a4523819106e500a6004800515c62bb47a4800f0f361e9c092802914d214ac015822280532b7c00780f1006200a40298a4702aa01e411d8ac280af003c52680e314ad00ce00780e3218a0d92014c11101563972001c4f509e614bc57a80030f2e0e7c3c589288013003c01c802d000a00241dd8c0b15f10026016853d000a003c3d48d2108f208d2002c005001e00b400484490896114402b812d021200a43d4803315cd002600280090f7e1dac03480090f7e1dac0bd83bb0039) (q (ReplayFast.packedGroup 6 0x1bfa011cec7062d0006000800d80ee0d72000c047000201dc006821b018611c2006d0a507760edc047811b004608ec0064023818631ea006c0c3011100060618001008e086c006823b1341003603b8047000200c406190a5001a00ec1dc808f0a56086c07e80d7001607bc3a287590e1234fc85d8c911836326c5478c3f191e1f0c5e18895022e37242c28c2d17da01cc31a82830cb20ae433a85f7004500c60618077214a023c000852b008e086c07e800d01ae002c85d81ef1922326c1528748800301dc018803f0b16011c10d8061013e429404583b70776178c1ff80010b9a1cdc061886f132a36ac3fd80bd032e1c2c07286f10acd00061db90a5011e14ac023821b009a08ec083803b1866035c16b87ed0fee34fc3a781ef201200045dc8ac1175901361db8094807f0edc03b80310a56011c10d800d007e33842a383bb18fa33ac17f8f7507ca036a01fd0a5011e01ec006852b008e086c11d810701ae0eec01f8bd1196e3084652813f201100fe0268d13186a2fe42a4803e809b151c02680eb18be00fc5dd404d98762ebc01fc02b05fd00c6023821b00620edc03b90a5001a023c6888ce518ba08ec0838cad1872035c026827b17fa00ac0794031876e00c401f808f00ee02da01fc077008e429403d803f0776086c6718c5b1a1e08ec2b8803b031630da01fd0a500f6162c295804704361734090823b04de035c01f900905921d146188c9f03e2316201fcbb717ea2eac01f8bc68243011c10d8c4d1cd6337a04ac0c318ea0254638411f9b7e23ea073c14f01cd038613680e081ef097419740cb8bfa362202ac0c100a902c60ee82ab0161032622484ed06ad02c637683750d410286771839881271b6484b408d82a62f4203cce5d024e282a01fc5710315009e0138bc900f2011c01dccb50076009c5e4821b007e3074120802b076e32846c1831f01071d143848fea807f009c5e48079004e00fc5e4407982a62d6201fc23b02aa31d201dc02700f2324c04683c502ce043c7e54027996a028401386510caa32e424282570685009e05080b11b6632cc2c58083007632d42958a9b0f5232e40138ea908f632c401f85ed1282149c5ac83b70125009e05080b10f5232e46d98cb30b16020c01d8cb50a562a6c01f8b8d004e020c6c18cb4807f1d2c3a387eb0e161e642b385650d261a3c01f40b18142020c01d8cb50a5602c465c86550192319c790881710221d3c38589410be62d641db8ca0819332d40588cb90caa32dc0508083007614ac064847b090232c465985ed0c26204438585f31942032c1db8b58819732d40588cb90caa00ec65b80a101921204659847b196217b43099131102d032609880a081631ea4050c08300763f2c64940838436011c500403b8076324c34e845f089a32cc658808300761a74649844d1962117c42e8cb2807700ec5ac80a11962112c2278cb3079232e2050c03b16b21124485403b996a08dc01d8cb908c2113c6598cb107ae32a465a852b218a0ac45c6817304fd00ee224803b09d9020e3ad8ca9196e15bc78f84b11f8a1e2c3cb83cf010643145c6403f8a86151401f4079819201e45e4409d9ba219546ec4079940a324a038c62b2246010201ece5f01ed00a6038802921fe0274877402980e202841dc80cb00e202841dc8029090600f2014cd591d8e0c44038802900f2356476380b11256030c69a895e80f30014094823d00f1032e23e803c814313fc6d58ee30141027624183b9007901e643b83d8805311fc014407180f200140d98071093a18cc27584d1019618346e9823d015a223c05080f5068e253c4a5894312621bac04e4079823e032c6e9823d08ea126476390ff20a6018403c411f893e128c23a89cc8197107403b80ca816302c427f407188fe0f0201ec03d1d8e11d46ac847f03d211240388ef10aa601d608788c880e30e14061831304363f2c46b403d800a01c40f184eb1b0e1b5c03a811f0c5e0f041d78b3d007a2e0a08fc4eb1dc602c60d983b5091101c6050888b00e1028605082f511762e7a050c4d1000a087c3068129018624e44a78371129101c6002888f018604a411e807121ce43fc32081bd094612841cd841f11760bd46ff813901421e141fa893881431ebc7d2885680e300144478129023a030c2488449025a24e4038894e800b08f464484e920d202c40de888b1bea047c05086210242001403c8061078101e65cf80c3034d0016061811f09d204842448c89037a37d405080ad0c4a366c42a856b20d2271437b868b08920ee424a81ad0b7a1a6c03c821b000a0b12090cc89037a37d408f80a1138a13a41da84790365047e0618c89037a415427490691b7604a411e84cf07b6047c318812108fa1ea43108b9f0622257a090cc89037a37d427486f7015a39dc66c411f991206f46fa89c509d21bdc0568d59014e11f429f8cd8816b24ac18880e2814313a437b80ad016a408a038c30103ae1dfc40087850ef61ce4378865103a61244224833f00e2057426984b5155a060425b82f90ee604cc20f860d0c1e047c09083c7013e123421287c10f4e0f343be87750f0a0ed41c98395093e09a40e1872d026e0924130825f1ec20c844814071867e0c040eb8783100e1e143d787290de2074c0948491135a08f44c985ad00e2101420e90b90bb621b42ac82bd1ac619fc7d280a11e6a) (ReplayFast.packedGroup 6 0xb640a3820f00061be408182590516215419d81cf0941000e0a380cf0ada1fcc02440018186000c0008dbb031e068c01181990016123c00383c100b200a477a80ae800f00046dd80030016001c01181a3091e12240c781991d8e361c0148ef5008e0c4436b86d518ae421c09481c9044d001e00080230346123c2448199005a0a74003811500420d6a016c091045221dc6ca402180ba0fcc08a400b800600040d18023009e2512003c04b0f0d000e00081a30332000c1dd84fe800700041a681a300063bd418840038002008c0018199031e090410e81a30072032454390a3025a01544a24003800600040d180d6800700040d18023007203244a24001815a40c40618133015a001c045808d022603f413281330042030c093814100f6002c04582410176086c056802d0002000c0229008800709940018153169d000e0a0807b0e8a1d6410183190e921ff400183c3074e0d54345880880071d143ac8203013e10140a98b53063a03140a680028003049c05682f517662f1c5e780011686011405c87450e8e009c384870b076a0c545e2402d828201ec09380ad05ea00b45d9811b00032f3c00089411685002e10d80ad04f20144005802d16862ecc5e7811b128101de1da8026805b011401581ef0e8a1d243a387590e121ff43858c45169e310c6238737062a1d7a005cc4917a232b4022802b1b61001e0618021043604cc07e80ad00ee0144003807d1935001e13c809f04ca04cc010821b018642ec051800b151e30fc5ab8bc3193207bc2b887450eb209440038087010a1c640a8814b014200b203bc02101fa044c17a807701e602ee51a8a7680fb2f4423380fa80ef02ec03b80eb111e1834010826502260cdc04f82f51296031437582b312921a1c743800100f902ee03b80c3004204cc089809f05ea02ec079c001048102ee056821b035e0cdc0fa823b01e608641488405111e2a3447d894b018a1a5405d85af050e36443b140f3866e0bd418288fb1296031458d893880ef030c05181330042086c132807681d7008413280c302661a2c051821b00ef02b405490bb001601dc61f40a9a176326a045c2f50001014611d83a88043030c4648021008e04cc132811301e602a40a08b71038a022c3f2874501fe043c02882d305c203aa054c133008e008407990c7125e02a2079cf3f015224bc23381c48043011c099826501fa044c05680c31192041c0938141011600847cb8479021e0114028831b13c20b4c172815b020a072c015837903e61d1418b80ff0c4234f415d4021815a2d34447802116b62d7c5a1802b028900860568021169a00dc079814583e61d143cb81450d2a134c6258f45195d05160f987490ffa3d4c0bf8c42820f02a4027892e807b00f40834143807a0efa0a0c03d1279039601e80e4827f00f481640f5807a03d209cc03d107104de01e81a6820b00f408240df807a037a09ac03d107504ce01e8988826300f442d412d807a0802093c03d09ad049601e8908822700f47a840fd807a294206ac03d10e1031601e8856816700f44404081807a21ca03ec24103fe36741aa407781fa202201ec41d1d3a10746d5841d0c12439c01e8077083a02cc3ea862a807b339c01e405f9522251201ec03d03ce1074062805f024d00f68738113007a413c25688ea807b0204827841d00fa44544098dfd0dae00f2040c1131c9601dc12188e9024a10744a280d50c12020424086fe822701dc5a5403d80ee107417682f10286044c01e41299dd21332052c02101ba02941af412780ee10741e14125883a02b469b40a18e921ff43a687930b9a36dc0508c3e824302b41394103869e040a04cc09917ee11a468a409988a2113c0204037806e2dba044c0c312f224544ca89b103b6153200ac89901320f6c1f883f30356005400c80888137026c4a2408d811a2d7a08dc7450ae2224a08cce7d0359045e2e58944820f041c13b410b8c3237540d840a5800e0292080c5ad0201040e056826e82031bbc2ed40fd9ae607ca07bce1107b903ce08c89f281d73e7c0e540718d1601c2072c12f106e038a06dc1e91b2502fe2038d62809f0bec0278c96816701dc13e40af83fe0a7a03cc30901a1014610d8050806f08c485b40238326062405f8023016600dc11d8079214608140e38411075901e60cf8ef501b60c4201bc0db033e064c28086d71dea02bc0598023006e0c444f480790481036e0cf8ec68047036c0cf802281b7067c77a40d991820c3206bcec71591033e2b98310816f1a142c4401788ea005a050c5311acd025634280f680d71bcc092404b80d6012a047c6f304b501fe03f8102811305240d640738652094a02bc1d501b101562088ee280a710444e2404d81a2068201fc60d0dd600fa01ac035111d00fe02b86330cc500ee447812f007d00d609780548063030c0268026801b01cc01883b7006a02b402685e30186009c01d828f00a602240068ef3136221c42038997019e29440858e631c9100366d5809f006a14f479f84ed014213f41d589c5001a1b641fe8100811300c4023821b076e02b402680c3004e022463e8c7b0abe2e22044c04d1b5600ec5cf407380ee00c601d80c300e600c2026c3bb0076030c02680738f523bcc123823311d501361dd8030807701341dd803a809b19a401d83c90f6d00fe06080e2807719a43d480318186))) (q (q (ReplayFast.packedGroup 6 0x1437b80450822003408483171ede082c10282e70122366c354853e801f36ec00480050dee04bc0228411001a0eec763801702120abc18b8f6f04160b9c05380c3010e0244302800f0135003601e8ec70012011437b8411000a095c1888501037a003435f867d04d607e2006cf6f0d52004c16c82f31c121b8429e800d07b2354c1ee807b052e006404e400d8196045a004c00d008a013c01783bb048600247638302805f0024029804f000a1bdc02d802f00b23b1c14d402f8dee013c00687ff005d016e027800d00261bdc06d82a31255013e0028dbb0075003600486f7001a00146dd803b005f036c495400d8dee42ac002800d05de004c108891d1df23564010c00503f10036321800d000a36ec01d86f701b60c0a006c64303ea0cdc0028dbb040a003415680210272061c01780c30b5e206c3b0877d1c6624e2006c6f701b637e4006853d040a014c02d804e80a7001412b404f8436038c63c81eb18dd00366fc86430c8e18b4002c00d000e41a45cf8c8903a241a40028053001a001c6dd868b111e24e402787850e52030c14081310116039c05f400d815a13a437b86bf0cee1b1c1a784e3008a36ec00286d313ca0eec1ca805d00ca006413883d5055e0032032c4470256122a02ec0fd02662b2a02cc6bf0c0a114a022c6f71b7636ac4e288a51506141426881bb00b20114003853d0d7618b42ff8de5009101164e28dbb025e2a0c26888a51b560114056888f018624e44a28037018a0174008816d00910176013833709a22d0c06e8157030a3a4c5224059808a0f12001cdbb111e03f468f894501822e7c0718001006a0cc4254815f0006251a027c0c31d8242f40414045950636ec4e2812f008a0f241db84d51b76030c01b8178808b2a0c6d58dbb138a04bc0568045008e08ec10d80c3006e02a4013805d178607dc5d2404580962e7c0224049928a223c09180c312720cc4256808301aa24d40274045839a0162020c0e30cae010201bc4e900bd00c60188dbb136a00dc6dd84ab135500de11e80c31b760114018806900d6019405980370092272415b80e907360bdc75f896680d33b1449c4065847a36ec02280811b7600c403580c30602024c0748998808b00c476280c31b7605cc05080ad005626d449c8081008a02540ed830100ce1a8c032899901261e043be80bd0586286c01387710ec201a42ad81b5050a12ac4d59027014e3bac4b140a180c200c47628dbb136a24e40408045060202544cc8efd05850256208823d1dc607f2018cec5018636ec77b836b080a104404a803100c224e404080451332019c4768079078221d41cd82c2806302b40158651127225140408031008a26640ed806705ea0b0c50d85470a4a15943f684a9228502561b58411080a3b140618dbb1272020404a899901d20bd40688874813b03340b04089819a0222035c0cd00d5025e0668110805b03340164095819a0472024c0cd0091024e066824e8123033412a408d819a04d2045c0cd1305021e06685c4810b03344aa4083819a26c203bc0cd1295011606689b2806f03344e9402f819a3f72015c03716be00ac64d802f076e3292017c03716be33142a3802f19921954023821b1ecd00be0158087193500ae0178cc9006e2d7c01580471e5a086c6128cbc805f00bc01b8b5f08ca01146108047043633142a4809c808b119401b8b5f02ce04f455e403781062e440228061006e3314042808b199219544a0871b0e9a329439080a500ed022e04280878f5200aa042c061006e02a2041c061006e02a40158023001900ae0468bd1198a02141db8ca50a8e00ac0438c7c80572f4401581671842011c6628085076e329410d8d8301064062042cbd11936119c04240878056196c5244085808e086c7e5407f866e004410f407d9e260c5a03dd0411d3603da01ec007007901c60038fe080bb086c2384059801a030c6374051818604bc1f4404f8de62592025c0070cd100962548944803b048c0a58025003900f6056810c802f00440038f392209002600380088023001c0568804800f005c02880070096005c05686f5007a1b1430c861f0c4234842768011009e0d2c1498270809f0884006403d815a014400b80070c4236ec35491090c0a00f42e5404b8186013a00bc0170c4236ec35d8034802f1aec6e180070952137c02586e10d76186430f86211b76251c198901f002e2f5c171809480971aec353822100961bd41bf404b8d4e1bd435d80590c3e012a02ccdbb066101463108256809744bc0d6838304ba4462024c96b016500e622480708047008c099402d818604da012c02500fd00a6056905c80430494072400b91ae043c0b880970a922d240a98ba4800f18844a24003800619f400080ad1b76050c08980fd01e2417400382410176002c37b80c68017090482e81ed20f213946ac4007815a000c00080ef20ba0334003800b10460c32005c0011b85001e00180011b8619f407c4003800202b46dd811301fa34ac0018007001626941378e7d20f6098c110851b061e085416c400b800636ec0898001015a1bdc07a89a504de090473e907b018d001e0018dbb01fa34ac0898001015a1be4003830501ea269413782990481001e05687f9134a09bc04981188007000c6dd80fd1a564264067830d0cbe187c30c810b1e0e146c0e487b8800736ec07e8d2b0c9a) (ReplayFast.packedGroup 5 0x1bf4328877f10021e143bd87390efa01dc37980c50556001c1ac800f0022252433884d301621dcc0c084b511a600fc2f6833915c20b7c407400f80ee001c4a2800f128608f42548946802301dc00384dd11be003c4a1400d802210441b5894d00aa08f40628369001a0aac04684a701090036008841106d6253402a823d001a025a008c0311286004c4a686ed002205cc06281dd017a01dc00382ab057a43ec3c287830e521ebc40380bf1c863e94080801f00863d0c2a3871d0e123f62009c36b080a250c03b800f8ca20da400782f5009900464a18031066e0da400182cd03c6004432886fd06d6101400982f5001e01da009c1631d4e373483f908b1dbe0b1c043912f00da04fc039400f818a0aac3768617161203a4033800e8023031405e894d00ee2ddc06282ab000e058c37681e306d213ac7468ddb0352027c0558023056a08fc181400f817a16b437982ab03ba0d643c2877d0f061ca43d78807017e0fac88b80630a8e163c2c685130aca19bc3f6801b0e1218dc1d1400d804e001e0628405000e002e6d58938800f001c2038943001308f40694007800e0aac1b48407080a000c3db84d1129e250c447807f047a39e44a3878502761ce402b89c3129213740124007880a0dac202894d1dc62dda002c449025e194402f8038800307a43828d931d8e001c106900b000e0c1c0018ec509de000401a88cd02de29746a98168800313bc258805f0616030c18380ad000200145ba802b04e2354c5e3816b0f5644c45e7400783d20dec87f87051b560c2c80580151dee0c1c056800708fe0e4c7f087e3064602dc0768074800f07a487f870506163bdc224800701be120c3d887e3081e0a7a003c30b008e0c2c06183070ca20f0469c800a800b036402f80508007011400484f90412000c02580050702001c5cf80e2800f36ec01b8008800b000c00486bb009636ec01b80411299000e0048005001a251406180030d76431a001c007000600240028dbb05ea011420884df09f2134439e8121009224e41248029018a047c0444003808a002405684f9000a1cf4001400d808a002400384f90042029c39e8310800f0bd4022800909be001437b8dbb0ca2001c2c9801121e201c42078643066e08e400683b5006e223c4a280c303a60264772800f061624e41b787810e66056438d84c2801f0d3c03e400d800a002426f86f700e2001c2078239105e2512004c0ad00123a2400686f70d8a19e4558800901c1003600480050022003c1c0800d1b760c0c01d400f801200340088174801b00240088dbb1b86003405680f5055d00360048dbb015a03d41234009815a00f4763800f0012)) (q (ReplayFast.packedGroup 3 0x2406284111286000c30188c8800700240628011000a000c00389391d8e13744a4815d0ce210444a185ad017a0754000894d0dd20e14019830512490016001800712721c146c3888e80072514001800b000e24e4000894d000a253a005c00700d100260058007800e01dc37980c5055600341b480030c2e43ec0478fdb05ee08ac03c8176800f00344478785001e001c7ed894d0f5e1df40628077001a07741ac8369000601bc0048943005a02f415e8fa500c2018c1cd801d09560f0c1e08947014e0e54701812b0169002600380088023000c4a7400f86d2000c006821e800f0da4001800d043e000c4a7800d111e) (ReplayFast.packedGroup 0 0xee001c49c8001129a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24835 : (runProg 6 (evenMask 217) (s24835,get4 s24835 0) p24835).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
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
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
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
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6353 := (m.poolC false [23, 27] [30] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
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
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  intro h18 h26 h38 h44 h76 h82 h86 h88 h90 h100 h102 h108 h112 h116
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u36 := (R u100 Z1818 100)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4385 u26 26) u38 38) u90 90) u102 102)
  have u81 := (R (R (R (R Z4386 u26 26) u38 38) u90 90) u102 102)
  have u33 := (R (R (R (R Z4387 u26 26) u38 38) u90 90) u102 102)
  have u97 := (R (R (R (R Z4388 u26 26) u38 38) u90 90) u102 102)
  have u12 := (R (R (R (R (R Z4970 u26 26) u38 38) u76 76) u90 90) u102 102)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s24835 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3823,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z940 u17 17),(R Z6018 u116 116),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R Z2027 u111 111),(R Z7155 u116 116),(R Z2027 u111 111),(R Z2027 u111 111)⟩,(R u113 Z2952 113)⟩,⟨⟨(R u1 Z200 1),Z4903,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1141,(R Z6338 u116 116),Z1141,Z1141⟩,⟨Z2180,(R Z7512 u88 88),Z2180,Z2180⟩,(R u127 Z3163 127)⟩,⟨⟨Z406,(R (R Z5430 u26 26) u90 90),Z406,Z406⟩,⟨(R u12 Z1413 12),(R Z6590 u116 116),(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨(R u112 (R (R Z2503 u108 108) u111 111) 112),Z7755,(R u112 (R (R Z2503 u108 108) u111 111) 112),(R u112 (R (R Z2503 u108 108) u111 111) 112)⟩,(R u127 (R u112 Z3298 112) 127)⟩,⟨⟨Z694,Z5732,Z694,Z694⟩,⟨Z1655,Z6920,Z1655,Z1655⟩,(R u113 Z2739 113),Z3616⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3868,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u18 Z973 18),Z6071,(R u18 Z973 18),(R u18 Z973 18)⟩,⟨(R Z2104 u33 33),(R Z7318 u88 88),(R Z2104 u33 33),(R Z2104 u33 33)⟩,Z3003⟩,⟨⟨Z249,(R (R Z5157 u38 38) u102 102),Z249,Z249⟩,⟨Z1191,(R (R Z6390 u88 88) u116 116),Z1191,Z1191⟩,⟨(R (R Z2238 u108 108) u111 111),(R Z7532 u88 88),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,Z3200⟩,⟨⟨(R u12 Z460 12),(R (R Z5509 u26 26) u90 90),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1471,Z6658,Z1471,Z1471⟩,(R u113 (R (R Z2540 u81 81) u97 97) 113),Z3378⟩,⟨⟨Z716,(R (R Z5800 u38 38) u102 102),Z716,Z716⟩,⟨(R (R Z1788 u33 33) u36 36),Z7000,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,(R u86 Z2794 86),Z3651⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4775 u38 38) u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),Z6123,(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨(R Z2131 u97 97),(R Z7402 u88 88),(R Z2131 u97 97),(R Z2131 u97 97)⟩,(R u127 Z3050 127)⟩,⟨⟨(R u79 Z328 79),Z5220,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1273,Z6454,Z1273,Z1273⟩,⟨Z2330,(R (R Z7561 u88 88) u116 116),Z2330,Z2330⟩,Z3225⟩,⟨⟨(R u79 Z551 79),(R (R Z5540 u26 26) u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1522 u22 22) u26 26),Z6725,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,Z2594,Z3465⟩,⟨⟨(R u79 Z745 79),Z5826,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),(R Z7084 u88 88),(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,(R u127 Z2850 127),Z3701⟩⟩,⟨⟨⟨Z141,(R (R Z4850 u38 38) u102 102),Z141,Z141⟩,⟨Z1069,Z6166,Z1069,Z1069⟩,⟨(R u44 Z2148 44),(R Z7489 u88 88),(R u44 Z2148 44),(R u44 Z2148 44)⟩,Z3110⟩,⟨⟨Z369,Z5266,Z369,Z369⟩,⟨Z1369,Z6546,Z1369,Z1369⟩,⟨(R u112 Z2378 112),Z7658,(R u112 Z2378 112),(R u112 Z2378 112)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z646 79),(R (R Z5623 u38 38) u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6805 u88 88),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,Z2669,Z3536⟩,⟨⟨(R u79 Z787 79),Z5966,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1923 u97 97),Z7120,(R Z1923 u97 97),(R Z1923 u97 97)⟩,(R (R Z2907 u88 88) u116 116),Z3749⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3830,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z951,Z6026,Z951,Z951⟩,⟨(R (R (R Z2051 u36 36) u38 38) u48 48),(R Z7160 u116 116),(R (R (R Z2051 u36 36) u38 38) u48 48),(R (R (R Z2051 u36 36) u38 38) u48 48)⟩,(R u113 Z2958 113)⟩,⟨⟨(R u1 Z213 1),(R (R Z5102 u26 26) u90 90),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1167,(R Z6354 u88 88),Z1167,Z1167⟩,⟨(R Z2184 u108 108),(R Z7518 u88 88),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3175⟩,⟨⟨(R u1 Z426 1),Z5458,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1429,Z6598,Z1429,Z1429⟩,⟨(R u49 Z2510 49),(R Z7766 u116 116),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3318⟩,⟨⟨Z702,Z5740,Z702,Z702⟩,⟨(R (R (R Z1733 u33 33) u36 36) u38 38),(R Z6947 u88 88),(R (R (R Z1733 u33 33) u36 36) u38 38),(R (R (R Z1733 u33 33) u36 36) u38 38)⟩,Z2750,Z3620⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3877,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z979,(R Z6090 u116 116),Z979,Z979⟩,⟨(R Z2109 u33 33),Z7355,(R Z2109 u33 33),(R Z2109 u33 33)⟩,(R Z3013 u90 90)⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z5163 u38 38) u102 102),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1201,(R Z6398 u88 88),Z1201,Z1201⟩,⟨(R u44 (R u12 Z2246 12) 44),(R Z7539 u88 88),(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,Z3210⟩,⟨⟨Z503,(R (R Z5518 u26 26) u90 90),Z503,Z503⟩,⟨Z1490,Z6667,Z1490,Z1490⟩,(R u49 Z2544 49),Z3397⟩,⟨⟨Z720,(R (R Z5805 u38 38) u102 102),Z720,Z720⟩,⟨(R u100 Z1797 100),Z7058,(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R u63 Z2808 63),Z3668⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4802,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1023,Z6134,Z1023,Z1023⟩,⟨Z2136,(R Z7409 u88 88),Z2136,Z2136⟩,(R u127 Z3061 127)⟩,⟨⟨(R u79 Z340 79),(R (R (R (R Z5226 u26 26) u38 38) u90 90) u102 102),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1282 u81 81) u90 90),Z6490,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R Z2343 u111 111),(R Z7566 u88 88),(R Z2343 u111 111),(R Z2343 u111 111)⟩,Z3229⟩,⟨⟨(R Z562 u76 76),(R (R (R (R Z5554 u26 26) u38 38) u90 90) u102 102),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u86 Z1534 86),(R Z6765 u88 88),(R u86 Z1534 86),(R u86 Z1534 86)⟩,(R u49 Z2598 49),Z3491⟩,⟨⟨(R u79 Z751 79),Z5837,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1892 u33 33) u38 38),(R Z7088 u88 88),(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,Z2860,Z3725⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4857,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u86 Z1112 86),Z6255,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u44 Z2152 44),(R (R Z7498 u88 88) u116 116),(R u44 Z2152 44),(R u44 Z2152 44)⟩,(R (R Z3121 u108 108) u116 116)⟩,⟨⟨Z378,(R (R Z5282 u38 38) u102 102),Z378,Z378⟩,⟨Z1382,(R Z6557 u116 116),Z1382,Z1382⟩,⟨(R u112 Z2386 112),(R Z7670 u116 116),(R u112 Z2386 112),(R u112 Z2386 112)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z657 79),(R (R Z5654 u38 38) u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1606,(R Z6845 u116 116),Z1606,Z1606⟩,(R Z2673 u36 36),Z3553⟩,⟨⟨(R u112 (R u79 Z794 79) 112),Z5978,(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨Z2001,Z7126,Z2001,Z2001⟩,(R (R Z2911 u88 88) u116 116),Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3843,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z964 u81 81),Z6042,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u112 (R u100 Z2061 100) 112),(R Z7171 u116 116),(R u112 (R u100 Z2061 100) 112),(R u112 (R u100 Z2061 100) 112)⟩,Z2977⟩,⟨⟨(R u65 Z227 65),(R (R Z5108 u26 26) u90 90),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1177 u88 88),(R Z6362 u88 88),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2189,(R Z7523 u88 88),Z2189,Z2189⟩,Z3188⟩,⟨⟨(R u65 Z441 65),(R (R Z5475 u38 38) u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z6618 u116 116),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u49 Z2518 49),Z7774,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3326⟩,⟨⟨Z706,(R (R Z5790 u38 38) u102 102),Z706,Z706⟩,⟨(R (R Z1737 u33 33) u38 38),(R Z6957 u88 88),(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,(R Z2775 u22 22),Z3637⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3881,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u18 Z983 18),Z6106,(R u18 Z983 18),(R u18 Z983 18)⟩,⟨Z2115,Z7362,Z2115,Z2115⟩,(R Z3017 u90 90)⟩,⟨⟨(R u86 Z285 86),(R (R Z5208 u26 26) u90 90),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R Z1205 u22 22),Z6414,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2295,(R Z7546 u88 88),Z2295,Z2295⟩,Z3216⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R (R (R Z5523 u26 26) u38 38) u90 90) u102 102),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1496,Z6695,Z1496,Z1496⟩,(R u49 (R u18 Z2548 18) 49),Z3418⟩,⟨⟨(R u15 Z726 15),(R (R Z5814 u38 38) u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1808,Z7067,Z1808,Z1808⟩,(R u63 Z2826 63),Z3688⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4810,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1046 u17 17) u22 22),Z6146,(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨(R u44 Z2140 44),Z7445,(R u44 Z2140 44),(R u44 Z2140 44)⟩,Z3071⟩,⟨⟨(R u79 Z346 79),(R (R Z5234 u26 26) u90 90),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1287 u81 81),Z6519,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2348,Z7636,Z2348,Z2348⟩,(R u63 Z3244 63)⟩,⟨⟨(R u12 Z576 12),(R (R Z5569 u26 26) u90 90),(R u12 Z576 12),(R u12 Z576 12)⟩,⟨Z1542,Z6785,Z1542,Z1542⟩,(R u113 Z2634 113),Z3498⟩,⟨⟨Z758,Z5851,Z758,Z758⟩,⟨(R Z1897 u33 33),(R Z7093 u88 88),(R Z1897 u33 33),(R Z1897 u33 33)⟩,Z2875,Z3730⟩⟩,⟨⟨⟨Z179,(R (R Z4874 u38 38) u102 102),Z179,Z179⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R Z6283 u116 116),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2156,(R Z7503 u88 88),Z2156,Z2156⟩,(R u63 Z3127 63)⟩,⟨⟨Z392,Z5300,Z392,Z392⟩,⟨Z1392,Z6563,Z1392,Z1392⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7685 u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u63 Z3271 63)⟩,⟨⟨Z669,Z5700,Z669,Z669⟩,⟨Z1628,(R Z6882 u116 116),Z1628,Z1628⟩,(R u49 Z2707 49),Z3575⟩,⟨⟨(R (R u18 (R Z888 u17 17) 18) u26 26),Z5991,(R (R u18 (R Z888 u17 17) 18) u26 26),(R (R u18 (R Z888 u17 17) 18) u26 26)⟩,⟨Z2006,Z7135,Z2006,Z2006⟩,(R u49 Z2927 49),Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3854,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z969 u81 81),Z6051,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u112 Z2065 112),(R Z7309 u88 88),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z2992⟩,⟨⟨(R u65 Z238 65),Z5116,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1187,(R Z6370 u88 88),Z1187,Z1187⟩,⟨Z2231,(R (R Z7528 u88 88) u116 116),Z2231,Z2231⟩,Z3196⟩,⟨⟨(R u65 Z450 65),(R (R Z5480 u38 38) u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1447,Z6631,Z1447,Z1447⟩,⟨(R u113 Z2527 113),(R Z7841 u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3352⟩,⟨⟨Z711,(R (R Z5795 u38 38) u102 102),Z711,Z711⟩,⟨(R (R Z1763 u97 97) u102 102),Z6993,(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,(R (R Z2779 u22 22) u38 38),Z3644⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4757,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z989,(R Z6115 u88 88),Z989,Z989⟩,⟨Z2122,Z7375,Z2122,Z2122⟩,(R u63 Z3036 63)⟩,⟨⟨Z300,(R (R Z5213 u38 38) u102 102),Z300,Z300⟩,⟨Z1248,(R Z6438 u116 116),Z1248,Z1248⟩,⟨Z2326,(R Z7551 u88 88),Z2326,Z2326⟩,Z3221⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R (R (R (R Z5533 u26 26) u38 38) u90 90) u102 102),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨Z1503,Z6710,Z1503,Z1503⟩,(R u113 Z2572 113),Z3456⟩,⟨⟨(R u15 Z741 15),Z5818,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u100 Z1851 100),Z7075,(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R u127 Z2841 127),Z3694⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4819 u26 26) u90 90),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u86 Z1053 86),(R Z6158 u116 116),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2144,Z7453,Z2144,Z2144⟩,(R u44 Z3088 44)⟩,⟨⟨Z357,(R (R Z5259 u38 38) u102 102),Z357,Z357⟩,⟨Z1350,Z6538,Z1350,Z1350⟩,⟨(R (R Z2370 u38 38) u48 48),Z7646,(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u12 Z586 12),Z5606,(R u12 Z586 12),(R u12 Z586 12)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6799 u88 88),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,Z2652,Z3517⟩,⟨⟨(R u15 (R u12 Z763 12) 15),Z5954,(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨(R (R Z1918 u97 97) u102 102),Z7112,(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,Z2883,Z3742⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4887,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1129,Z6310,Z1129,Z1129⟩,⟨Z2170,(R Z7508 u88 88),Z2170,Z2170⟩,(R u127 Z3152 127)⟩,⟨⟨(R Z402 u88 88),(R (R Z5420 u26 26) u90 90),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1401,Z6575,Z1401,Z1401⟩,⟨(R u112 Z2495 112),Z7740,(R u112 Z2495 112),(R u112 Z2495 112)⟩,(R u127 Z3294 127)⟩,⟨⟨Z688,(R (R Z5722 u38 38) u102 102),Z688,Z688⟩,⟨Z1644,Z6891,Z1644,Z1644⟩,(R u113 Z2731 113),Z3602⟩,⟨⟨Z934,Z6003,Z934,Z934⟩,⟨Z2015,Z7143,Z2015,Z2015⟩,(R u113 Z2940 113),Z3810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3826,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z941 u17 17),(R Z6019 u116 116),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R Z2028 u111 111),Z7156,(R Z2028 u111 111),(R Z2028 u111 111)⟩,(R u113 Z2953 113)⟩,⟨⟨(R u1 Z201 1),(R (R Z5059 u26 26) u90 90),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1142,(R Z6339 u116 116),Z1142,Z1142⟩,⟨Z2181,(R Z7513 u88 88),Z2181,Z2181⟩,(R u127 Z3164 127)⟩,⟨⟨(R u1 Z411 1),(R (R Z5445 u38 38) u102 102),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u12 Z1414 12),(R Z6591 u116 116),(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨(R u112 (R Z2504 u111 111) 112),(R Z7756 u116 116),(R u112 (R Z2504 u111 111) 112),(R u112 (R Z2504 u111 111) 112)⟩,(R u127 Z3299 127)⟩,⟨⟨Z695,Z5735,Z695,Z695⟩,⟨(R Z1656 u88 88),Z6922,(R Z1656 u88 88),(R Z1656 u88 88)⟩,(R u113 Z2743 113),Z3617⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3873,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u18 Z974 18),Z6075,(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R Z2105 u33 33),Z7333,(R Z2105 u33 33),(R Z2105 u33 33)⟩,Z3005⟩,⟨⟨(R Z268 u22 22),(R (R Z5158 u38 38) u102 102),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1192,(R (R Z6391 u88 88) u116 116),Z1192,Z1192⟩,⟨(R (R Z2240 u108 108) u111 111),(R (R Z7536 u88 88) u116 116),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,Z3201⟩,⟨⟨(R u12 Z472 12),(R (R Z5510 u26 26) u90 90),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1478,Z6659,Z1478,Z1478⟩,Z2541,Z3380⟩,⟨⟨Z717,(R (R Z5801 u38 38) u102 102),Z717,Z717⟩,⟨(R (R Z1789 u33 33) u36 36),(R Z7006 u116 116),(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,(R u86 Z2797 86),Z3661⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4777,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1020 u82 82) u116 116),Z6126,(R (R Z1020 u82 82) u116 116),(R (R Z1020 u82 82) u116 116)⟩,⟨(R Z2133 u97 97),(R Z7403 u88 88),(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R u127 Z3051 127)⟩,⟨⟨(R u79 Z331 79),Z5221,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1274,Z6455,Z1274,Z1274⟩,⟨Z2331,(R Z7563 u88 88),Z2331,Z2331⟩,Z3226⟩,⟨⟨(R u79 Z555 79),(R (R (R (R Z5551 u26 26) u38 38) u90 90) u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z6734 u88 88),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,(R u49 Z2595 49),Z3467⟩,⟨⟨(R u79 Z747 79),Z5827,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R (R u100 Z1869 100) u108 108) u116 116),(R Z7085 u88 88),(R (R (R u100 Z1869 100) u108 108) u116 116),(R (R (R u100 Z1869 100) u108 108) u116 116)⟩,(R u127 Z2852 127),Z3703⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4852,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨(R Z1075 u81 81),(R Z6238 u88 88),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u44 Z2149 44),(R Z7490 u88 88),(R u44 Z2149 44),(R u44 Z2149 44)⟩,(R (R Z3118 u108 108) u116 116)⟩,⟨⟨Z372,(R (R Z5277 u38 38) u102 102),Z372,Z372⟩,⟨Z1371,Z6547,Z1371,Z1371⟩,⟨Z2380,Z7660,Z2380,Z2380⟩,(R u127 Z3259 127)⟩,⟨⟨(R u79 Z647 79),(R (R Z5624 u38 38) u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6819,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R Z2670 u36 36),Z3542⟩,⟨⟨(R u112 (R u79 Z788 79) 112),Z5970,(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨Z1977,Z7121,Z1977,Z1977⟩,(R (R Z2908 u88 88) u116 116),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3832,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z952,Z6027,Z952,Z952⟩,⟨(R (R (R Z2052 u36 36) u38 38) u48 48),Z7162,(R (R (R Z2052 u36 36) u38 38) u48 48),(R (R (R Z2052 u36 36) u38 38) u48 48)⟩,Z2961⟩,⟨⟨(R u65 Z221 65),(R (R Z5103 u26 26) u90 90),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1168,(R Z6355 u88 88),Z1168,Z1168⟩,⟨(R Z2185 u108 108),(R (R Z7519 u88 88) u116 116),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3177⟩,⟨⟨(R u65 Z434 65),Z5461,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1438,Z6599,Z1438,Z1438⟩,⟨(R u49 Z2511 49),(R Z7767 u116 116),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3320⟩,⟨⟨Z703,Z5741,Z703,Z703⟩,⟨(R (R (R Z1734 u33 33) u36 36) u38 38),(R Z6948 u88 88),(R (R (R Z1734 u33 33) u36 36) u38 38),(R (R (R Z1734 u33 33) u36 36) u38 38)⟩,Z2753,Z3632⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3878,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨Z980,(R Z6091 u116 116),Z980,Z980⟩,⟨Z2110,Z7356,Z2110,Z2110⟩,(R Z3014 u90 90)⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z5167,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1202,(R Z6399 u88 88),Z1202,Z1202⟩,⟨(R u44 (R u12 Z2252 12) 44),(R (R Z7543 u88 88) u116 116),(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,Z3211⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z5519 u26 26) u90 90),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1493,Z6670,Z1493,Z1493⟩,(R u49 (R u18 Z2545 18) 49),Z3399⟩,⟨⟨Z721,(R (R Z5806 u38 38) u102 102),Z721,Z721⟩,⟨(R u100 Z1798 100),Z7060,(R u100 Z1798 100),(R u100 Z1798 100)⟩,(R u63 Z2811 63),Z3670⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4804 u38 38) u102 102),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1037,Z6135,Z1037,Z1037⟩,⟨(R u44 Z2137 44),(R Z7410 u88 88),(R u44 Z2137 44),(R u44 Z2137 44)⟩,(R u127 Z3062 127)⟩,⟨⟨(R u79 Z341 79),(R (R Z5228 u26 26) u90 90),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1283 u81 81) u90 90),Z6494,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R Z2344 u111 111),Z7578,(R Z2344 u111 111),(R Z2344 u111 111)⟩,(R u63 Z3235 63)⟩,⟨⟨(R u12 Z567 12),(R (R (R (R Z5556 u26 26) u38 38) u90 90) u102 102),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u86 Z1535 86),Z6767,(R u86 Z1535 86),(R u86 Z1535 86)⟩,(R u49 Z2610 49),Z3493⟩,⟨⟨(R u79 Z752 79),Z5840,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1893 u33 33) u38 38),(R Z7089 u88 88),(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,Z2870,Z3726⟩⟩,⟨⟨⟨Z173,(R (R Z4870 u38 38) u102 102),Z173,Z173⟩,⟨(R u86 Z1122 86),Z6258,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2153,(R Z7500 u88 88),Z2153,Z2153⟩,(R (R Z3122 u108 108) u116 116)⟩,⟨⟨Z380,(R (R Z5283 u38 38) u102 102),Z380,Z380⟩,⟨Z1388,(R Z6558 u116 116),Z1388,Z1388⟩,⟨(R u112 Z2387 112),Z7671,(R u112 Z2387 112),(R u112 Z2387 112)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z658 79),Z5656,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1617,(R Z6866 u116 116),Z1617,Z1617⟩,Z2700,Z3555⟩,⟨⟨(R (R (R u18 (R Z885 u17 17) 18) u22 22) u26 26),Z5979,(R (R (R u18 (R Z885 u17 17) 18) u22 22) u26 26),(R (R (R u18 (R Z885 u17 17) 18) u22 22) u26 26)⟩,⟨Z2002,Z7131,Z2002,Z2002⟩,Z2912,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3847,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z965 u81 81),Z6043,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u100 Z2062 100),Z7172,(R u100 Z2062 100),(R u100 Z2062 100)⟩,Z2986⟩,⟨⟨(R u65 Z232 65),(R (R Z5109 u26 26) u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1179 u88 88),(R Z6363 u88 88),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u44 Z2191 44),(R Z7524 u88 88),(R u44 Z2191 44),(R u44 Z2191 44)⟩,Z3189⟩,⟨⟨(R u65 Z446 65),(R (R Z5476 u38 38) u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z6619 u116 116),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),Z7780,(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,Z3327⟩,⟨⟨Z708,(R (R Z5791 u38 38) u102 102),Z708,Z708⟩,⟨(R u100 Z1752 100),(R Z6958 u88 88),(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R (R Z2776 u22 22) u38 38),Z3639⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3883,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u18 Z984 18),Z6107,(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z2116,Z7363,Z2116,Z2116⟩,Z3018⟩,⟨⟨(R u86 Z287 86),Z5209,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R Z1208 u22 22),Z6415,(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨Z2300,(R Z7548 u88 88),Z2300,Z2300⟩,Z3217⟩,⟨⟨(R Z510 u90 90),(R (R Z5525 u26 26) u90 90),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1497,(R Z6703 u116 116),Z1497,Z1497⟩,(R u49 Z2549 49),Z3434⟩,⟨⟨(R u15 Z730 15),(R (R Z5815 u38 38) u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1817 u97 97),(R Z7068 u88 88),(R Z1817 u97 97),(R Z1817 u97 97)⟩,(R u127 Z2834 127),Z3689⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4811,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1048 u17 17) u22 22),Z6147,(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z2141,Z7446,Z2141,Z2141⟩,(R u44 Z3074 44)⟩,⟨⟨Z349,Z5236,Z349,Z349⟩,⟨Z1341,(R Z6522 u116 116),Z1341,Z1341⟩,⟨Z2358,(R Z7640 u116 116),Z2358,Z2358⟩,(R u63 Z3247 63)⟩,⟨⟨(R u44 (R u12 Z580 12) 44),(R (R Z5571 u26 26) u90 90),(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨(R u86 Z1546 86),(R Z6793 u88 88),(R u86 Z1546 86),(R u86 Z1546 86)⟩,(R u113 Z2635 113),Z3500⟩,⟨⟨(R u15 (R u12 Z759 12) 15),Z5872,(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨Z1911,(R Z7094 u88 88),Z1911,Z1911⟩,Z2877,Z3732⟩⟩,⟨⟨⟨(R u100 Z180 100),(R (R Z4875 u38 38) u102 102),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R (R u86 Z1126 86) u88 88),Z6286,(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2167,(R Z7504 u88 88),Z2167,Z2167⟩,(R u63 Z3128 63)⟩,⟨⟨Z394,Z5310,Z394,Z394⟩,⟨Z1393,Z6566,Z1393,Z1393⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7688,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u63 Z3273 63)⟩,⟨⟨Z671,(R (R Z5717 u38 38) u102 102),Z671,Z671⟩,⟨Z1629,Z6885,Z1629,Z1629⟩,(R u49 Z2713 49),Z3578⟩,⟨⟨(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26),Z5994,(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26),(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26)⟩,⟨Z2007,Z7136,Z2007,Z2007⟩,(R u49 Z2930 49),Z3797⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3861,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z970,Z6062,Z970,Z970⟩,⟨(R u112 (R u100 Z2073 100) 112),(R Z7310 u88 88),(R u112 (R u100 Z2073 100) 112),(R u112 (R u100 Z2073 100) 112)⟩,Z2994⟩,⟨⟨(R u65 Z239 65),Z5131,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1188,(R Z6373 u88 88),Z1188,Z1188⟩,⟨Z2235,(R Z7529 u88 88),Z2235,Z2235⟩,Z3197⟩,⟨⟨(R u65 Z452 65),Z5491,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1452,Z6639,Z1452,Z1452⟩,(R u113 Z2530 113),Z3357⟩,⟨⟨Z712,(R (R Z5796 u38 38) u102 102),Z712,Z712⟩,⟨Z1765,Z6994,Z1765,Z1765⟩,(R u86 Z2783 86),Z3645⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4769,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1004,Z6118,Z1004,Z1004⟩,⟨Z2125,Z7381,Z2125,Z2125⟩,(R u63 Z3037 63)⟩,⟨⟨(R u15 Z308 15),Z5214,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1256 u17 17) u26 26),(R Z6439 u116 116),(R (R Z1256 u17 17) u26 26),(R (R Z1256 u17 17) u26 26)⟩,⟨Z2327,(R Z7553 u88 88),Z2327,Z2327⟩,Z3222⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R (R Z5535 u26 26) u90 90),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨Z1504,Z6715,Z1504,Z1504⟩,(R u113 Z2573 113),Z3458⟩,⟨⟨(R u79 Z742 79),Z5822,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u100 Z1857 100),Z7080,(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R u127 Z2846 127),Z3696⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4820 u26 26) u90 90),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u86 Z1057 86),(R Z6159 u116 116),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2145,Z7461,Z2145,Z2145⟩,(R u44 Z3091 44)⟩,⟨⟨Z365,Z5261,Z365,Z365⟩,⟨Z1355,Z6539,Z1355,Z1355⟩,⟨(R Z2371 u48 48),(R Z7649 u116 116),(R Z2371 u48 48),(R Z2371 u48 48)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u15 Z621 15),(R (R Z5618 u38 38) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6802 u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,Z2658,Z3519⟩,⟨⟨(R u15 (R u12 Z764 12) 15),Z5955,(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨(R (R Z1919 u97 97) u102 102),Z7117,(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,Z2884,Z3745⟩⟩,⟨⟨⟨Z194,Z4888,Z194,Z194⟩,⟨Z1130,Z6311,Z1130,Z1130⟩,⟨Z2171,(R (R Z7509 u88 88) u116 116),Z2171,Z2171⟩,(R u127 Z3153 127)⟩,⟨⟨(R Z403 u88 88),(R (R (R (R Z5422 u26 26) u38 38) u90 90) u102 102),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u12 Z1402 12),Z6578,(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨(R u112 Z2500 112),(R Z7745 u116 116),(R u112 Z2500 112),(R u112 Z2500 112)⟩,(R u127 Z3295 127)⟩,⟨⟨Z689,(R (R Z5723 u38 38) u102 102),Z689,Z689⟩,⟨Z1645,Z6892,Z1645,Z1645⟩,(R u113 Z2732 113),Z3613⟩,⟨⟨Z935,Z6006,Z935,Z935⟩,⟨Z2016,Z7144,Z2016,Z2016⟩,(R u113 Z2943 113),Z3811⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3827,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z948,Z6022,Z948,Z948⟩,⟨Z2030,Z7157,Z2030,Z2030⟩,(R u113 Z2955 113)⟩,⟨⟨(R u1 Z206 1),(R (R Z5064 u38 38) u102 102),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1153,Z6346,Z1153,Z1153⟩,⟨Z2182,(R Z7514 u88 88),Z2182,Z2182⟩,(R u127 Z3165 127)⟩,⟨⟨(R u1 Z414 1),(R (R Z5455 u38 38) u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1425,Z6594,Z1425,Z1425⟩,⟨(R u112 (R (R Z2505 u108 108) u111 111) 112),Z7758,(R u112 (R (R Z2505 u108 108) u111 111) 112),(R u112 (R (R Z2505 u108 108) u111 111) 112)⟩,(R u127 (R u112 Z3300 112) 127)⟩,⟨⟨Z696,Z5736,Z696,Z696⟩,⟨(R Z1657 u88 88),Z6923,(R Z1657 u88 88),(R Z1657 u88 88)⟩,(R u113 Z2744 113),Z3618⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3874,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z976,Z6079,Z976,Z976⟩,⟨(R Z2107 u33 33),(R Z7340 u116 116),(R Z2107 u33 33),(R Z2107 u33 33)⟩,Z3008⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z5159 u38 38) u102 102),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1199,(R Z6394 u88 88),Z1199,Z1199⟩,⟨(R Z2241 u111 111),(R Z7537 u88 88),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3208⟩,⟨⟨(R Z484 u26 26),(R (R (R (R Z5512 u26 26) u38 38) u90 90) u102 102),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1479,(R Z6662 u116 116),Z1479,Z1479⟩,(R u49 Z2542 49),Z3392⟩,⟨⟨Z718,(R (R Z5802 u38 38) u102 102),Z718,Z718⟩,⟨(R Z1791 u33 33),(R Z7054 u88 88),(R Z1791 u33 33),(R Z1791 u33 33)⟩,(R Z2800 u102 102),Z3663⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4781,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1021 u88 88) u116 116),Z6130,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨(R Z2134 u97 97),(R Z7404 u88 88),(R Z2134 u97 97),(R Z2134 u97 97)⟩,(R u127 Z3056 127)⟩,⟨⟨(R u79 Z334 79),(R (R Z5222 u26 26) u90 90),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1277,(R Z6482 u116 116),Z1277,Z1277⟩,⟨Z2340,(R (R Z7564 u88 88) u116 116),Z2340,Z2340⟩,Z3227⟩,⟨⟨(R u79 Z556 79),(R (R (R (R Z5552 u26 26) u38 38) u90 90) u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1526 u22 22) u26 26),Z6737,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,(R u49 Z2596 49),Z3488⟩,⟨⟨(R u79 Z748 79),Z5830,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R (R u100 Z1870 100) u108 108) u116 116),(R Z7086 u88 88),(R (R (R u100 Z1870 100) u108 108) u116 116),(R (R (R u100 Z1870 100) u108 108) u116 116)⟩,Z2855,Z3704⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4853,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R u86 Z1110 86),Z6246,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u44 Z2150 44),(R Z7491 u88 88),(R u44 Z2150 44),(R u44 Z2150 44)⟩,(R Z3119 u116 116)⟩,⟨⟨Z374,(R (R Z5278 u38 38) u102 102),Z374,Z374⟩,⟨Z1375,Z6554,Z1375,Z1375⟩,⟨Z2381,Z7665,Z2381,Z2381⟩,(R u127 Z3261 127)⟩,⟨⟨(R u79 Z648 79),Z5635,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6822,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R Z2671 u36 36),Z3546⟩,⟨⟨(R u79 Z792 79),(R Z5974 u88 88),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1978,Z7122,Z1978,Z1978⟩,(R Z2909 u88 88),Z3763⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3837,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z960,Z6030,Z960,Z960⟩,⟨(R (R Z2053 u36 36) u38 38),Z7169,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,Z2965⟩,⟨⟨(R u65 Z225 65),(R (R Z5104 u26 26) u90 90),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1171,(R Z6358 u88 88),Z1171,Z1171⟩,⟨(R Z2186 u108 108),(R Z7521 u88 88),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3182⟩,⟨⟨(R u65 Z437 65),Z5462,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1441 u76 76) u90 90),Z6603,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u49 Z2514 49),Z7768,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3324⟩,⟨⟨Z704,Z5750,Z704,Z704⟩,⟨(R (R (R Z1735 u33 33) u36 36) u38 38),(R Z6952 u88 88),(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R (R Z1735 u33 33) u36 36) u38 38)⟩,Z2755,Z3633⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3879,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u18 Z981 18),Z6095,(R u18 Z981 18),(R u18 Z981 18)⟩,⟨Z2112,(R Z7359 u116 116),Z2112,Z2112⟩,(R Z3015 u90 90)⟩,⟨⟨(R u86 Z276 86),Z5177,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R Z1203 u22 22),Z6410,(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R u44 (R u12 Z2258 12) 44),(R Z7544 u88 88),(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,Z3212⟩,⟨⟨(R Z507 u76 76),(R (R Z5520 u26 26) u90 90),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1494,(R Z6690 u116 116),Z1494,Z1494⟩,(R u49 Z2546 49),Z3412⟩,⟨⟨Z722,(R (R Z5808 u38 38) u102 102),Z722,Z722⟩,⟨(R u100 Z1799 100),Z7061,(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u63 Z2814 63),Z3680⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4806,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1044 u17 17) u22 22),Z6139,(R (R Z1044 u17 17) u22 22),(R (R Z1044 u17 17) u22 22)⟩,⟨(R u44 Z2138 44),Z7426,(R u44 Z2138 44),(R u44 Z2138 44)⟩,(R u127 Z3063 127)⟩,⟨⟨(R u79 Z343 79),(R (R Z5229 u26 26) u90 90),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1285 u81 81) u90 90),Z6495,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R Z2345 u111 111),Z7634,(R Z2345 u111 111),(R Z2345 u111 111)⟩,(R u63 Z3239 63)⟩,⟨⟨(R u44 (R u12 Z569 12) 44),(R (R (R (R Z5557 u26 26) u38 38) u90 90) u102 102),(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,⟨(R u86 Z1540 86),(R Z6776 u116 116),(R u86 Z1540 86),(R u86 Z1540 86)⟩,(R u113 Z2632 113),Z3495⟩,⟨⟨(R u79 Z754 79),Z5842,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1894 u33 33) u38 38),(R Z7091 u88 88),(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,Z2871,Z3727⟩⟩,⟨⟨⟨(R u100 Z174 100),(R (R Z4871 u38 38) u102 102),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z6266,(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2154,(R Z7501 u88 88),Z2154,Z2154⟩,(R (R Z3123 u108 108) u116 116)⟩,⟨⟨Z383,(R (R Z5284 u38 38) u102 102),Z383,Z383⟩,⟨Z1389,(R Z6559 u116 116),Z1389,Z1389⟩,⟨(R u112 Z2390 112),Z7672,(R u112 Z2390 112),(R u112 Z2390 112)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u79 Z659 79),(R (R Z5672 u38 38) u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1624,(R Z6878 u116 116),Z1624,Z1624⟩,(R u49 Z2705 49),Z3557⟩,⟨⟨(R (R (R u18 (R Z886 u17 17) 18) u22 22) u26 26),Z5982,(R (R (R u18 (R Z886 u17 17) 18) u22 22) u26 26),(R (R (R u18 (R Z886 u17 17) 18) u22 22) u26 26)⟩,⟨Z2003,Z7133,Z2003,Z2003⟩,(R u49 Z2920 49),Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3848,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z966 u81 81),(R Z6046 u88 88),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u100 Z2063 100),Z7297,(R u100 Z2063 100),(R u100 Z2063 100)⟩,(R Z2989 u26 26)⟩,⟨⟨(R u65 Z233 65),(R (R Z5112 u26 26) u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1180 u88 88),(R Z6366 u88 88),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2229,(R Z7525 u88 88),Z2229,Z2229⟩,Z3194⟩,⟨⟨(R u65 Z447 65),(R (R Z5478 u38 38) u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1445 u76 76),Z6623,(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u113 Z2525 113),Z7786,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3328⟩,⟨⟨Z709,(R (R Z5793 u38 38) u102 102),Z709,Z709⟩,⟨(R u100 Z1753 100),Z6975,(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R (R Z2777 u22 22) u38 38),Z3641⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3885,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u18 Z985 18),Z6110,(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z2119,Z7368,Z2119,Z2119⟩,(R u63 Z3025 63)⟩,⟨⟨(R u86 Z290 86),Z5210,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1235,Z6423,Z1235,Z1235⟩,⟨Z2318,(R (R Z7549 u88 88) u116 116),Z2318,Z2318⟩,Z3218⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z5529 u26 26) u90 90),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1499,(R Z6706 u116 116),Z1499,Z1499⟩,(R u49 (R u18 Z2550 18) 49),Z3437⟩,⟨⟨(R u15 Z732 15),(R (R Z5816 u38 38) u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u100 Z1845 100),Z7071,(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R u127 Z2837 127),Z3690⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4815 u26 26) u90 90),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u86 Z1051 86),Z6154,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2142,(R Z7450 u116 116),Z2142,Z2142⟩,(R u44 Z3085 44)⟩,⟨⟨Z353,Z5245,Z353,Z353⟩,⟨Z1343,Z6534,Z1343,Z1343⟩,⟨Z2367,Z7642,Z2367,Z2367⟩,(R u127 Z3248 127)⟩,⟨⟨(R u44 (R u12 Z581 12) 44),(R (R Z5574 u26 26) u90 90),(R u44 (R u12 Z581 12) 44),(R u44 (R u12 Z581 12) 44)⟩,⟨(R Z1549 u90 90),(R Z6794 u88 88),(R Z1549 u90 90),(R Z1549 u90 90)⟩,(R u113 Z2636 113),Z3505⟩,⟨⟨(R u15 Z760 15),Z5915,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1913,Z7107,Z1913,Z1913⟩,Z2878,Z3735⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4883,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R u86 (R Z1127 u82 82) 86),Z6290,(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2168,(R Z7505 u88 88),Z2168,Z2168⟩,(R u63 Z3137 63)⟩,⟨⟨(R Z400 u88 88),(R (R Z5418 u26 26) u90 90),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1394,Z6567,Z1394,Z1394⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7691,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u127 Z3291 127)⟩,⟨⟨Z676,(R (R Z5718 u38 38) u102 102),Z676,Z676⟩,⟨Z1630,(R Z6887 u88 88),Z1630,Z1630⟩,(R u49 Z2719 49),Z3589⟩,⟨⟨Z917,Z5995,Z917,Z917⟩,⟨Z2009,Z7137,Z2009,Z2009⟩,(R u49 Z2932 49),Z3799⟩⟩⟩,⟨⟨⟨⟨Z35,Z3864,Z35,Z35⟩,⟨(R u18 Z971 18),Z6063,(R u18 Z971 18),(R u18 Z971 18)⟩,⟨(R u112 (R u100 Z2074 100) 112),(R Z7313 u88 88),(R u112 (R u100 Z2074 100) 112),(R u112 (R u100 Z2074 100) 112)⟩,Z2997⟩,⟨⟨Z244,(R (R Z5139 u38 38) u102 102),Z244,Z244⟩,⟨Z1189,(R Z6375 u88 88),Z1189,Z1189⟩,⟨(R (R Z2236 u108 108) u111 111),(R Z7530 u88 88),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,Z3198⟩,⟨⟨Z455,Z5496,Z455,Z455⟩,⟨Z1464,(R Z6643 u116 116),Z1464,Z1464⟩,(R u113 Z2531 113),Z3372⟩,⟨⟨Z714,(R (R Z5797 u38 38) u102 102),Z714,Z714⟩,⟨(R (R Z1786 u33 33) u36 36),(R Z6998 u116 116),(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,(R u86 Z2788 86),Z3647⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R Z4770 u26 26) u90 90),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R (R Z1017 u82 82) u88 88),Z6119,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2128,(R Z7399 u88 88),Z2128,Z2128⟩,(R u127 Z3045 127)⟩,⟨⟨(R u15 Z309 15),Z5216,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1259 u17 17) u26 26),Z6442,(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨Z2328,(R Z7555 u88 88),Z2328,Z2328⟩,Z3223⟩,⟨⟨(R u15 Z531 15),(R (R Z5536 u26 26) u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1510,Z6719,Z1510,Z1510⟩,(R u113 Z2575 113),Z3460⟩,⟨⟨(R u79 Z743 79),Z5823,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R (R u100 Z1865 100) u108 108) u116 116),Z7081,(R (R (R u100 Z1865 100) u108 108) u116 116),(R (R (R u100 Z1865 100) u108 108) u116 116)⟩,(R u127 Z2847 127),Z3697⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4823 u26 26) u90 90),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u86 Z1058 86),Z6162,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2146,Z7466,Z2146,Z2146⟩,Z3093⟩,⟨⟨Z366,Z5262,Z366,Z366⟩,⟨Z1356,Z6542,Z1356,Z1356⟩,⟨(R u112 Z2375 112),Z7651,(R u112 Z2375 112),(R u112 Z2375 112)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u15 Z622 15),(R (R Z5619 u38 38) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6803 u88 88) u116 116),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,Z2665,Z3521⟩,⟨⟨(R u15 Z766 15),Z5958,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z1920 u97 97) u102 102),Z7118,(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,Z2888,Z3746⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4891,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1135,Z6315,Z1135,Z1135⟩,⟨Z2172,(R Z7510 u88 88),Z2172,Z2172⟩,(R u127 Z3154 127)⟩,⟨⟨(R Z404 u88 88),(R (R Z5424 u26 26) u90 90),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u12 Z1404 12),Z6579,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u112 (R (R Z2501 u108 108) u111 111) 112),(R Z7751 u116 116),(R u112 (R (R Z2501 u108 108) u111 111) 112),(R u112 (R (R Z2501 u108 108) u111 111) 112)⟩,(R u127 (R u112 Z3296 112) 127)⟩,⟨⟨Z690,(R (R Z5724 u38 38) u102 102),Z690,Z690⟩,⟨(R Z1653 u88 88),Z6895,(R Z1653 u88 88),(R Z1653 u88 88)⟩,(R u113 Z2733 113),Z3614⟩,⟨⟨(R Z938 u17 17),Z6007,(R Z938 u17 17),(R Z938 u17 17)⟩,⟨(R Z2024 u111 111),Z7150,(R Z2024 u111 111),(R Z2024 u111 111)⟩,(R u113 Z2946 113),Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3829,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z950,Z6023,Z950,Z950⟩,⟨Z2040,Z7159,Z2040,Z2040⟩,(R u113 Z2956 113)⟩,⟨⟨(R u1 Z211 1),(R (R Z5093 u38 38) u102 102),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1154,(R Z6353 u88 88),Z1154,Z1154⟩,⟨(R Z2183 u108 108),(R Z7516 u88 88),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u127 Z3166 127)⟩,⟨⟨(R u1 Z415 1),Z5457,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1427,Z6595,Z1427,Z1427⟩,⟨(R u49 Z2509 49),Z7765,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3317⟩,⟨⟨Z697,Z5737,Z697,Z697⟩,⟨Z1712,Z6936,Z1712,Z1712⟩,(R u113 Z2745 113),Z3619⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3875,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨Z977,Z6087,Z977,Z977⟩,⟨(R Z2108 u33 33),Z7343,(R Z2108 u33 33),(R Z2108 u33 33)⟩,Z3012⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z5162 u38 38) u102 102),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1200,(R Z6395 u88 88),Z1200,Z1200⟩,⟨(R u44 Z2245 44),(R Z7538 u88 88),(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3209⟩,⟨⟨Z492,(R (R Z5514 u26 26) u90 90),Z492,Z492⟩,⟨Z1482,(R Z6663 u116 116),Z1482,Z1482⟩,(R u49 Z2543 49),Z3395⟩,⟨⟨Z719,(R (R Z5804 u38 38) u102 102),Z719,Z719⟩,⟨(R u100 Z1796 100),Z7057,(R u100 Z1796 100),(R u100 Z1796 100)⟩,Z2806,Z3665⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4782,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),Z6131,(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨(R Z2135 u97 97),(R (R Z7408 u88 88) u116 116),(R Z2135 u97 97),(R Z2135 u97 97)⟩,(R u127 Z3057 127)⟩,⟨⟨(R u79 Z335 79),(R (R Z5224 u26 26) u90 90),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1280,(R Z6483 u116 116),Z1280,Z1280⟩,⟨(R Z2342 u111 111),(R (R Z7565 u88 88) u116 116),(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3228⟩,⟨⟨(R u79 Z557 79),(R (R (R (R Z5553 u26 26) u38 38) u90 90) u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u86 Z1528 86),Z6747,(R u86 Z1528 86),(R u86 Z1528 86)⟩,(R u49 Z2597 49),Z3489⟩,⟨⟨(R u79 Z749 79),Z5831,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1871,(R Z7087 u88 88),Z1871,Z1871⟩,Z2859,Z3706⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4856,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u86 Z1111 86),Z6254,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R u44 Z2151 44),(R Z7494 u88 88),(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R Z3120 u108 108)⟩,⟨⟨Z377,(R (R Z5279 u38 38) u102 102),Z377,Z377⟩,⟨Z1376,Z6555,Z1376,Z1376⟩,⟨Z2384,Z7669,Z2384,Z2384⟩,(R u127 (R Z3263 u111 111) 127)⟩,⟨⟨(R u79 Z656 79),Z5652,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6826 u116 116),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R Z2672 u36 36),Z3547⟩,⟨⟨(R u112 (R u79 Z793 79) 112),(R Z5975 u88 88),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨Z1993,(R Z7125 u116 116),Z1993,Z1993⟩,(R (R Z2910 u88 88) u116 116),Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3842,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z961,Z6031,Z961,Z961⟩,⟨(R (R Z2055 u36 36) u48 48),(R Z7170 u116 116),(R (R Z2055 u36 36) u48 48),(R (R Z2055 u36 36) u48 48)⟩,Z2966⟩,⟨⟨(R u65 Z226 65),(R (R (R (R Z5106 u26 26) u38 38) u90 90) u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1176 u88 88),(R Z6361 u88 88),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2188 u108 108),(R Z7522 u88 88),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3183⟩,⟨⟨(R u65 Z440 65),(R (R Z5474 u38 38) u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1442 u90 90),Z6615,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u49 Z2515 49),Z7769,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3325⟩,⟨⟨Z705,(R (R Z5789 u38 38) u102 102),Z705,Z705⟩,⟨(R (R Z1736 u33 33) u36 36),(R Z6955 u88 88),(R (R Z1736 u33 33) u36 36),(R (R Z1736 u33 33) u36 36)⟩,Z2764,Z3635⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3880,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u18 Z982 18),Z6098,(R u18 Z982 18),(R u18 Z982 18)⟩,⟨Z2113,Z7360,Z2113,Z2113⟩,(R Z3016 u90 90)⟩,⟨⟨(R u86 Z281 86),Z5178,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R Z1204 u22 22),Z6411,(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨(R (R u44 (R Z2263 u36 36) 44) u48 48),(R Z7545 u88 88),(R (R u44 (R Z2263 u36 36) 44) u48 48),(R (R u44 (R Z2263 u36 36) 44) u48 48)⟩,Z3214⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z5521 u26 26) u90 90),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1495,(R Z6691 u116 116),Z1495,Z1495⟩,(R u49 Z2547 49),Z3417⟩,⟨⟨Z723,(R (R Z5809 u38 38) u102 102),Z723,Z723⟩,⟨(R u100 Z1800 100),Z7066,(R u100 Z1800 100),(R u100 Z1800 100)⟩,(R u63 Z2815 63),Z3686⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4807,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1045 u17 17) u22 22),Z6143,(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨(R u44 Z2139 44),Z7444,(R u44 Z2139 44),(R u44 Z2139 44)⟩,Z3068⟩,⟨⟨(R u79 Z344 79),(R (R Z5232 u26 26) u90 90),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1286 u81 81) u90 90),Z6499,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R Z2347 u111 111),Z7635,(R Z2347 u111 111),(R Z2347 u111 111)⟩,(R u63 Z3242 63)⟩,⟨⟨(R u44 (R u12 Z574 12) 44),(R (R (R (R Z5558 u26 26) u38 38) u90 90) u102 102),(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,⟨(R u86 Z1541 86),(R Z6779 u88 88),(R u86 Z1541 86),(R u86 Z1541 86)⟩,(R u113 Z2633 113),Z3496⟩,⟨⟨(R (R u79 Z757 79) u111 111),Z5850,(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R (R Z1896 u33 33) u38 38),(R (R Z7092 u88 88) u116 116),(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,Z2872,Z3729⟩⟩,⟨⟨⟨(R u100 Z177 100),(R (R Z4873 u38 38) u102 102),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),(R Z6282 u116 116),(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨Z2155,(R Z7502 u88 88),Z2155,Z2155⟩,(R u63 Z3125 63)⟩,⟨⟨Z390,Z5295,Z390,Z390⟩,⟨Z1390,Z6562,Z1390,Z1390⟩,⟨(R Z2399 u102 102),Z7677,(R Z2399 u102 102),(R Z2399 u102 102)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u79 Z660 79),Z5692,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1627,(R Z6881 u116 116),Z1627,Z1627⟩,(R u49 Z2706 49),Z3572⟩,⟨⟨(R (R u18 (R Z887 u17 17) 18) u22 22),Z5990,(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R u18 (R Z887 u17 17) 18) u22 22)⟩,⟨Z2004,(R Z7134 u116 116),Z2004,Z2004⟩,(R u49 Z2921 49),Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3849,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z967 u81 81),Z6050,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u112 Z2064 112),(R Z7308 u88 88),(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R Z2990 u26 26)⟩,⟨⟨(R u65 Z237 65),(R (R Z5114 u26 26) u90 90),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1181,(R Z6367 u88 88),Z1181,Z1181⟩,⟨Z2230,(R Z7527 u88 88),Z2230,Z2230⟩,Z3195⟩,⟨⟨(R u65 Z449 65),(R (R Z5479 u38 38) u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1446 u76 76) u90 90),Z6626,(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u113 Z2526 113),Z7839,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3351⟩,⟨⟨Z710,(R (R Z5794 u38 38) u102 102),Z710,Z710⟩,⟨(R u100 Z1754 100),Z6981,(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R (R Z2778 u22 22) u38 38),Z3642⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4754 u26 26) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u18 Z986 18),(R Z6114 u88 88),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z2121,Z7370,Z2121,Z2121⟩,(R u63 Z3030 63)⟩,⟨⟨(R Z295 u102 102),Z5211,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1247,Z6426,Z1247,Z1247⟩,⟨Z2319,(R Z7550 u88 88),Z2319,Z2319⟩,Z3220⟩,⟨⟨Z512,(R (R Z5531 u26 26) u90 90),Z512,Z512⟩,⟨Z1500,(R Z6707 u116 116),Z1500,Z1500⟩,(R u49 (R u18 Z2551 18) 49),Z3451⟩,⟨⟨(R u15 Z734 15),Z5817,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u100 Z1848 100),Z7074,(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u127 Z2840 127),Z3691⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R (R Z4817 u26 26) u38 38) u90 90) u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u86 Z1052 86),Z6155,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2143,Z7451,Z2143,Z2143⟩,(R u44 Z3087 44)⟩,⟨⟨Z356,(R (R Z5249 u38 38) u102 102),Z356,Z356⟩,⟨Z1349,Z6535,Z1349,Z1349⟩,⟨(R (R Z2369 u38 38) u48 48),Z7645,(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u44 (R u12 Z585 12) 44),(R (R Z5599 u38 38) u102 102),(R u44 (R u12 Z585 12) 44),(R u44 (R u12 Z585 12) 44)⟩,⟨Z1553,(R Z6796 u88 88),Z1553,Z1553⟩,(R Z2645 u116 116),Z3506⟩,⟨⟨(R u15 Z761 15),(R Z5943 u116 116),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1917,Z7108,Z1917,Z1917⟩,Z2881,Z3739⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4886,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),Z6298,(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨Z2169,(R Z7506 u88 88),Z2169,Z2169⟩,(R u127 Z3151 127)⟩,⟨⟨Z401,(R (R Z5419 u26 26) u90 90),Z401,Z401⟩,⟨(R u12 Z1400 12),Z6571,(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨(R u112 Z2494 112),(R Z7731 u116 116),(R u112 Z2494 112),(R u112 Z2494 112)⟩,(R u127 (R u112 Z3293 112) 127)⟩,⟨⟨Z683,(R (R Z5719 u38 38) u102 102),Z683,Z683⟩,⟨Z1631,Z6889,Z1631,Z1631⟩,(R u113 Z2727 113),Z3598⟩,⟨⟨Z922,Z5999,Z922,Z922⟩,⟨Z2013,Z7139,Z2013,Z2013⟩,Z2935,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3866,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u18 Z972 18),Z6067,(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z2083,(R (R Z7317 u88 88) u116 116),Z2083,Z2083⟩,Z3002⟩,⟨⟨Z247,Z5141,Z247,Z247⟩,⟨Z1190,(R Z6378 u88 88),Z1190,Z1190⟩,⟨(R (R Z2237 u108 108) u111 111),(R Z7531 u88 88),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,Z3199⟩,⟨⟨Z459,Z5506,Z459,Z459⟩,⟨Z1465,Z6647,Z1465,Z1465⟩,(R u113 Z2534 113),Z3375⟩,⟨⟨Z715,(R (R Z5799 u38 38) u102 102),Z715,Z715⟩,⟨(R (R Z1787 u33 33) u36 36),Z6999,(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,(R u86 Z2792 86),Z3649⟩⟩,⟨⟨⟨Z88,Z4773,Z88,Z88⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),Z6122,(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨(R Z2130 u97 97),(R Z7401 u88 88),(R Z2130 u97 97),(R Z2130 u97 97)⟩,(R u127 Z3049 127)⟩,⟨⟨(R u15 Z320 15),Z5219,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1260 u17 17) u26 26),Z6446,(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨Z2329,(R Z7556 u88 88),Z2329,Z2329⟩,Z3224⟩,⟨⟨(R u79 Z550 79),(R (R Z5539 u26 26) u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1516,Z6722,Z1516,Z1516⟩,(R (R Z2593 u82 82) u116 116),Z3464⟩,⟨⟨(R u79 Z744 79),Z5825,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R u100 Z1867 100) u116 116),(R Z7083 u88 88),(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,(R u127 Z2849 127),Z3699⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4825 u26 26) u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1065,Z6163,Z1065,Z1065⟩,⟨(R u44 Z2147 44),Z7472,(R u44 Z2147 44),(R u44 Z2147 44)⟩,Z3101⟩,⟨⟨Z367,Z5265,Z367,Z367⟩,⟨Z1366,Z6543,Z1366,Z1366⟩,⟨(R u112 Z2377 112),Z7652,(R u112 Z2377 112),(R u112 Z2377 112)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u79 Z645 79),(R (R Z5622 u38 38) u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6804 u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R Z2668 u36 36),Z3524⟩,⟨⟨(R u79 Z786 79),Z5959,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z1922 u97 97) u102 102),Z7119,(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,Z2899,Z3747⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4901,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1136,Z6326,Z1136,Z1136⟩,⟨Z2179,(R Z7511 u88 88),Z2179,Z2179⟩,(R u127 Z3162 127)⟩,⟨⟨(R Z405 u88 88),(R (R Z5428 u26 26) u90 90),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u12 Z1411 12),Z6587,(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨(R u112 (R (R Z2502 u108 108) u111 111) 112),Z7752,(R u112 (R (R Z2502 u108 108) u111 111) 112),(R u112 (R (R Z2502 u108 108) u111 111) 112)⟩,(R u127 Z3297 127)⟩,⟨⟨Z691,Z5726,Z691,Z691⟩,⟨(R Z1654 u88 88),Z6900,(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R u113 Z2738 113),Z3615⟩,⟨⟨(R Z939 u17 17),Z6015,(R Z939 u17 17),(R Z939 u17 17)⟩,⟨(R Z2025 u111 111),Z7151,(R Z2025 u111 111),(R Z2025 u111 111)⟩,(R u113 Z2947 113),Z3817⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24835 ok24835)
