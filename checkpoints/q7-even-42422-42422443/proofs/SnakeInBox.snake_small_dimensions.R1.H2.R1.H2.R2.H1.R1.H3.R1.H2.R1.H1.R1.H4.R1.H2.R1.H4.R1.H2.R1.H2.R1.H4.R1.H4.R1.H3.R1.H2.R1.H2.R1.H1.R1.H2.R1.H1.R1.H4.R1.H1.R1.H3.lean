import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s28840 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 819747502097350696) (lf 90117) (lf 90117)) (node (lf 88859811084653856798556166) (lf 9297942731852075089960) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912858300615) (lf 909832140437930040) (lf 114912858300615) (lf 114912858300615)) (node (lf 2023667) (lf 990906278371622950) (lf 2023667) (lf 2023667))) (node (node (lf 1206980094170578948) (lf 702640710196887568) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 62126769446959) (lf 8855392014166615818286) (lf 62126769446959) (lf 62126769446959)) (node (lf 65426781003799) (lf 134155989672052) (lf 65426781003799) (lf 65426781003799)) (node (lf 2056431) (lf 115455969345584) (lf 2056431) (lf 2056431))) (node (node (lf 46731190542357) (lf 85768349646872) (lf 46731190542357) (lf 46731190542357)) (node (lf 1515577) (lf 9298113881832055013440) (lf 1515577) (lf 1515577)) (node (lf 876645) (lf 114359141695508) (lf 876645) (lf 876645)) (node (lf 3522863) (lf 127556503699516) (lf 3522863) (lf 3522863))) (node (node (lf 121506572230805) (lf 138546787385368) (lf 121506572230805) (lf 121506572230805)) (node (lf 1581247) (lf 13154902052) (lf 1581247) (lf 1581247)) (node (lf 1639378441600868452) (lf 13153730596) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3285391))) (node (node (node (lf 7158066364012550996100) (lf 113260637044788) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3825541159) (lf 8043618178033072422952) (lf 3825541159) (lf 3825541159)) (node (lf 131955422773392) (lf 115461875818578) (lf 131955422773392) (lf 131955422773392)) (node (lf 140753999134952) (lf 828760191729549360) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 1171471) (lf 9297915697060171284496) (lf 1171471) (lf 1171471)) (node (lf 92487031319406406267060242) (lf 1135007169977434164) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 696345) (lf 114358604824588) (lf 696345) (lf 696345)) (node (lf 17249050865) (lf 936852088531943474) (lf 17249050865) (lf 17249050865))) (node (node (lf 116558702747780) (lf 864786790262095896) (lf 116558702747780) (lf 116558702747780)) (node (lf 12953526441) (lf 1080980466318442580) (lf 12953526441) (lf 12953526441)) (node (lf 1925315) (lf 6789203541226405904404) (lf 1925315) (lf 1925315)) (node (lf 3522875) (lf 134154378838132) (lf 3522875) (lf 3522875))) (node (node (lf 1319067) (lf 7822203199355556839452) (lf 1319067) (lf 1319067)) (node (lf 614467) (lf 860285396503117862) (lf 614467) (lf 614467)) (node (lf 8855513644349823500462) (lf 846777889042399268) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3391869))) (node (node (node (lf 13355835527) (lf 981890282822516800) (lf 13355835527) (lf 13355835527)) (node (lf 11745452171) (lf 1080956277062631464) (lf 11745452171) (lf 11745452171)) (node (lf 8043744303020015894674) (lf 122609640980562) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16846250203) (lf 101162317971504) (lf 16846250203) (lf 16846250203))) (node (node (lf 3288473615) (lf 1134986279256490000) (lf 3288473615) (lf 3288473615)) (node (lf 29140480991253) (lf 1080980466318344244) (lf 29140480991253) (lf 29140480991253)) (node (lf 9224371956382669815962) (lf 1044932979480477708) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293453) (lf 990906279176929330) (lf 3293453) (lf 3293453))) (node (node (lf 3825410069) (lf 138546787024920) (lf 3825410069) (lf 3825410069)) (node (lf 7010609527555859234970) (lf 108864470089740) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16577798375) (lf 1044938477575569428) (lf 16577798375) (lf 16577798375)) (node (lf 3457359) (lf 1044956073385754698) (lf 3457359) (lf 3457359))) (node (node (lf 2214830105) (lf 7084387479601361141788) (lf 2214830105) (lf 2214830105)) (node (lf 1035945575395639430) (lf 114360618573866) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986896947) (lf 13960249380) (lf 7986896947) (lf 7986896947)) (lf 819744752043212816))) (node (node (node (lf 2885902347) (lf 1135039058432458864) (lf 2885902347) (lf 2885902347)) (node (lf 25841409253391) (lf 7822257252446690033710) (lf 25841409253391) (lf 25841409253391)) (node (lf 134705007206611) (lf 120960238477404) (lf 134705007206611) (lf 134705007206611)) (node (lf 141304224522429) (lf 13960265776) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 5570453523) (lf 9298113855443775946768) (lf 5570453523) (lf 5570453523)) (node (lf 30239992635415) (lf 7822284280641524072506) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510733455517) (lf 936859782563315724) (lf 121510733455517) (lf 121510733455517)) (node (lf 3490079) (lf 990899682509815864) (lf 3490079) (lf 3490079))) (node (node (lf 14698373275) (lf 1080969471201902616) (lf 14698373275) (lf 14698373275)) (node (lf 11658900736126696767540) (lf 107762072412180) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 1925227) (lf 8117513229723985657876) (lf 1925227) (lf 1925227)) (node (lf 3342685) (lf 134155988795500) (lf 3342685) (lf 3342685))) (node (node (lf 319523) (lf 9298113862040845713436) (lf 319523) (lf 319523)) (node (lf 14027415693) (lf 7248535600) (lf 14027415693) (lf 14027415693)) (node (lf 13724936101522781798452) (lf 134155988795428) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 117660831105048)))) (node (node (node (node (lf 155655) (lf 92369916264488) (lf 155655) (lf 155655)) (node (lf 100616656707719) (lf 954855485616848936) (lf 100616656707719) (lf 100616656707719)) (node (lf 114912858267791) (lf 107764958855228) (lf 114912858267791) (lf 114912858267791)) (node (lf 16577880279) (lf 127554489778214) (lf 16577880279) (lf 16577880279))) (node (node (lf 10537246859) (lf 702640713149677584) (lf 10537246859) (lf 10537246859)) (node (lf 62125695639569) (lf 9298122879135705120814) (lf 62125695639569) (lf 62125695639569)) (node (lf 999917328870719638) (lf 6124985642184786214924) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2023647) (lf 1098999263142838320) (lf 2023647) (lf 2023647))) (node (node (lf 83418980732527781374738436) (lf 92362466721816) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 35737953558569) (lf 1080969471202164800) (lf 35737953558569) (lf 35737953558569)) (node (lf 942187) (lf 9002758786880050085908) (lf 942187) (lf 942187)) (node (lf 3277107) (lf 990906279848017980) (lf 3277107) (lf 3277107))) (node (node (lf 121506840682645) (lf 6715371533333206204444) (lf 121506840682645) (lf 121506840682645)) (node (lf 1581121) (lf 111057050353700) (lf 1581121) (lf 1581121)) (node (lf 7584210991) (lf 120952453464100) (lf 7584210991) (lf 7584210991)) (lf 3506545))) (node (node (node (lf 303109) (lf 864791194952532022) (lf 303109) (lf 303109)) (node (lf 3825606697) (lf 7896071247040891846696) (lf 3825606697) (lf 3825606697)) (node (lf 102157552558725185994768402) (lf 120959433171036) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 140753999036600) (lf 990889780730806320) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 5301985295) (lf 7822203192758487072784) (lf 5301985295) (lf 5301985295)) (node (lf 837769598262853778) (lf 102261024309300) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 51133398278219) (lf 9002758782482003574796) (lf 51133398278219) (lf 51133398278219)) (node (lf 17248952513) (lf 108864805945394) (lf 17248952513) (lf 17248952513))) (node (node (lf 5838675991) (lf 981880382318559256) (lf 5838675991) (lf 5838675991)) (node (lf 32439015923739) (lf 1080981565830070358) (lf 32439015923739) (lf 32439015923739)) (node (lf 1876069) (lf 936846588960456724) (lf 1876069) (lf 1876069)) (node (lf 3408193) (lf 134155989450868) (lf 3408193) (lf 3408193))) (node (node (lf 1826977) (lf 8855220867485170778140) (lf 1826977) (lf 1826977)) (node (lf 1663171) (lf 107763280371750) (lf 1663171) (lf 1663171)) (node (lf 1657395039200722992) (lf 114361557778468) (lf 1657395039200722992) (lf 1657395039200722992)) (lf 3383707))) (node (node (node (lf 891803995751956615) (lf 981897979403911246) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 15771984011) (lf 837765192095268910) (lf 15771984011) (lf 15771984011)) (node (lf 1744981) (lf 14966898796) (lf 1744981) (lf 1744981)) (node (lf 2072701) (lf 990895278289027120) (lf 2072701) (lf 2072701))) (node (node (lf 114908697059469) (lf 7084387473004291375120) (lf 114908697059469) (lf 114908697059469)) (node (lf 33538930286613) (lf 1135024762163740724) (lf 33538930286613) (lf 33538930286613)) (node (lf 53332555816989) (lf 936849886958518284) (lf 53332555816989) (lf 53332555816989)) (node (lf 3457297) (lf 9003001997752602951730) (lf 3457297) (lf 3457297))) (node (node (lf 1946378259) (lf 100062001020952) (lf 1946378259) (lf 1946378259)) (node (lf 9224227823600260169882) (lf 1004423672578670604) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16040911015) (lf 945863683820109844) (lf 16040911015) (lf 16040911015)) (node (lf 3227987) (lf 127557443387474) (lf 3227987) (lf 3227987))) (node (node (lf 2214797329) (lf 8855274910680699322396) (lf 2214797329) (lf 2214797329)) (node (lf 12175328519692063694914) (lf 13154902064) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16846332147) (lf 13960265764) (lf 16846332147) (lf 16846332147)) (lf 954852740864573456))) (node (node (node (lf 11476770955) (lf 79168327057424) (lf 11476770955) (lf 11476770955)) (node (lf 96218744414351) (lf 8855274920576303972398) (lf 96218744414351) (lf 96218744414351)) (node (lf 134704470319253) (lf 13959528543) (lf 134704470319253) (lf 134704470319253)) (node (lf 9445872513900345000124) (lf 134153707094064) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14161191059) (lf 9298140877041540218896) (lf 14161191059) (lf 14161191059)) (node (lf 101717107957927) (lf 9298023806540972556346) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832803997) (lf 127557308612620) (lf 14832803997) (lf 14832803997)) (node (lf 3227941) (lf 1098987173078532152) (lf 3227941) (lf 3227941))) (node (node (lf 33537319477269) (lf 963886874261880856) (lf 33537319477269) (lf 33537319477269)) (node (lf 12685107357) (lf 1004418175557320724) (lf 12685107357) (lf 12685107357)) (node (lf 16040943819) (lf 1098959680724369428) (lf 16040943819) (lf 16040943819)) (lf 3473761)) (node (node (lf 1400995) (lf 1080949679992864796) (lf 1400995) (lf 1400995)) (node (lf 14832771269) (lf 860288695843356722) (lf 14832771269) (lf 14832771269)) (node (lf 13724936101521842143284) (lf 114360349753382) (lf 13724936101521842143284) (lf 13724936101521842143284)) (lf 756694358065217564)))) (node (node (node (node (lf 1138821) (lf 95662008336430) (lf 1138821) (lf 1138821)) (node (lf 8486322024707362447522) (lf 1134999473396023336) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8781650092566125297862) (lf 13289160895) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16577650871) (lf 882806693443338282) (lf 16577650871) (lf 16577650871))) (node (node (lf 9731940485) (lf 6715371526736136437776) (lf 9731940485) (lf 9731940485)) (node (lf 11216124835161333628944) (lf 1135002771931267118) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 6510272597) (lf 936830095748923404) (lf 6510272597) (lf 6510272597)) (node (lf 9445859000902036996286) (lf 6936804531906789441586) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 83418980840616371656237060) (lf 954855485616750616) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 35737953542169) (lf 954876377143345230) (lf 35737953542169) (lf 35737953542169)) (node (lf 1990885) (lf 846758097833033748) (lf 1990885) (lf 1990885)) (node (lf 3506487) (lf 9003002003250161090620) (lf 3506487) (lf 3506487))) (node (node (lf 121508719730837) (lf 7895963154052764991516) (lf 121508719730837) (lf 121508719730837)) (node (lf 96718788228421268288176160) (lf 120952655151140) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16175194343) (lf 828760191729549348) (lf 16175194343) (lf 16175194343)) (lf 3277173))) (node (node (node (lf 10000375941) (lf 864793393975787578) (lf 10000375941) (lf 10000375941)) (node (lf 15570641062) (lf 7896161319033439420456) (lf 15570641062) (lf 15570641062)) (node (lf 120410953392339) (lf 13154902124) (lf 120410953392339) (lf 120410953392339)) (node (lf 8389615675) (lf 846777889042399280) (lf 8389615675) (lf 8389615675))) (node (node (lf 13892722831) (lf 8855220860888101011472) (lf 13892722831) (lf 13892722831)) (node (lf 8929061901273685835922) (lf 963875879145439284) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 138003542139083) (lf 107761535156236) (lf 138003542139083) (lf 138003542139083)) (node (lf 3293443) (lf 107764085784626) (lf 3293443) (lf 3293443))) (node (node (lf 12282159239) (lf 100059182432280) (lf 12282159239) (lf 12282159239)) (node (lf 94905178124558541550665754) (lf 1135039055815114848) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16443580645) (lf 882806691966943252) (lf 16443580645) (lf 16443580645)) (node (lf 3522881) (lf 15570960582) (lf 3522881) (lf 3522881))) (node (node (lf 1826971) (lf 864776894657495068) (lf 1826971) (lf 1826971)) (node (lf 15369543813) (lf 990896932522786854) (lf 15369543813) (lf 15369543813)) (node (lf 132507124957392) (lf 101162317971492) (lf 132507124957392) (lf 132507124957392)) (lf 10939293748))) (node (node (node (lf 335897) (lf 1080980469741125716) (lf 335897) (lf 335897)) (node (lf 1540266) (lf 981880382318608430) (lf 1540266) (lf 1540266)) (node (lf 64327672045651) (lf 945866978798223434) (lf 64327672045651) (lf 64327672045651)) (node (lf 68727329235005) (lf 13289160752) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 936836693155233932) (lf 7896071233846752313360) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 64325255864341) (lf 131948912312372) (lf 64325255864341) (lf 64325255864341)) (node (lf 68725987057749) (lf 936852085981806604) (lf 68725987057749) (lf 68725987057749)) (node (lf 3293461) (lf 882808893406150712) (lf 3293461) (lf 3293461))) (node (node (lf 10537361555) (lf 102261024309272) (lf 10537361555) (lf 10537361555)) (node (lf 68723839311931) (lf 105013292859412) (lf 68723839311931) (lf 68723839311931)) (node (lf 16175145191) (lf 1098987170662613012) (lf 16175145191) (lf 16175145191)) (node (lf 3277145) (lf 120960238583900) (lf 3277145) (lf 3277145))) (node (node (lf 6509830161) (lf 7896071240443822080028) (lf 6509830161) (lf 6509830161)) (node (lf 14698537163) (lf 111057050353712) (lf 14698537163) (lf 14698537163)) (node (lf 16577880243) (lf 127556905418788) (lf 16577880243) (lf 16577880243)) (lf 1080953530431176720))) (node (node (node (lf 13624500363) (lf 954842291477086224) (lf 13624500363) (lf 13624500363)) (node (lf 1071961176664260774) (lf 8043645202929371578414) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 134704470204565) (lf 115455969452114) (lf 134704470204565) (lf 134704470204565)) (node (lf 1007735) (lf 111057922768944) (lf 1007735) (lf 1007735))) (node (node (lf 14161240211) (lf 756690501989793816) (lf 14161240211) (lf 14161240211)) (node (lf 100617327796375) (lf 981886979791339578) (lf 100617327796375) (lf 100617327796375)) (node (lf 778331) (lf 127552744947724) (lf 778331) (lf 778331)) (node (lf 3162407) (lf 1098992670636671032) (lf 3162407) (lf 3162407))) (node (node (lf 51131384569877) (lf 1135023662652096536) (lf 51131384569877) (lf 51131384569877)) (node (lf 16980123837) (lf 1098959680724000788) (lf 16980123837) (lf 16980123837)) (node (lf 15772246187) (lf 114360349671460) (lf 15772246187) (lf 15772246187)) (lf 3162467)) (node (node (lf 10773348921001831055364) (lf 6715398561528040243240) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 120960239354052) (lf 114361155444786) (lf 120960239354052) (lf 120960239354052)) (node (lf 16980549861) (lf 1098969576328527910) (lf 16980549861) (lf 16980549861)) (lf 864780749122306076)))) (node (node (node (node (lf 1204359) (lf 1080959575597277230) (lf 1204359) (lf 1204359)) (node (lf 1384489) (lf 819747497601056808) (lf 1384489) (lf 1384489)) (node (lf 8781650092016033906830) (lf 111063829307466) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17248985321) (lf 1098986072627380266) (lf 17248985321) (lf 17248985321))) (node (node (lf 10537246853) (lf 7895963147455695224848) (lf 10537246853) (lf 10537246853)) (node (lf 63225878470707) (lf 954863182198259764) (lf 63225878470707) (lf 63225878470707)) (node (lf 6510272537) (lf 76969035464716) (lf 6510272537) (lf 6510272537)) (node (lf 8657969249) (lf 7748461271151486107698) (lf 8657969249) (lf 8657969249))) (node (node (lf 954848892909928580) (lf 1080956277062172696) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11511056563710483300376) (lf 9298122900026426048596) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1990887) (lf 990873288056373268) (lf 1990887) (lf 1990887)) (node (lf 3359035) (lf 115462681165906) (lf 3359035) (lf 3359035))) (node (node (lf 8117414157133615939724) (lf 9297915703657241051164) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 869299194305118368) (lf 14966161444) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16040943791) (lf 114361155076132) (lf 16040943791) (lf 16040943791)) (lf 3309943))) (node (node (node (lf 1105927) (lf 102265520914490) (lf 1105927) (lf 1105927)) (node (lf 10994736881380318601250) (lf 963862685677174824) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 133605361377491) (lf 122609104109642) (lf 133605361377491) (lf 133605361377491)) (node (lf 16980599003) (lf 114361557778480) (lf 16980599003) (lf 16980599003))) (node (node (lf 13892706439) (lf 954842291477315600) (lf 13892706439) (lf 13892706439)) (node (lf 64325255864371) (lf 1135012667535654964) (lf 64325255864371) (lf 64325255864371)) (node (lf 9224371956933029675210) (lf 1098955282677366796) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3178765) (lf 1098987172675878962) (lf 3178765) (lf 3178765))) (node (node (lf 1677910037) (lf 117653515960344) (lf 1677910037) (lf 1677910037)) (node (lf 138001394393267) (lf 860288693293219852) (lf 138001394393267) (lf 138001394393267)) (node (lf 1892455) (lf 828743702544842772) (lf 1892455) (lf 1892455)) (node (lf 3260747) (lf 134155989467252) (lf 3260747) (lf 3260747))) (node (node (lf 1564815) (lf 1080949679992504348) (lf 1564815) (lf 1564815)) (node (lf 127008023044231) (lf 1098983323579875366) (lf 127008023044231) (lf 127008023044231)) (node (lf 1990771) (lf 990895278289027108) (lf 1990771) (lf 1990771)) (lf 89619861536784))) (node (node (node (lf 1812045835) (lf 1080983768276009050) (lf 1812045835) (lf 1812045835)) (node (lf 1433647) (lf 7084369475098456277038) (lf 1433647) (lf 1433647)) (node (lf 6241820693) (lf 127558315753546) (lf 6241820693) (lf 6241820693)) (node (lf 139105067245789) (lf 120959433146416) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1543675923) (lf 7896161305839299887120) (lf 1543675923) (lf 1543675923)) (node (lf 64324987297813) (lf 864791190456238134) (lf 64324987297813) (lf 64324987297813)) (node (lf 12839492374438441861204) (lf 1098986070614114316) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 3522845) (lf 108864805994552) (lf 3522845) (lf 3522845))) (node (node (lf 12550627475) (lf 954868679756480536) (lf 12550627475) (lf 12550627475)) (node (lf 35738221977629) (lf 860285395295158292) (lf 35738221977629) (lf 35738221977629)) (node (lf 132506789388457) (lf 990906277163663380) (lf 132506789388457) (lf 132506789388457)) (node (lf 3195229) (lf 134154378182764) (lf 3195229) (lf 3195229))) (node (node (lf 12953329809) (lf 7896161312436369653788) (lf 12953329809) (lf 12953329809)) (node (lf 14698504331) (lf 115461539381296) (lf 14698504331) (lf 14698504331)) (node (lf 9224480056519836713138) (lf 134154378182692) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 10939170840))) (node (node (node (lf 15944059559941) (lf 1080943082922508304) (lf 15944059559941) (lf 15944059559941)) (node (lf 35737416622121) (lf 7822347324439237607470) (lf 35737416622121) (lf 35737416622121)) (node (lf 1098995421161226388) (lf 120953527591004) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2105583) (lf 15570960432) (lf 2105583) (lf 2105583))) (node (node (lf 15944596496403) (lf 864776894657298456) (lf 15944596496403) (lf 15944596496403)) (node (lf 9076653869361651925158) (lf 7896161332227578953792) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827031) (lf 828743699055018004) (lf 1827031) (lf 1827031)) (node (lf 3260715) (lf 1099005864776204344) (lf 3260715) (lf 3260715))) (node (node (lf 85837127663781805736280076) (lf 1135024762163740696) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 532543) (lf 122606955348004) (lf 532543) (lf 532543)) (node (lf 13429788193594314408036) (lf 114360618139684) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3244397)) (node (node (lf 30239724216359) (lf 7822203205952626606120) (lf 30239724216359) (lf 30239724216359)) (node (lf 120960239304844) (lf 107764958822456) (lf 120960239304844) (lf 120960239304844)) (node (lf 1135041812513980628) (lf 936852087726637094) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 1080953531236483100))))) (node (node (node (node (node (lf 155653) (lf 837761900606865448) (lf 155653) (lf 155653)) (node (lf 100617059377319) (lf 819747494782468136) (lf 100617059377319) (lf 100617059377319)) (node (lf 131405666967755) (lf 114361558097976) (lf 131405666967755) (lf 131405666967755)) (node (lf 2023655) (lf 127557308825638) (lf 2023655) (lf 2023655))) (node (node (lf 1206980094371930116) (lf 6862891436130552741904) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 62125695688721) (lf 9298113871936450363438) (lf 62125695688721) (lf 62125695688721)) (node (lf 118211661586583) (lf 134148204101727) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056415) (lf 1098993765584617520) (lf 2056415) (lf 2056415))) (node (node (lf 46732801155093) (lf 1080949679992307736) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737953558581) (lf 963875879816708160) (lf 35737953558581) (lf 35737953558581)) (node (lf 942181) (lf 127553281228820) (lf 942181) (lf 942181)) (node (lf 3244337) (lf 1098986073835339836) (lf 3244337) (lf 3244337))) (node (node (lf 121508719730843) (lf 1135039055815114776) (lf 121508719730843) (lf 121508719730843)) (node (lf 1564859) (lf 13154115620) (lf 1564859) (lf 1564859)) (node (lf 1957999) (lf 13287948324) (lf 1957999) (lf 1957999)) (lf 3375473))) (node (node (node (lf 1089541) (lf 10939531316) (lf 1089541) (lf 1089541)) (node (lf 31339370061861) (lf 837761896110571560) (lf 31339370061861) (lf 31339370061861)) (node (lf 1728595) (lf 115461875032146) (lf 1728595) (lf 1728595)) (node (lf 1153056760913526968) (lf 107764085309488) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 1140973575) (lf 783705503489703952) (lf 1140973575) (lf 1140973575)) (node (lf 102816619585683) (lf 864793387331960884) (lf 102816619585683) (lf 102816619585683)) (node (lf 794649) (lf 127552744357900) (lf 794649) (lf 794649)) (node (lf 17249050817) (lf 8117414167024857743410) (lf 17249050817) (lf 17249050817))) (node (node (lf 1677910035) (lf 927837185984806936) (lf 1677910035) (lf 1677910035)) (node (lf 105565532897448) (lf 1135023662652194900) (lf 105565532897448) (lf 105565532897448)) (node (lf 1990851) (lf 6936777493816350752788) (lf 1990851) (lf 1990851)) (node (lf 3277117) (lf 990907379896516690) (lf 3277117) (lf 3277117))) (node (node (lf 1319063) (lf 7895990175650529263644) (lf 1319063) (lf 1319063)) (node (lf 680003) (lf 1004400584578973734) (lf 680003) (lf 680003)) (node (lf 1974385) (lf 107764488011812) (lf 1974385) (lf 1974385)) (lf 3416479))) (node (node (node (lf 11208417415) (lf 105564055797824) (lf 11208417415) (lf 11208417415)) (node (lf 15772016811) (lf 1134999473396383784) (lf 15772016811) (lf 15772016811)) (node (lf 8929188018558074372242) (lf 122610312069212) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16846250171) (lf 1098979471933243440) (lf 16846250171) (lf 16846250171))) (node (node (lf 3288473613) (lf 7084369458605781860368) (lf 3288473613) (lf 3288473613)) (node (lf 64324987412517) (lf 1135023662652096564) (lf 64324987412517) (lf 64324987412517)) (node (lf 1810525) (lf 9002812825677532119052) (lf 1810525) (lf 1810525)) (node (lf 3326221) (lf 127557308923954) (lf 3326221) (lf 3326221))) (node (node (lf 270361) (lf 864791188308672536) (lf 270361) (lf 270361)) (node (lf 9224227824150620029098) (lf 909804096918732812) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15638257863) (lf 9002857866071852417044) (lf 15638257863) (lf 15638257863)) (node (lf 3490127) (lf 127556905697354) (lf 3490127) (lf 3490127))) (node (node (lf 2214830097) (lf 7822257242551085383708) (lf 2214830097) (lf 2214830097)) (node (lf 8486466157489704943750) (lf 1004423674591936554) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8255332403) (lf 15570862116) (lf 8255332403) (lf 8255332403)) (lf 837759150552727568))) (node (node (node (lf 5033517067) (lf 702640708586242064) (lf 5033517067) (lf 5033517067)) (node (lf 61026049810471) (lf 7896044228741662457902) (lf 61026049810471) (lf 61026049810471)) (node (lf 121510330785941) (lf 122610312151132) (lf 121510330785941) (lf 121510330785941)) (node (lf 139104664395965) (lf 120959567364144) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10134659219) (lf 963849491537641488) (lf 10134659219) (lf 10134659219)) (node (lf 65424633258023) (lf 7896071256936496496698) (lf 65424633258023) (lf 65424633258023)) (node (lf 16980353243) (lf 1044946173620207628) (lf 16980353243) (lf 16980353243)) (node (lf 3522847) (lf 107764488437816) (lf 3522847) (lf 3522847))) (node (node (lf 8043618171440365453450) (lf 1135012667535654936) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11658900734477227950108) (lf 122608835264532) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 7315742795) (lf 9003001981259928535060) (lf 7315742795) (lf 7315742795)) (lf 3318163)) (node (node (lf 352291) (lf 963856088607408156) (lf 352291) (lf 352291)) (node (lf 14832722117) (lf 14966161456) (lf 14832722117) (lf 14832722117)) (node (lf 13724936101522781667380) (lf 801731996492890150) (lf 13724936101522781667380) (lf 13724936101522781667380)) (lf 13087014936)))) (node (node (node (node (lf 155659) (lf 1080956280485314600) (lf 155659) (lf 155659)) (node (lf 100617059360903) (lf 963862685005807656) (lf 100617059360903) (lf 100617059360903)) (node (lf 131405532717255) (lf 107764756766780) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577880247) (lf 1099005863568244774) (lf 16577880247) (lf 16577880247))) (node (node (lf 10537246859) (lf 8855139796094808195088) (lf 10537246859) (lf 10537246859)) (node (lf 62126769446929) (lf 981880382721572910) (lf 62126769446929) (lf 62126769446929)) (node (lf 1108007568553951382) (lf 666609713886167052) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2023615) (lf 15570141232) (lf 2023615) (lf 2023615))) (node (node (lf 83418980840616371656237074) (lf 819747494782369816) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 35737953558553) (lf 1135012667535917120) (lf 35737953558553) (lf 35737953558553)) (node (lf 106994141370981130044981282) (lf 9002776801278559600660) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3424565) (lf 127557309005884) (lf 3424565) (lf 3424565))) (node (node (lf 121508719763613) (lf 6862945485923151052828) (lf 121508719763613) (lf 121508719763613)) (node (lf 35738222010417) (lf 122609103093796) (lf 35738222010417) (lf 35738222010417)) (node (lf 7449927727) (lf 15569649700) (lf 7449927727) (lf 7449927727)) (lf 3539313))) (node (node (node (lf 1409392645) (lf 927841589735833654) (lf 1409392645) (lf 1409392645)) (node (lf 128105521160359) (lf 864783493874843688) (lf 128105521160359) (lf 128105521160359)) (node (lf 102158438002440724053245970) (lf 122610312052828) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 140753864818872) (lf 127555294609456) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 9731956875) (lf 7895990169053459496976) (lf 9731956875) (lf 9731956875)) (node (lf 1089973376620322978) (lf 1080966172666970164) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 104576584825608357357961242) (lf 801717702841729036) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3227907) (lf 114362364084274) (lf 3227907) (lf 3227907))) (node (node (lf 5838921751) (lf 95663954444312) (lf 5838921751) (lf 5838921751)) (node (lf 67623924949035) (lf 1135024762163822678) (lf 67623924949035) (lf 67623924949035)) (node (lf 7852630117) (lf 1044932980017348628) (lf 7852630117) (lf 7852630117)) (node (lf 3440961) (lf 134153572876396) (lf 3440961) (lf 3440961))) (node (node (lf 1269911) (lf 9297942725255005323292) (lf 1269911) (lf 1269911)) (node (lf 1728707) (lf 114362028441638) (lf 1728707) (lf 1728707)) (node (lf 132507192074449) (lf 945857082320945188) (lf 132507192074449) (lf 132507192074449)) (lf 3473791))) (node (node (node (lf 2751668241) (lf 113260637192270) (lf 2751668241) (lf 2751668241)) (node (lf 8633913991695749628042) (lf 864786790262145070) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6241820755) (lf 134153707708532) (lf 6241820755) (lf 6241820755)) (node (lf 70926889558125) (lf 127555965780016) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 114909770817677) (lf 7822257235954015617040) (lf 114909770817677) (lf 114909770817677)) (node (lf 64325524332597) (lf 119853210615860) (lf 64325524332597) (lf 64325524332597)) (node (lf 68725718605909) (lf 8117396131735627300876) (lf 68725718605909) (lf 68725718605909)) (node (lf 3490065) (lf 127555295084594) (lf 3490065) (lf 3490065))) (node (node (lf 3959660571) (lf 1080963973643681816) (lf 3959660571) (lf 3959660571)) (node (lf 1548349) (lf 127558315245580) (lf 1548349) (lf 1548349)) (node (lf 16577781959) (lf 990899680093896724) (lf 16577781959) (lf 16577781959)) (node (lf 3277139) (lf 115462680445010) (lf 3277139) (lf 3277139))) (node (node (lf 4362346521) (lf 9297996768450533867548) (lf 4362346521) (lf 4362346521)) (node (lf 12175256455500754599946) (lf 13154115632) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16443662547) (lf 15570878500) (lf 16443662547) (lf 16443662547)) (lf 963859940119330832))) (node (node (node (lf 11476787339) (lf 819734300642705424) (lf 11476787339) (lf 11476787339)) (node (lf 131403384971431) (lf 9297996778346138517550) (lf 131403384971431) (lf 131403384971431)) (node (lf 134705007206597) (lf 134154378182751) (lf 134705007206597) (lf 134705007206597)) (node (lf 1153060609606779068) (lf 114362765885488) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 12013723795) (lf 1080943082923098128) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669491) (lf 954865382027067450) (lf 135802102669491) (lf 135802102669491)) (node (lf 16980353181) (lf 114358605414412) (lf 16980353181) (lf 16980353181)) (node (lf 3260709) (lf 909828287046959160) (lf 3260709) (lf 3260709))) (node (node (lf 51129505521677) (lf 981901273039798296) (lf 51129505521677) (lf 51129505521677)) (node (lf 16980091067) (lf 990873288258060308) (lf 16980091067) (lf 16980091067)) (node (lf 16040943787) (lf 91262686642212) (lf 16040943787) (lf 16040943787)) (lf 3490145)) (node (node (lf 1466531) (lf 1134992876326617116) (lf 1466531) (lf 1466531)) (node (lf 14027366541) (lf 107764958773298) (lf 14027366541) (lf 14027366541)) (node (lf 16980549875) (lf 990883183661023270) (lf 16980549875) (lf 16980549875)) (lf 89620667072540)))) (node (node (node (node (lf 1204357) (lf 864786790463569966) (lf 1204357) (lf 1204357)) (node (lf 8486285992611741450374) (lf 6863008542915004121128) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8191291231262545068174) (lf 13289160799) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16577896681) (lf 936852087995072554) (lf 16577896681) (lf 16577896681))) (node (node (lf 10537279629) (lf 6862945479326081286160) (lf 10537279629) (lf 10537279629)) (node (lf 1466419) (lf 9298239972726016966702) (lf 1466419) (lf 1466419)) (node (lf 712789) (lf 8117234002149041668108) (lf 712789) (lf 712789)) (node (lf 8658067569) (lf 882806693980209202) (lf 8658067569) (lf 8658067569))) (node (node (lf 117108525670547) (lf 963862685005709336) (lf 117108525670547) (lf 117108525670547)) (node (lf 31339638497305) (lf 8043744303011894837332) (lf 31339638497305) (lf 31339638497305)) (node (lf 1876163) (lf 107762072027156) (lf 1876163) (lf 1876163)) (node (lf 3522871) (lf 13960265924) (lf 3522871) (lf 3522871))) (node (node (lf 121508719730829) (lf 8043537106642709839900) (lf 121508719730829) (lf 121508719730829)) (node (lf 96718788228421268019740704) (lf 122610311200804) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16175194319) (lf 846774590507466788) (lf 16175194319) (lf 16175194319)) (lf 3309941))) (node (node (node (lf 13221601413) (lf 927843788759089210) (lf 13221601413) (lf 13221601413)) (node (lf 15570763945) (lf 954855486422417448) (lf 15570763945) (lf 15570763945)) (node (lf 133605092925651) (lf 13154222175) (lf 133605092925651) (lf 133605092925651)) (node (lf 8255135803) (lf 107764488011824) (lf 8255135803) (lf 8255135803))) (node (node (lf 11745222795) (lf 9297942718657935556624) (lf 11745222795) (lf 11745222795)) (node (lf 33538930286643) (lf 981890277923356724) (lf 33538930286643) (lf 33538930286643)) (node (lf 138003407855819) (lf 114358604922892) (lf 138003407855819) (lf 138003407855819)) (node (lf 3211529) (lf 1098986073164251186) (lf 3211529) (lf 3211529))) (node (node (lf 14429642887) (lf 102258474123288) (lf 14429642887) (lf 14429642887)) (node (lf 94905178124558541550600218) (lf 13154902111) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15638241477) (lf 7453313349478921994260) (lf 15638241477) (lf 15638241477)) (node (lf 3547567) (lf 134154378854516) (lf 3547567) (lf 3547567))) (node (node (lf 1237135) (lf 954848888547082268) (lf 1237135) (lf 1237135)) (node (lf 1026937276495052932) (lf 1004423674323501094) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 140753663541456) (lf 1098979471933243428) (lf 140753663541456) (lf 140753663541456)) (lf 105564055560256))) (node (node (node (lf 9740061028098951397380) (lf 117660831187030) (lf 9740061028098951397380) (lf 9740061028098951397380)) (node (lf 1392780) (lf 95663954493486) (lf 1392780) (lf 1392780)) (node (lf 51132995624981) (lf 990902975072010314) (lf 51132995624981) (lf 51132995624981)) (node (lf 68726792364093) (lf 111063828348976) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 114359947894926) (lf 864770299735310352) (lf 114359947894926) (lf 114359947894926)) (node (lf 33538661720085) (lf 138546787385396) (lf 33538661720085) (lf 33538661720085)) (node (lf 53332555767837) (lf 1044938477038698508) (lf 53332555767837) (lf 53332555767837)) (node (lf 3375389) (lf 936852088934596664) (lf 3375389) (lf 3375389))) (node (node (lf 10537361547) (lf 1080966172666970136) (lf 10537361547) (lf 10537361547)) (node (lf 33539064504349) (lf 81370236092436) (lf 33539064504349) (lf 33539064504349)) (node (lf 132506789404841) (lf 936859783100186644) (lf 132506789404841) (lf 132506789404841)) (node (lf 3359067) (lf 1098999269317050460) (lf 3359067) (lf 3359067))) (node (node (lf 6510092321) (lf 864776896805077020) (lf 6510092321) (lf 6510092321)) (node (lf 15772278987) (lf 13960208432) (lf 15772278987) (lf 15772278987)) (node (lf 16846315731) (lf 120960238452772) (lf 16846315731) (lf 16846315731)) (lf 1134996725959720976))) (node (node (node (lf 7453250302387237781643) (lf 963849490866044944) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1071961176664260750) (lf 864786792409727022) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1098999269653364932) (lf 122609640243282) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 115457138689183988937637950) (lf 1098989367538040880) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14161436819) (lf 783712100156669976) (lf 14161436819) (lf 14161436819)) (node (lf 135801968418983) (lf 1080966172667281466) (lf 135801968418983) (lf 135801968418983)) (node (lf 778327) (lf 747678904554389524) (lf 778327) (lf 778327)) (node (lf 3211559) (lf 990893080339775544) (lf 3211559) (lf 3211559))) (node (node (lf 51131384569869) (lf 981902372551442456) (lf 51131384569869) (lf 51131384569869)) (node (lf 16980091037) (lf 1098959680724262932) (lf 16980091037) (lf 16980091037)) (node (lf 1126030764498567338) (lf 990883183660941348) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3309923)) (node (node (lf 88255274414891845003001860) (lf 6862972514117985091624) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 114362766885004) (lf 127558315556914) (lf 114362766885004) (lf 114362766885004)) (node (lf 16980549845) (lf 9002812839971183280166) (lf 16980549845) (lf 16980549845)) (lf 927831143905607708)))) (node (node (node (node (lf 1335431) (lf 100059182432291) (lf 1335431) (lf 1335431)) (node (lf 26940786663461) (lf 9297978760649094119464) (lf 26940786663461) (lf 26940786663461)) (node (lf 16174948559) (lf 111063828521034) (lf 16174948559) (lf 16174948559)) (node (lf 17248985273) (lf 936859784576581674) (lf 17248985273) (lf 17248985273))) (node (node (lf 10537246853) (lf 8043537100045640073232) (lf 10537246853) (lf 10537246853)) (node (lf 92484965266054652776169490) (lf 963870381587218484) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 712729) (lf 801717702841630732) (lf 712729) (lf 712729)) (node (lf 8657969217) (lf 8117396152626348228658) (lf 8657969217) (lf 8657969217))) (node (node (lf 116558702747794) (lf 1134999473395925016) (lf 116558702747794) (lf 116558702747794)) (node (lf 106115288719529) (lf 981901273442500692) (lf 106115288719529) (lf 106115288719529)) (node (lf 1892547) (lf 127553281327124) (lf 1892547) (lf 1892547)) (node (lf 3391803) (lf 120960239304796) (lf 3391803) (lf 3391803))) (node (node (lf 8117414155484147122316) (lf 783712100559470620) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1153027620231151800) (lf 134148203995172) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040911055) (lf 990889780730806308) (lf 16040911055) (lf 16040911055)) (lf 3449251))) (node (node (node (lf 319495) (lf 1080966176089964602) (lf 319495) (lf 319495)) (node (lf 10994736874783047434250) (lf 9298122875837170237480) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 120410953375891) (lf 13960265919) (lf 120410953375891) (lf 120410953375891)) (node (lf 16980598971) (lf 945857082320945200) (lf 16980598971) (lf 16980598971))) (node (node (lf 13892968591) (lf 963849490866274320) (lf 13892968591) (lf 13892968591)) (node (lf 33538661834789) (lf 963886874261880884) (lf 33538661834789) (lf 33538661834789)) (node (lf 8191345281055680184474) (lf 6789203536828359393292) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3195149) (lf 1044946176170344498) (lf 3195149) (lf 3195149))) (node (node (lf 204823) (lf 119852807651352) (lf 204823) (lf 204823)) (node (lf 138001394393259) (lf 107761535279116) (lf 138001394393259) (lf 138001394393259)) (node (lf 7449927719) (lf 9002839851673342902292) (lf 7449927719) (lf 7449927719)) (node (lf 3342667) (lf 127557309120586) (lf 3342667) (lf 3342667))) (node (node (lf 1826959) (lf 1134992876326256668) (lf 1826959) (lf 1826959)) (node (lf 1035945575865442498) (lf 107764958707754) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7852679251) (lf 127555965780004) (lf 7852679251) (lf 7852679251)) (lf 734172510832263184))) (node (node (node (lf 2885787659) (lf 1135026963804553306) (lf 2885787659) (lf 2885787659)) (node (lf 26941189349415) (lf 7822239238048180518958) (lf 26941189349415) (lf 26941189349415)) (node (lf 7852433429) (lf 111057922941002) (lf 7852433429) (lf 7852433429)) (node (lf 139105067245757) (lf 15570862128) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1812111379) (lf 8043735258429244735504) (lf 1812111379) (lf 1812111379)) (node (lf 93091568025198314593337364) (lf 8855301946572114755638) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12839366271999406669852) (lf 114362497990668) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 3359007) (lf 909834889216999480) (lf 3359007) (lf 3359007))) (node (node (lf 14698111123) (lf 963875879145439256) (lf 14698111123) (lf 14698111123)) (node (lf 68723839311925) (lf 860288693830090772) (lf 68723839311925) (lf 68723839311925)) (node (lf 15638241449) (lf 127557308678164) (lf 15638241449) (lf 15638241449)) (node (lf 3244381) (lf 9003002015344788996178) (lf 3244381) (lf 3244381))) (node (node (lf 105563922071696) (lf 8043735265026314502172) (lf 105563922071696) (lf 105563922071696)) (node (lf 8634058124478159274122) (lf 122610311200816) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2007157) (lf 127558113525796) (lf 2007157) (lf 2007157)) (lf 100066497314840))) (node (node (node (lf 9887580933094851559428) (lf 1134986279256260624) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 26941189333009) (lf 7896161322331974303790) (lf 26941189333009) (lf 26941189333009)) (node (lf 9003002017000365523092) (lf 122610311331932) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2105567) (lf 13959528496) (lf 2105567) (lf 2105567))) (node (node (lf 29139004465171) (lf 954848888546885656) (lf 29139004465171) (lf 29139004465171)) (node (lf 9076653869361651925142) (lf 8043735284817523802176) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827023) (lf 846758097832935444) (lf 1827023) (lf 1827023)) (node (lf 3309867) (lf 1098979471933669432) (lf 3309867) (lf 3309867))) (node (node (lf 85837127663781805736230924) (lf 119853210615832) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 516155) (lf 12818186276) (lf 516155) (lf 516155)) (node (lf 1639371844329750628) (lf 97859890708516) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3260781)) (node (node (lf 56628540203047) (lf 8043564134837543878696) (lf 56628540203047) (lf 56628540203047)) (node (lf 1695823) (lf 107764488331320) (lf 1695823) (lf 1695823)) (node (lf 7986798647) (lf 1044938478783528998) (lf 7986798647) (lf 7986798647)) (lf 1134996726765027356))))) (node (node (node (node (node (lf 286725) (lf 864783498371137576) (lf 286725) (lf 286725)) (node (lf 96218610196615) (lf 837761893560385576) (lf 96218610196615) (lf 96218610196615)) (node (lf 114912858300559) (lf 1004418177973239864) (lf 114912858300559) (lf 114912858300559)) (node (lf 2023639) (lf 114360350244902) (lf 2023639) (lf 2023639))) (node (node (lf 9731940491) (lf 7084252365015470014480) (lf 9731940491) (lf 9731940491)) (node (lf 35737416572945) (lf 963865984212058158) (lf 35737416572945) (lf 35737416572945)) (node (lf 135804116066455) (lf 134155384815724) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056383) (lf 127558113525808) (lf 2056383) (lf 2056383))) (node (node (lf 29139004465157) (lf 1134992876326060056) (lf 29139004465157) (lf 29139004465157)) (node (lf 31339772813353) (lf 8855401031261475225664) (lf 31339772813353) (lf 31339772813353)) (node (lf 876647) (lf 1098959680723779604) (lf 876647) (lf 876647)) (node (lf 3162419) (lf 114362498383932) (lf 3162419) (lf 3162419))) (node (node (lf 88521223348365) (lf 6420223628153316507676) (lf 88521223348365) (lf 88521223348365)) (node (lf 1564855) (lf 13289119780) (lf 1564855) (lf 1564855)) (node (lf 7584211047) (lf 111055640854564) (lf 7584211047) (lf 7584211047)) (lf 3457393))) (node (node (node (lf 106501) (lf 131952334995508) (lf 106501) (lf 106501)) (node (lf 3288670245) (lf 8855274917277769089064) (lf 3288670245) (lf 3288670245)) (node (lf 50033618231379) (lf 122609640964178) (lf 50033618231379) (lf 50033618231379)) (node (lf 140753999134904) (lf 909824986230177840) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 3154255887) (lf 6862972500923845558288) (lf 3154255887) (lf 3154255887)) (node (lf 133603213631667) (lf 954865381221548084) (lf 133603213631667) (lf 133603213631667)) (node (lf 1549291054145634328) (lf 1098955282677268492) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 2105585) (lf 1044938479588835378) (lf 2105585) (lf 2105585))) (node (node (lf 1677910023) (lf 954858784151683096) (lf 1677910023) (lf 1677910023)) (node (lf 1531963) (lf 981902372954128470) (lf 1531963) (lf 1531963)) (node (lf 1990819) (lf 882803393432010772) (lf 1990819) (lf 1990819)) (node (lf 3350935) (lf 1098993770953605202) (lf 3350935) (lf 3350935))) (node (node (lf 1319055) (lf 8043564128240474112028) (lf 1319055) (lf 1319055)) (node (lf 1614019) (lf 860288695038050342) (lf 1614019) (lf 1614019)) (node (lf 70926084186161) (lf 108863999639588) (lf 70926084186161) (lf 70926084186161)) (lf 3539325))) (node (node (node (lf 13355901063) (lf 1080969474624847936) (lf 13355901063) (lf 13355901063)) (node (lf 12550758539) (lf 9298239969427482083368) (lf 12550758539) (lf 12550758539)) (node (lf 8929206032956583854226) (lf 15570878655) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16846119099) (lf 107764756480048) (lf 16846119099) (lf 16846119099))) (node (node (lf 3288604689) (lf 7822239221555506102288) (lf 3288604689) (lf 3288604689)) (node (lf 64324987412501) (lf 117654187327540) (lf 64324987412501) (lf 64324987412501)) (node (lf 53332555817045) (lf 6936804511016068513804) (lf 53332555817045) (lf 53332555817045)) (node (lf 3375377) (lf 114361155551282) (lf 3375377) (lf 3375377))) (node (node (lf 3825475609) (lf 954863182198259736) (lf 3825475609) (lf 3825475609)) (node (lf 9224227824150620029082) (lf 114358605307916) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15638257831) (lf 108864805699604) (lf 15638257831) (lf 15638257831)) (node (lf 3539279) (lf 1099005865984163914) (lf 3539279) (lf 3539279))) (node (node (lf 4362346525) (lf 7896044218846057807900) (lf 4362346525) (lf 4362346525)) (node (lf 1663051) (lf 105015306240048) (lf 1663051) (lf 1663051)) (node (lf 7718199347) (lf 13154222116) (lf 7718199347) (lf 7718199347)) (lf 864780748316999696))) (node (node (node (lf 9597722763) (lf 756683904919994384) (lf 9597722763) (lf 9597722763)) (node (lf 91277957943850287122169870) (lf 8043618181331607306286) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 134704470319301) (lf 15570960479) (lf 134704470319301) (lf 134704470319301)) (node (lf 1153060609606975708) (lf 15570878512) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10403094675) (lf 8855401004873196158992) (lf 10403094675) (lf 10403094675)) (node (lf 65424633159703) (lf 864793389479493690) (lf 65424633159703) (lf 65424633159703)) (node (lf 14832853149) (lf 945870280353005580) (lf 14832853149) (lf 14832853149)) (node (lf 3178789) (lf 1098986073566904376) (lf 3178789) (lf 3178789))) (node (node (lf 1286173) (lf 954876376337989656) (lf 1286173) (lf 1286173)) (node (lf 12953559227) (lf 909808494965243924) (lf 12953559227) (lf 12953559227)) (node (lf 7315742763) (lf 127553281818644) (lf 7315742763) (lf 7315742763)) (lf 3375457)) (node (node (lf 417827) (lf 981870487116922908) (lf 417827) (lf 417827)) (node (lf 13624713357) (lf 134153237332016) (lf 13624713357) (lf 13624713357)) (node (lf 13724904574675183108148) (lf 828753594659766310) (lf 13724904574675183108148) (lf 13724904574675183108148)) (lf 131952334995480)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1134999476013858856) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875364007) (lf 92365419610152) (lf 127005875364007) (lf 127005875364007)) (node (lf 113813078204559) (lf 114361826533436) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577781975) (lf 114360618188842) (lf 16577781975) (lf 16577781975))) (node (node (lf 1155211) (lf 6420223621556246741008) (lf 1155211) (lf 1155211)) (node (lf 11216124835161333678120) (lf 9298140893534214635566) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1108007568553853078) (lf 6789068428839538032652) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1958111) (lf 134155988795440) (lf 1958111) (lf 1958111))) (node (node (lf 83418980840614172431630340) (lf 837761893560287256) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339772715033) (lf 9298239982621621616704) (lf 31339772715033) (lf 31339772715033)) (node (lf 1892581) (lf 801722100888240148) (lf 1892581) (lf 1892581)) (node (lf 3359031) (lf 114361826639932) (lf 3359031) (lf 3359031))) (node (node (lf 103914386137229) (lf 7084306414808068325404) (lf 103914386137229) (lf 103914386137229)) (node (lf 96716463925156082222497824) (lf 13959421988) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7449731119) (lf 7248150564) (lf 7449731119) (lf 7449731119)) (lf 3178869))) (node (node (node (lf 2483134469) (lf 100066497658934) (lf 2483134469) (lf 2483134469)) (node (lf 12349415590) (lf 8855301938875533361192) (lf 12349415590) (lf 12349415590)) (node (lf 102158438020455122562727954) (lf 15570862175) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2056315) (lf 97863783039024) (lf 2056315) (lf 2056315))) (node (node (lf 9731956871) (lf 8043564121643404345360) (lf 9731956871) (lf 9731956871)) (node (lf 1089971177395601554) (lf 1135009369000722484) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 104576584825608357357895706) (lf 828739301008605196) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3260675) (lf 990899682107162674) (lf 3260675) (lf 3260675))) (node (node (lf 12282159251) (lf 1080959575597105176) (lf 12282159251) (lf 12282159251)) (node (lf 94902964506261946789871642) (lf 1080983764853325914) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 7315693605) (lf 9002812830075578630164) (lf 7315693605) (lf 7315693605)) (node (lf 3473729) (lf 115462681182290) (lf 3473729) (lf 3473729))) (node (node (lf 1269903) (lf 819740897712701468) (lf 1269903) (lf 1269903)) (node (lf 15369674949) (lf 945860936248999974) (lf 15369674949) (lf 15369674949)) (node (lf 1153054011731804368) (lf 990893079265738788) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3506559))) (node (node (node (lf 204817) (lf 1080977171206242382) (lf 204817) (lf 204817)) (node (lf 12684976269) (lf 954858784151732270) (lf 12684976269) (lf 12684976269)) (node (lf 7852433491) (lf 134155385487476) (lf 7852433491) (lf 7852433491)) (node (lf 68727329366109) (lf 103361341259824) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 87970662170764) (lf 8855274904083629555728) (lf 87970662170764) (lf 87970662170764)) (node (lf 31339638464533) (lf 1080983764853276724) (lf 31339638464533) (lf 31339638464533)) (node (lf 51133398294557) (lf 828739304498331660) (lf 51133398294557) (lf 51133398294557)) (node (lf 3178773) (lf 1099005864373551154) (lf 3178773) (lf 3178773))) (node (node (lf 6107144219) (lf 864793387331960856) (lf 6107144219) (lf 6107144219)) (node (lf 35738222026805) (lf 76973062479884) (lf 35738222026805) (lf 35738222026805)) (node (lf 16577781927) (lf 127556503371796) (lf 16577781927) (lf 16577781927)) (node (lf 3293523) (lf 1098993771758911570) (lf 3293523) (lf 3293523))) (node (node (lf 6509830169) (lf 7600923335263932383260) (lf 6509830169) (lf 6509830169)) (node (lf 12175328513094792527882) (lf 13289119792) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16443662515) (lf 134153707094052) (lf 16443662515) (lf 16443662515)) (lf 981874338628845584))) (node (node (node (lf 11476885643) (lf 837748699420622864) (lf 11476885643) (lf 11476885643)) (node (lf 131403384971407) (lf 7822284274044454305838) (lf 131403384971407) (lf 131403384971407)) (node (lf 121510330671253) (lf 990907373118521426) (lf 121510330671253) (lf 121510330671253)) (node (lf 1139548161054572732) (lf 990902974870536240) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 14161207443) (lf 1134986279256850448) (lf 14161207443) (lf 14161207443)) (node (lf 101717107859607) (lf 9298113878533520130106) (lf 101717107859607) (lf 101717107859607)) (node (lf 1135028616763703452) (lf 1098992667683880972) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3309861) (lf 9002920936257845018680) (lf 3309861) (lf 3309861))) (node (node (lf 33537050976269) (lf 116554675683352) (lf 33537050976269) (lf 33537050976269)) (node (lf 139100906021021) (lf 127558315311124) (lf 139100906021021) (lf 139100906021021)) (node (lf 16846250187) (lf 828753594659684388) (lf 16846250187) (lf 16846250187)) (lf 3514795)) (node (node (lf 10773132748219717271556) (lf 9298239962830412316700) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 14832771213) (lf 107764085678130) (lf 14832771213) (lf 14832771213)) (node (lf 16443662549) (lf 127554489286694) (lf 16443662549) (lf 16443662549)) (lf 819744752848519196)))) (node (node (node (node (lf 1335429) (lf 95668451147822) (lf 1335429) (lf 1335429)) (node (lf 8486322021408760414342) (lf 7084369471799921393704) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8781650092566125297806) (lf 14966898884) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16577896633) (lf 909834888277475370) (lf 16577896633) (lf 16577896633))) (node (node (lf 10537279629) (lf 7084306408210998558736) (lf 10537279629) (lf 10537279629)) (node (lf 32439284441139) (lf 837769590141796404) (lf 32439284441139) (lf 32439284441139)) (node (lf 5839167513) (lf 1044916486805815308) (lf 5839167513) (lf 5839167513)) (node (lf 8658067553) (lf 891813893234950194) (lf 8658067553) (lf 8658067553))) (node (node (lf 117108525670533) (lf 981877083783626776) (lf 117108525670533) (lf 117108525670533)) (node (lf 35737953443865) (lf 963886874932985940) (lf 35737953443865) (lf 35737953443865)) (node (lf 1876131) (lf 108861583654932) (lf 1876131) (lf 1876131)) (node (lf 3211577) (lf 15570878660) (lf 3211577) (lf 3211577))) (node (node (lf 6936696433977169445004) (lf 756690505747988508) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 106115557171361) (lf 15570034724) (lf 106115557171361) (lf 106115557171361)) (node (lf 16175194287) (lf 107764085309476) (lf 16175194287) (lf 16175194287)) (lf 3342709))) (node (node (node (lf 13221666949) (lf 954865386523361338) (lf 13221666949) (lf 13221666949)) (node (lf 1400875) (lf 8855392010868080934952) (lf 1400875) (lf 1400875)) (node (lf 118211795902611) (lf 134153573490804) (lf 118211795902611) (lf 118211795902611)) (node (lf 16980599027) (lf 108863999639600) (lf 16980599027) (lf 16980599027))) (node (node (lf 13892706443) (lf 819734300642934800) (lf 13892706443) (lf 13892706443)) (node (lf 31339638579237) (lf 105559559241780) (lf 31339638579237) (lf 31339638579237)) (node (lf 120410684874907) (lf 990868890009862156) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227913) (lf 114362498302002) (lf 3227913) (lf 3227913))) (node (node (lf 14429905047) (lf 105557411659800) (lf 14429905047) (lf 14429905047)) (node (lf 103916399648939) (lf 666609717040283660) (lf 103916399648939) (lf 103916399648939)) (node (lf 16443547845) (lf 936849887495389204) (lf 16443547845) (lf 16443547845)) (node (lf 3162443) (lf 120959567495260) (lf 3162443) (lf 3162443))) (node (node (lf 1564823) (lf 981870486713958428) (lf 1564823) (lf 1564823)) (node (lf 127008023109831) (lf 127556167974950) (lf 127008023109831) (lf 127008023109831)) (node (lf 1153054011731804368) (lf 107764756480036) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 113260637044803))) (node (node (node (lf 1138699) (lf 1080981569252753494) (lf 1138699) (lf 1138699)) (node (lf 12617859212) (lf 1080959575597154350) (lf 12617859212) (lf 12617859212)) (node (lf 64327135158293) (lf 1004423676739420234) (lf 64327135158293) (lf 64327135158293)) (node (lf 114852675792889672658288700) (lf 13960249392) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 114359947894924) (lf 8855301925681393827856) (lf 114359947894924) (lf 114359947894924)) (node (lf 64325524299813) (lf 1135039055815114804) (lf 64325524299813) (lf 64325524299813)) (node (lf 68725987057693) (lf 114362363772940) (lf 68725987057693) (lf 68725987057693)) (node (lf 3391773) (lf 8117414170323392626744) (lf 3391773) (lf 3391773))) (node (node (lf 12550643867) (lf 1135009369000722456) (lf 12550643867) (lf 12550643867)) (node (lf 68723570860085) (lf 860278798225293332) (lf 68723570860085) (lf 68723570860085)) (node (lf 15638257833) (lf 1044946174157078548) (lf 15638257833) (lf 15638257833)) (node (lf 3391835) (lf 15570960492) (lf 3391835) (lf 3391835))) (node (node (lf 10805813393) (lf 8855301932278463594524) (lf 10805813393) (lf 10805813393)) (node (lf 13893197963) (lf 13959422000) (lf 13893197963) (lf 13893197963)) (node (lf 16846315699) (lf 15570960420) (lf 16846315699) (lf 16846315699)) (lf 92369915805720))) (node (node (node (lf 1155085) (lf 981863889643962384) (lf 1155085) (lf 1155085)) (node (lf 1071961176664227982) (lf 8855301942174068244526) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 990909030104334484) (lf 1099000918718709842) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2105595) (lf 115462680231984) (lf 2105595) (lf 2105595))) (node (node (lf 7748434236364146507923) (lf 85765396856856) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135801968320663) (lf 1135009369001033786) (lf 135801968320663) (lf 135801968320663)) (node (lf 778319) (lf 81367081975828) (lf 778319) (lf 778319)) (node (lf 3162411) (lf 9003002001051137835064) (lf 3162411) (lf 3162411))) (node (node (lf 85835946946058649289785356) (lf 117654187327512) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1135012671898730652) (lf 105014500835364) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 68727060930667) (lf 127554489204772) (lf 68727060930667) (lf 68727060930667)) (lf 3342691)) (node (node (lf 10773348927598900822020) (lf 7084333443002902364200) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 120960239353996) (lf 122607492759602) (lf 120960239353996) (lf 120960239353996)) (node (lf 16443547861) (lf 828753598149492774) (lf 16443547861) (lf 16443547861)) (lf 981874339434151964)))) (node (node (node (node (lf 1204363) (lf 100060054863924) (lf 1204363) (lf 1204363)) (node (lf 2751782949) (lf 7084387486198430908456) (lf 2751782949) (lf 2751782949)) (node (lf 14027448465) (lf 13960249535) (lf 14027448465) (lf 14027448465)) (node (lf 16443580601) (lf 127557308858410) (lf 16443580601) (lf 16443580601))) (node (node (lf 1155205) (lf 756683908678221840) (lf 1155205) (lf 1155205)) (node (lf 92487031301390908245950482) (lf 100062001020980) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 794709) (lf 828739301008506892) (lf 794709) (lf 794709)) (node (lf 8657838145) (lf 9002839868166017318962) (lf 8657838145) (lf 8657838145))) (node (node (lf 116558232961156) (lf 95661001654296) (lf 116558232961156) (lf 116558232961156)) (node (lf 12953526455) (lf 8855419056655101018196) (lf 12953526455) (lf 12953526455)) (node (lf 1892515) (lf 81371108605972) (lf 1892515) (lf 1892515)) (node (lf 3440955) (lf 15570960580) (lf 3440955) (lf 3440955))) (node (node (lf 8117414157133615890572) (lf 6862972507520915324956) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1153027620231151776) (lf 134155384815652) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16040911023) (lf 127555294609444) (lf 16040911023) (lf 16040911023)) (lf 3187075))) (node (node (node (lf 2617434119) (lf 1135009371618508858) (lf 2617434119) (lf 2617434119)) (node (lf 10994736881380117200906) (lf 981877084186689576) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 133605092909203) (lf 13960265823) (lf 133605092909203) (lf 133605092909203)) (node (lf 16846315739) (lf 990893079265738800) (lf 16846315739) (lf 16846315739))) (node (node (lf 7600842263877932630150) (lf 79171280076816) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 33538661834773) (lf 981901273039798324) (lf 33538661834773) (lf 33538661834773)) (node (lf 9224371956933029675162) (lf 882803392895139852) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3244301) (lf 9002920932959310135346) (lf 3244301) (lf 3244301))) (node (node (lf 3825410069) (lf 6442876952) (lf 3825410069) (lf 3825410069)) (node (lf 138001260109995) (lf 107764958461964) (lf 138001260109995) (lf 138001260109995)) (node (lf 7986798631) (lf 882808890990231572) (lf 7986798631) (lf 7986798631)) (node (lf 3359055) (lf 114362766164042) (lf 3359055) (lf 3359055))) (node (node (lf 8191210140627507527822) (lf 7084369465202851627036) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 963883583311200390) (lf 107763548807210) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7852679219) (lf 1098981670956531748) (lf 7852679219) (lf 7852679219)) (lf 756694357259911184))) (node (node (node (lf 5033271307) (lf 131952334995552) (lf 5033271307) (lf 5033271307)) (node (lf 26941189316623) (lf 819750796135940142) (lf 26941189316623) (lf 26941189316623)) (node (lf 64327672045589) (lf 1098989367538212938) (lf 64327672045589) (lf 64327672045589)) (node (lf 139105067049149) (lf 13154222128) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 3422724115) (lf 954842292282884112) (lf 3422724115) (lf 3422724115)) (node (lf 1499191) (lf 954863183003811894) (lf 1499191) (lf 1499191)) (node (lf 14832853205) (lf 990900779068653580) (lf 14832853205) (lf 14832853205)) (node (lf 3408159) (lf 114362364133432) (lf 3408159) (lf 3408159))) (node (node (lf 12550627467) (lf 981890277923356696) (lf 12550627467) (lf 12550627467)) (node (lf 68723839311901) (lf 1004403881905946644) (lf 68723839311901) (lf 68723839311901)) (node (lf 16175145129) (lf 114359142285332) (lf 16175145129) (lf 16175145129)) (node (lf 3277149) (lf 127557442568274) (lf 3277149) (lf 3277149))) (node (node (lf 1335331) (lf 954848889352650780) (lf 1335331) (lf 1335331)) (node (lf 14027415749) (lf 15570821168) (lf 14027415749) (lf 14027415749)) (node (lf 68727329169461) (lf 1098999263142838308) (lf 68727329169461) (lf 68727329169461)) (lf 105564055535640))) (node (node (node (lf 1206973497100812292) (lf 6198808649475800924176) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 62125695688745) (lf 8043735274921919152174) (lf 62125695688745) (lf 62125695688745)) (node (lf 1098999269653250196) (lf 15570141279) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2105535) (lf 134154378182704) (lf 2105535) (lf 2105535))) (node (node (lf 15944596496389) (lf 963856087935844376) (lf 15944596496389) (lf 15944596496389)) (node (lf 9076653869361651826838) (lf 954868680561950784) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12987084341976450695200) (lf 107762071928852) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3359023) (lf 108864806027324) (lf 3359023) (lf 3359023))) (node (node (lf 86322065875085) (lf 1135026961187029016) (lf 86322065875085) (lf 86322065875085)) (node (lf 516151) (lf 122607492284452) (lf 516151) (lf 516151)) (node (lf 1639378441600868458) (lf 101158828245028) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3309933)) (node (node (lf 88858040197222780681601030) (lf 783718700582027304) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12322920488879339945998) (lf 108864470450232) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7986667575) (lf 114362363985958) (lf 7986667575) (lf 7986667575)) (lf 783718705078321192))))) (node (node (node (node (node (lf 90119) (lf 963862690173468712) (lf 90119) (lf 90119)) (node (lf 127005338443943) (lf 864783491727261736) (lf 127005338443943) (lf 127005338443943)) (node (lf 131405666967751) (lf 105015709368376) (lf 131405666967751) (lf 131405666967751)) (node (lf 2023607) (lf 1044956070969835558) (lf 2023607) (lf 2023607))) (node (node (lf 9731940491) (lf 7822122127965194256400) (lf 9731940491) (lf 9731940491)) (node (lf 62126769446953) (lf 8855401021365870575662) (lf 62126769446953) (lf 62126769446953)) (node (lf 1108007568553951430) (lf 666609713080860684) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2023663) (lf 120953527566384) (lf 2023663) (lf 2023663))) (node (node (lf 46732801187861) (lf 783718697226534936) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339772813337) (lf 981890278326222912) (lf 31339772813337) (lf 31339772813337)) (node (lf 942183) (lf 747678905225494548) (lf 942183) (lf 942183)) (node (lf 3195187) (lf 127556637917244) (lf 3195187) (lf 3195187))) (node (node (lf 103914654638229) (lf 756690502795198492) (lf 103914654638229) (lf 103914654638229)) (node (lf 1564847) (lf 14966898724) (lf 1564847) (lf 1564847)) (node (lf 7584211023) (lf 13959036964) (lf 7584211023) (lf 7584211023)) (lf 3482023))) (node (node (node (lf 172037) (lf 138549404860468) (lf 172037) (lf 172037)) (node (lf 3825541157) (lf 7822284270745919422504) (lf 3825541157) (lf 3825541157)) (node (lf 102158438020456222141603906) (lf 120959433957468) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 135256306679992) (lf 114361155076144) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 5301739535) (lf 7084333429808762830864) (lf 5301739535) (lf 5301739535)) (node (lf 133603213598867) (lf 963872580610506804) (lf 133603213598867) (lf 133603213598867)) (node (lf 1794139) (lf 1044926382410612748) (lf 1794139) (lf 1794139)) (node (lf 2105537) (lf 9002857882564526833714) (lf 2105537) (lf 2105537))) (node (node (lf 3691192343) (lf 963865983540641816) (lf 3691192343) (lf 3691192343)) (node (lf 33539064487979) (lf 9298140915524447191126) (lf 33539064487979) (lf 33539064487979)) (node (lf 8929278100447367282850) (lf 891810592686751764) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375425) (lf 1098999268511744092) (lf 3375425) (lf 3375425))) (node (node (lf 1564833) (lf 783712103512260636) (lf 1564833) (lf 1564833)) (node (lf 1630403) (lf 107764958674982) (lf 1630403) (lf 1630403)) (node (lf 13577380161132323242032) (lf 909828284765110308) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 3359103))) (node (node (node (lf 13356032135) (lf 1135012670153392192) (lf 13356032135) (lf 13356032135)) (node (lf 15772115115) (lf 819750793317351470) (lf 15772115115) (lf 15772115115)) (node (lf 8929206034056095482002) (lf 15571083462) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9298289549712696230074) (lf 114361826246704) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10035244966473436872716) (lf 819734303461523472) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 33538930286629) (lf 1080981565829988404) (lf 33538930286629) (lf 33538930286629)) (node (lf 68725987057755) (lf 882806691430072332) (lf 68725987057755) (lf 68725987057755)) (node (lf 3408145) (lf 1098992670234017842) (lf 3408145) (lf 3408145))) (node (node (lf 466969) (lf 963870381587218456) (lf 466969) (lf 466969)) (node (lf 9224227824150619963546) (lf 990868890211549196) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16040911047) (lf 114362363838484) (lf 16040911047) (lf 16040911047)) (node (lf 3162451) (lf 990907380701823058) (lf 3162451) (lf 3162451))) (node (node (lf 6509830173) (lf 837755299040804892) (lf 6509830173) (lf 6509830173)) (node (lf 50033081278475) (lf 105015708942384) (lf 50033081278475) (lf 50033081278475)) (node (lf 16577896691) (lf 134153572876324) (lf 16577896691) (lf 16577896691)) (lf 927831143100301328))) (node (node (node (lf 10403029131) (lf 783705503086870544) (lf 10403029131) (lf 10403029131)) (node (lf 91277957943850287122137102) (lf 837765194645454894) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 117112149942421) (lf 15571083472) (lf 117112149942421) (lf 117112149942421)) (node (lf 1153060609606975676) (lf 13288439856) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 12013707411) (lf 981863890047156240) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 8855301948771138011194) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16980353237) (lf 990906276626792460) (lf 16980353237) (lf 16980353237)) (node (lf 3195173) (lf 108864000065592) (lf 3195173) (lf 3195173))) (node (node (lf 51129237069837) (lf 113256140750872) (lf 51129237069837) (lf 51129237069837)) (node (lf 139101174472891) (lf 114359142178836) (lf 139101174472891) (lf 139101174472891)) (node (lf 7181262891) (lf 1099005862360285204) (lf 7181262891) (lf 7181262891)) (lf 3408225)) (node (node (lf 1368227) (lf 9298140883638609985564) (lf 1368227) (lf 1368227)) (node (lf 14832722061) (lf 134148203995184) (lf 14832722061) (lf 14832722061)) (node (lf 112434676543674628493180980) (lf 107763279986726) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 138549404860440)))) (node (node (node (node (lf 1106053) (lf 95661001654307) (lf 1106053) (lf 1106053)) (node (lf 6715398561535624495238) (lf 1080956277062271016) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 131405532684431) (lf 127558315638844) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577781943) (lf 990885382684278826) (lf 16577781943) (lf 16577781943))) (node (node (lf 9731940485) (lf 756683905725431824) (lf 9731940485) (lf 9731940485)) (node (lf 11216124826914795094032) (lf 1080959575597514798) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 9076798001593970114710) (lf 882786900220477452) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1958079) (lf 134148204101680) (lf 1958079) (lf 1958079))) (node (node (lf 83418980840616371454885892) (lf 864783491727163416) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 35737953542185) (lf 8043735292514105196622) (lf 35737953542185) (lf 35737953542185)) (node (lf 1925349) (lf 828743699055116308) (lf 1925349) (lf 1925349)) (node (lf 3424567) (lf 1098992670905106492) (lf 3424567) (lf 3424567))) (node (node (lf 121506572181645) (lf 7822176177757792567324) (lf 121506572181645) (lf 121506572181645)) (node (lf 96718788228421268288241696) (lf 122609640030244) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16175194347) (lf 134148203610148) (lf 16175194347) (lf 16175194347)) (lf 3228021))) (node (node (node (lf 2483200005) (lf 1080963977066709046) (lf 2483200005) (lf 2483200005)) (node (lf 127555698237606) (lf 9298023796645367906344) (lf 127555698237606) (lf 127555698237606)) (node (lf 102158438020456222074355730) (lf 15571083460) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8389615707) (lf 1098976173398310960) (lf 8389615707) (lf 8389615707))) (node (node (lf 11745239183) (lf 783705506442493968) (lf 11745239183) (lf 11745239183)) (node (lf 1089973376418857106) (lf 954868679756480564) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 121510733439131) (lf 846753699786522636) (lf 121510733439131) (lf 121510733439131)) (node (lf 3285391) (lf 127556503617586) (lf 3285391) (lf 3285391))) (node (node (lf 14429642899) (lf 1135002771930857496) (lf 14429642899) (lf 14429642899)) (node (lf 94905178124558541550665770) (lf 1135026961187078234) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 7852564517) (lf 6936804515414115024916) (lf 7852564517) (lf 7852564517)) (node (lf 3506497) (lf 120960239321180) (lf 3506497) (lf 3506497))) (node (node (lf 1564827) (lf 837755296490618908) (lf 1564827) (lf 1564827)) (node (lf 14295801989) (lf 1004418176765280294) (lf 14295801989) (lf 14295801989)) (node (lf 140753663541480) (lf 127555697311780) (lf 140753663541480) (lf 140753663541480)) (lf 3539327))) (node (node (node (lf 335889) (lf 1135020366734786638) (lf 335889) (lf 335889)) (node (lf 12617859212) (lf 963865983540690990) (lf 12617859212) (lf 12617859212)) (node (lf 5704933397) (lf 114362766057546) (lf 5704933397) (lf 5704933397)) (node (lf 68727329366077) (lf 1098981670956531760) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 114358941237388) (lf 7822284257551779889168) (lf 114358941237388) (lf 114358941237388)) (node (lf 64325255864357) (lf 1135026961187029044) (lf 64325255864357) (lf 64325255864357)) (node (lf 68725718605853) (lf 9002839847275296391180) (lf 68725718605853) (lf 68725718605853)) (node (lf 3277077) (lf 1098976173398786098) (lf 3277077) (lf 3277077))) (node (node (lf 6107389979) (lf 954865381221548056) (lf 6107389979) (lf 6107389979)) (node (lf 35738222026781) (lf 1098955282677751820) (lf 35738222026781) (lf 35738222026781)) (node (lf 15503777959) (lf 1098986071150985236) (lf 15503777959) (lf 15503777959)) (node (lf 3211609) (lf 127558114476124) (lf 3211609) (lf 3211609))) (node (node (lf 4362346513) (lf 7822284264148849655836) (lf 4362346513) (lf 4362346513)) (node (lf 12175328519691862294538) (lf 14966898736) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16577880275) (lf 114362765885476) (lf 16577880275) (lf 16577880275)) (lf 89619862126608))) (node (node (node (lf 13624369291) (lf 864770297587499024) (lf 13624369291) (lf 13624369291)) (node (lf 855780147877691534) (lf 7896071250339426730030) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134705007206549) (lf 127558315819090) (lf 134705007206549) (lf 134705007206549)) (node (lf 1153060609204125884) (lf 127556905418800) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 12013756563) (lf 9298239956233342550032) (lf 12013756563) (lf 12013756563)) (node (lf 135802102669479) (lf 963872581281824826) (lf 135802102669479) (lf 135802102669479)) (node (lf 794719) (lf 1044956069225005068) (lf 794719) (lf 794719)) (node (lf 3326245) (lf 990906279579582520) (lf 3326245) (lf 3326245))) (node (node (lf 51129237020685) (lf 1080980466318344216) (lf 51129237020685) (lf 51129237020685)) (node (lf 12953559197) (lf 81371108990996) (lf 12953559197) (lf 12953559197)) (node (lf 16846250155) (lf 107763279904804) (lf 16846250155) (lf 16846250155)) (lf 3539297)) (node (node (lf 10773348927599102173218) (lf 783718697629237288) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 14832672909) (lf 122608835510322) (lf 14832672909) (lf 14832672909)) (node (lf 139104664576213) (lf 91266713255974) (lf 139104664576213) (lf 139104664576213)) (lf 837759151358033948)))) (node (node (node (node (lf 1138823) (lf 1080959575597105187) (lf 1138823) (lf 1138823)) (node (lf 8486322024707295297670) (lf 7822239234749645635624) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8781650092566125265038) (lf 111063828348991) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16577798329) (lf 114362364018730) (lf 16577798329) (lf 16577798329))) (node (node (lf 1187981) (lf 7822176171160722800656) (lf 1187981) (lf 1187981)) (node (lf 32439150206995) (lf 864791188308672564) (lf 32439150206995) (lf 32439150206995)) (node (lf 794711) (lf 9002677717688710758412) (lf 794711) (lf 794711)) (node (lf 8658067521) (lf 936849889508655154) (lf 8658067521) (lf 8658067521))) (node (node (lf 85771907383428) (lf 92365419511832) (lf 85771907383428) (lf 85771907383428)) (node (lf 11511025036863824265240) (lf 8855401042256591503444) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1925351) (lf 114359141793812) (lf 1925351) (lf 1925351)) (node (lf 3277113) (lf 134153707749492) (lf 3277113) (lf 3277113))) (node (node (lf 8117288054694580748428) (lf 8855193845887406506012) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 141300197728441) (lf 15571083300) (lf 141300197728441) (lf 141300197728441)) (node (lf 16040943823) (lf 108863596937252) (lf 16040943823) (lf 16040943823)) (lf 3252619))) (node (node (node (lf 107762072780933) (lf 981886984287633466) (lf 107762072780933) (lf 107762072780933)) (node (lf 32438747488267) (lf 9298113868637915480104) (lf 32438747488267) (lf 32438747488267)) (node (lf 133605361361107) (lf 134153572876383) (lf 133605361361107) (lf 133605361361107)) (node (lf 16980599019) (lf 909828284765110320) (lf 16980599019) (lf 16980599019))) (node (node (lf 11745222791) (lf 864770297587728400) (lf 11745222791) (lf 11745222791)) (node (lf 31339638579221) (lf 1080969471201902644) (lf 31339638579221) (lf 31339638579221)) (node (lf 138003407855771) (lf 76973062094860) (lf 138003407855771) (lf 138003407855771)) (node (lf 3293449) (lf 127556637835314) (lf 3293449) (lf 3293449))) (node (node (lf 963870385950048390) (lf 116553870114840) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 103916399648923) (lf 105012756086796) (lf 103916399648923) (lf 103916399648923)) (node (lf 134155989721284) (lf 8117396136133673811988) (lf 134155989721284) (lf 134155989721284)) (node (lf 3244363) (lf 15570878572) (lf 3244363) (lf 3244363))) (node (node (lf 1826967) (lf 85768349843484) (lf 1826967) (lf 1826967)) (node (lf 118211393151111) (lf 122606687453222) (lf 118211393151111) (lf 118211393151111)) (node (lf 140753663492304) (lf 114361826246692) (lf 140753663492304) (lf 140753663492304)) (lf 10939531331))) (node (node (node (lf 1006739467) (lf 119857706958938) (lf 1006739467) (lf 1006739467)) (node (lf 1540236) (lf 1135002771930906670) (lf 1540236) (lf 1540236)) (node (lf 7852499029) (lf 127556905590858) (lf 7852499029) (lf 7852499029)) (node (lf 114852675792889672121417788) (lf 115461874925616) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1204243) (lf 9298023783451228373008) (lf 1204243) (lf 1204243)) (node (lf 64325524299797) (lf 7822284278442500816950) (lf 64325524299797) (lf 64325524299797)) (node (lf 68725718556701) (lf 107761535647756) (lf 68725718556701) (lf 68725718556701)) (node (lf 3490077) (lf 9002857885863061717048) (lf 3490077) (lf 3490077))) (node (node (lf 14698127515) (lf 927847081589604376) (lf 14698127515) (lf 14698127515)) (node (lf 68723570860061) (lf 105013292957716) (lf 68723570860061) (lf 68723570860061)) (node (lf 16175145189) (lf 9002920916466635718676) (lf 16175145189) (lf 16175145189)) (node (lf 3178845) (lf 134155989549172) (lf 3178845) (lf 3178845))) (node (node (lf 12953329821) (lf 9298023790048298139676) (lf 12953329821) (lf 12953329821)) (node (lf 15772377291) (lf 14966980656) (lf 15772377291) (lf 15772377291)) (node (lf 16309182643) (lf 13959528484) (lf 16309182643) (lf 16309182643)) (lf 95668450738200))) (node (node (node (lf 15944059559947) (lf 79171279847440) (lf 15944059559947) (lf 15944059559947)) (node (lf 8781505959233624260750) (lf 9298023799943902789678) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1098999269653364884) (lf 127558315901020) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2105591) (lf 120960238452784) (lf 2105591) (lf 2105591))) (node (node (lf 1220629) (lf 819740897712504856) (lf 1220629) (lf 1220629)) (node (lf 7010591510958326464662) (lf 9298239979323086733370) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827035) (lf 801722100888141844) (lf 1827035) (lf 1827035)) (node (lf 3195179) (lf 127555697737784) (lf 3195179) (lf 3195179))) (node (node (lf 85837127663781805736280084) (lf 1080981565829988376) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564735) (lf 122606686879780) (lf 1564735) (lf 1564735)) (node (lf 13429788193594314408036) (lf 91266713174052) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3178861)) (node (node (lf 1368103) (lf 7600842277067709333544) (lf 1368103) (lf 1368103)) (node (lf 120959836651660) (lf 1099000916571226162) (lf 120959836651660) (lf 120959836651660)) (node (lf 139104664461525) (lf 9002839861568947552294) (lf 139104664461525) (lf 139104664461525)) (lf 89620667432988)))) (node (node (node (node (lf 1335443) (lf 105564055535668) (lf 1335443) (lf 1335443)) (node (lf 3288670247) (lf 7822257249148155150376) (lf 3288670247) (lf 3288670247)) (node (lf 16174948497) (lf 13960249439) (lf 16174948497) (lf 16174948497)) (node (lf 17248886969) (lf 114360618680362) (lf 17248886969) (lf 17248886969))) (node (node (lf 1286285) (lf 8855193839290336739344) (lf 1286285) (lf 1286285)) (node (lf 92487031319405306755432466) (lf 1080963973643681844) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 6510256153) (lf 107761535057932) (lf 6510256153) (lf 6510256153)) (node (lf 2105597) (lf 882808893003497522) (lf 2105597) (lf 2105597))) (node (node (lf 954848892909928580) (lf 837765192095219736) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12416639145) (lf 9298140914424935563348) (lf 12416639145) (lf 12416639145)) (node (lf 1990891) (lf 1098959680723877908) (lf 1990891) (lf 1990891)) (node (lf 3506491) (lf 13960249452) (lf 3506491) (lf 3506491))) (node (node (lf 86441664369572614215221262) (lf 7084333436405832597532) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1153027620231119008) (lf 105014500917286) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040714415) (lf 1098976173398310948) (lf 16040714415) (lf 16040714415)) (lf 3219847))) (node (node (node (lf 11208351879) (lf 927847087293972544) (lf 11208351879) (lf 11208351879)) (node (lf 12550791339) (lf 9298140890235679752232) (lf 12550791339) (lf 12550791339)) (node (lf 8929206034056162730178) (lf 14966980806) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16846315707) (lf 127555697311792) (lf 16846315707) (lf 16846315707))) (node (node (lf 1187857) (lf 1080943082922737680) (lf 1187857) (lf 1187857)) (node (lf 64325524299827) (lf 116554675683380) (lf 64325524299827) (lf 64325524299827)) (node (lf 9224371956933029609626) (lf 936846588423585804) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3260685) (lf 945870282903142450) (lf 3260685) (lf 3260685))) (node (node (lf 204821) (lf 131948911951896) (lf 204821) (lf 204821)) (node (lf 138001260044443) (lf 107761535541260) (lf 138001260044443) (lf 138001260044443)) (node (lf 16040927463) (lf 936852086518677524) (lf 16040927463) (lf 16040927463)) (node (lf 3408207) (lf 1098992671844630602) (lf 3408207) (lf 3408207))) (node (node (lf 1318945) (lf 7822239228152575868956) (lf 1318945) (lf 1318945)) (node (lf 1035941177349128326) (lf 122608835444778) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7986896979) (lf 13289160740) (lf 7986896979) (lf 7986896979)) (lf 89619861766160))) (node (node (node (lf 2885804043) (lf 138549404860512) (lf 2885804043) (lf 2885804043)) (node (lf 61026184060967) (lf 7084387489496965791790) (lf 61026184060967) (lf 61026184060967)) (node (lf 121510330785989) (lf 115462680338514) (lf 121510330785989) (lf 121510330785989)) (node (lf 141304224719037) (lf 134153572876336) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 5570207763) (lf 8855391997673941401616) (lf 5570207763) (lf 5570207763)) (node (lf 31339772796967) (lf 963870382258569270) (lf 31339772796967) (lf 31339772796967)) (node (lf 139103053766869) (lf 127556637523980) (lf 139103053766869) (lf 139103053766869)) (node (lf 3473695) (lf 945863686236028984) (lf 3473695) (lf 3473695))) (node (node (lf 14698111115) (lf 105559559241752) (lf 14698111115) (lf 14698111115)) (node (lf 68723570810909) (lf 107764958527508) (lf 68723570810909) (lf 68723570810909)) (node (lf 1080992019110461608) (lf 1098992668220751892) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3293533) (lf 127558113656924) (lf 3293533) (lf 3293533))) (node (node (lf 303139) (lf 8855392004271011168284) (lf 303139) (lf 303139)) (node (lf 14832771275) (lf 15571083312) (lf 14832771275) (lf 14832771275)) (node (lf 13724936101522781798484) (lf 15570141220) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 117658683621400))) (node (node (node (lf 1206980094371930122) (lf 6420169578360718196752) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 35737416622097) (lf 954858784957300782) (lf 35737416622097) (lf 35737416622097)) (node (lf 1761367) (lf 15571083372) (lf 1761367) (lf 1761367)) (node (lf 2056439) (lf 990907372917112880) (lf 2056439) (lf 2056439))) (node (node (lf 29139004497941) (lf 981870486713761816) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076653868811560468630) (lf 8855392024062220468288) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 843877) (lf 108861583556628) (lf 843877) (lf 843877)) (node (lf 3506479) (lf 114362364166204) (lf 3506479) (lf 3506479))) (node (node (lf 103914386186389) (lf 131948912312344) (lf 103914386186389) (lf 103914386186389)) (node (lf 516143) (lf 105015708942372) (lf 516143) (lf 516143)) (node (lf 1639378441399517284) (lf 103358119936036) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3342701)) (node (node (lf 88859811120685952419553314) (lf 8855220874082240544808) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1504262754990153742) (lf 122608835559480) (lf 1504262754990153742) (lf 1504262754990153742)) (node (lf 13798700558169410289718) (lf 1098986072358944806) (lf 13798700558169410289718) (lf 13798700558169410289718)) (lf 92369915904040))))))
set_option maxRecDepth 524288 in
private def p28840 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dcc285419f8dc2067a36fc6df033d1b6e371819e8d631b6c0cf400d8d620032356c6ad00191aae355800c8dab071c27784fd0ece1e8c36a814b02ee1e8431886550eca1ea438c82c5066141a61ed906788020fe2196c37b06590cc61bd833086670dec19944ab89e212aa1ffc4f507fd0f2e1d083ca879f0e841e743c987420f22216c3a3085941161c19044824313dc090503b83d240ea819c383206540e61d59038a0cb07447ff4feb8bae3faa7d2c52d1f493efe1bd8fbe9f9713dc7e54f89870e3e22138c38704e109de1c38276883313ec20c44b989ee12e21edc3a907b53dc60f58f70882713ec209441189f6104220bc4fb082d0be61c282f885fb0e1417e42ff870a0bfa21fc3ab087d0d261c1834886870e0c1a1434187060d0210ac1e7042908460f38210842f079c10b42a983d60aa2156c1eb0559111e1d5844688830eac220420f83ce083a1e0c3a70781123e27c848e891b13e4246448b89f2122a17bc38505ed0bee1c282fa856307ac15842ab83d60aaa157c1eb055d092e0f4824a87870e9c1e143bf874e0efa1ddc3a707750ef61d383bc888b0eac222448789f2121a244c4f909110e6e1c0839a898313dc26044bd89ee12f225dc4f7097512fe27b84bea0ab0e9c82a5037875640da7cdc4f91f353ede0f58fb69f3f0e147cf458183ce1602831c53120bd1b3606e829d0d9a043a830c0e9023d1b7636e819e8da31d8c368810c8e1f1e6c387505f8b2a16ba82ec1550329416e0eb839ca0b340543c95057807e414c1095055808e153c1e15053816e02cc01050519a3239240b68cb4a09f113422d8d4888870eac221504d838a0d3c825c14b02ed412622a8f22a08f071c3b781770db31ccc36c50458c760d0a821c5910b1e149a820cd4f089e3c9281fc6770cfe1992221c5d7088540f63508666888703cc221503b875215c4293434587060d1281cc0e9088940de27b84f9087d40d62a685490d210a760f2829ca06718ec1a24fbb8d423eea818c3ab08851ade3b186b69f9b0e9c2a183be9eff079c2a282108dfb02941be85890d323f342d48f7f0df940be0528266868f0e0c1a3502d870618ec1a3502b82aa066213ac38704e90e661c081d7073140a613890278b3a1664293502583c6016c11e502387b6100c1fc5021827e343a80fc67f0cea18a280ec6930ca9406e1c185c90b9a0d2280cc0df005e0b6422a8f9d202f3e6408650158ec61b42809c5170a32191a808c50f0a22191a7bac54f1ee9403e0838176a01b1a8c335500b8d321624804c769200f1e1c3c285a8a00b16241bf8283014a0992801c6a30739400634b838e9fff13bc34c84fc9ffb07641ce4ffb8a5600a47d74e158a5638527fcc5bd08b60374086829d0d9b03543664ff79fb21a7c3484ff5874e13ec27c83c29fe7051c09f8d309fe3185c30f86908e0b04fc22d810c81ab1e7438240cf81aa06940674fef827e344a453c27d050e229a6e2cdc50a5e14b47954dc59b8a14ac6e34d6f844a087c6b74de79b0208746f34fed9e3e14ac7904feb81e6111a173c37d05cd3fa61d3804101760f0a7f3c49912e13f9627c8f79004205440de4fe38e4e3f863d486fc9fbf1d9c7eec7a30da93f6e7bf873c9fb318dc31a85269faf076405780d29fab361c10e8de89fa715a42d0421383ce084a7bac1e71ee90e7e1c086a7063a0e7a7e8c381073d12b60a684ac9f9f162413e85a89f9b16240fc8266882b13ec05d84149f9718f421b84bc9f9302bc0674fc389de074c7e184fd1f8f1cbc3b5c76d0ed53f161b886669f87074c1c94fc180623e0c0104fbf8c66053c1984fbd8706190c7ddc58f0d213ee627b83830c8a1a427dbc5d701e60ab27dac0af033b0764066419b833606840ce4fb38dce1ace3cf86b29f6316542d94faf83be0b540fa462b8062063408b46278c5619dc3134fad8d4219927d5c7790dd13ea6326857e9f4f193422e85e69f4b077c01681f49f47158c2bd4fa18aca15ea3bcc7970ef13e7e308813505f51cd639a879d0dc93e7629782d903e93e6e308813509153e6637586cf8f021b3a7cbc0811f2b1cd43ce86b89f27184c30c86909f2305bc0414f8f88363e362c985b29f1706940d182750d0e0bf27c4c59504e9048631c84bc82370484009811a8b03151411582ed008608522bec5810a0215f22dbcf83022d16c62d886790b6d3e1e2b1857e9f0b149c2d085c90d213e0e07280e3037910562cf841484e70e1c139466f89f6167c20c466d8cda19d43374f6f83d63dba7c0c4fb08293dfe3d487829efb1e7439a46f58f3a1bd2002c0050002159411d4e158c9e15fa3a5c5650ac63852357c6af0e951c2635787088e0f1cdc3cb87488de71bcc3cf87068def15fc39a879d0eed09be1c3826e8de31bcc3cf86f687671e7437843a5874a0eca7bdc7690d931e1c3644f79825e04cc0104f77826204b4010439d87020e727bac04704290e461bc83909ee3039c1564f6f81ce173415641f183be07c27b4c1e70a320a9410b42b385663da47b88dbd056a3a9a159cf6f05960acc1638d9e9ed73dac16582c71b1d3dce33e867502aa0d127b8c2b9059e364a7b4cf691edf3dbc15f82d51b213dbe6d982bb1d393db6140828b11493dae6be82d51c853da66d08e9105863b5a7b3c03f008606f27b2c031023d321e01380250052321a7b1c1d3071d) (ReplayFast.packedGroup 6 0x2dd22fec35b0ed904ae1a8812b0bfa0a5418182e70eda1c3439350238d36073c1459022891f14641df848ea26307a40f38270891f10f4247512f8d4a15742d750a18baa428232bc6310cad44b669a8ef105b236a2863c02120a6431a895c02f03d944a613982750486081c29343fd81520ff2893c6770d0e16ba7b1c4c70c5e1a540e3909506be3d8a892cfb303e5448e0b086450979448634f85f30c49447e0a58631066140b61b5902ca23b183c17f511b8d2a131c27e511986de0e72846c1d12119445e0ec91158642442a889c70f0e39444674582251bbd443e26a8a36a21b089c6c5510b8d4e3f426d7cdaf044a38fa7e0c06903d23f02884c4cf099a2c8a883c4971225441609a848e920b131c482510381e203b40de5101899e0f3a87fc1cb06b61a5c188838ea1fb0e0c0aa81bca15705541a34f699ed242aa87dc4e90136054401050f98b3e02ec20b50cd8256433287bc1871f0543d686a82b28e371c6c394500183a64002879c37321e3027c12b50ef82aa40ca876c14d099a403a7bdcf7b018d1c4609585fd033e1c4417350eb816e082c13a46df8dbe031a874c4310915439e0a5837b0386439c0618174a1cf1b4c06086b0a1bf437c0ad82a8a19f167c86750e584de438e0d982fea1bf3edc86f82aaa1c303fc0e08176a19343240bb50df8baa12f286ec7410ed140ae04f83692055436e274809f02a305440898196a1b30a547df50d7852a0cc2389c12b0e25435607382a8a1a704d42464f639ec61952389c4f306f617f414a82e70e261dd27c5c6951f154346829827487b30f64218867f09790ea61d583a90975433e05d8274a19b17f417343d9886212ec24583d91ef1432e00c8116a1870c6c7e886770cf2430a864c6d70e3d1b5626a86d4a18f090413950c580ea094a860c20304e209bc34390c0a187080c13a90c183660bf285fc54f008e0f0285ec1f9060a3792356c3650d593e9e05d8fa6a177003437d414981f6052285cc643048e0d1a85bc54b078142d67ee8178a16711c41d24ff983a63fe2858c0e7023942be3aa8766a1271b5c397508d814e031a384c6a11f611ab6849823f073a06840d2908c824b082c151802082470494091829d0e121ab2845c14b2115054e0a881530041422e1ab908aa15b025c12b500383b2400a855c2f105591b7e36486dea1531d5439f50a78cee19fc33550a58d861dfa851c6090d210ff62c683fca1431744348509f8d520e7211cc58d0471423e0aa908ea13b15bc125509b886212f433f848aa1330d7434b8390a12f070c84a858b86ae162a84ac4d50d2a13f2849c23f0cea19e41a381ad0db1424611f8250a0170a0c805508f847e423636c8681068d422e3188332a11314d41d2506d82ae41b204dc09b022a065a843c3c507f942167f086c4a107090c2b950819eee0bf283fc0a907fd1dc632284c0829305240bb45fb811e0214010458b8c62052c1bd84d50d2a071c27787650ece1c647ee879106660cc40bb81790cae19543d7805b0aca16f406e857b0eee1bd406a850b04760a742fd858b0ee141f61458ff88b0b0354285829d0bf616143b84fc38b0e3f0a83dc0a707fd41e613f80a520470e4481180c68f4b02bc36cc23f04e518ce36c87a4829f053c3198332a0ef092c1295075846a094a7c5cf8b09f941ce2a28212a0e3055c25f506f8b0e0ff2836c3d1097d41ae7d5857ea0af1e242d4504f82c2191425f40d1812e0342820c1c709f940be0e290298d360e42811c6cb0e5d40660578272a0031a741c845f78bee19927fcc69d07223f1e7e384fc9f87029c1fe478b8e621e2a7ddc4fd0ed61e227d4c59504e53e9e2cf82729f3b16341334f918c5e12aa7c5c6571ec71e443b34de783ae3f423b9c19f0ee535be2ca82708e431c843b748a781e6175c157411f801e006408f47af8caa14ac32b47ad8752408a3d5c38720511ea60f28ff88f4f079c82b47a3a09e410237ec2890df91e866b78de68e0b009c382479f80563e423cec52b1f4d1e6e2958fa886f30de47e147998c6e3eea3cbc37f205d1e1e14488a68edb0de4800476383be40623a1c6a90b6512b627884ac8e67069c7c54393805e3e7214dc1e5053507b60ef81ec84cb0de41c9423986fe09920f1c1e3047108f60f1823c8477078c11d44fd89de13f20ffc1e103fd08060f0820083fb07840fe426786fe099a1e6c3a107990cbe1bd832e83e7077c0f941ef83be07ba0fac1df03e90a860f282a0853f079414f442b86f23d8a1c7c379071d0e361bc838c87470e8c21544278746109a217c3a3085d10a61d1842887fb13d41fe46db8e661b6a398c7330e611c8639987208e271ccc38947018e661c020cfc76d033d1b5e3b686d68e4b1db43a146cb8eda1b2a377c7250ddd1b0e39286c2801b1d8c006475f8ec61d7a360c7630d811d363b1874c8f0b1e1c3c247418f0e1d02385c79b0e151e463d187a08eab1e8c3aa471b8f461c6a3b8c7a90ee11ac63d486b08ea71ea43a9473d8f521cf238cc7a90e311c363d4870c8f031e043c8475d8f021d723a8c7810ea11c8e3c087228e2f1e0438b475b8f2e1d6a39bc7970e6d1c0e3cb87028d7b1e5c35e474f8f3e1d3a38ac79f0e29142e3ce850a8e8f1e743a346738f5619ca3bac7af0ce51dce3d686728ee31e9c33945ff8f3217fa285c7710a151b8e3ba850a8dc3)) (q (ReplayFast.packedGroup 6 0x13f25adc6bd0d692d2e5a5826496b31a6480490649697401c396490597be2d644828b4a96b313e44ba8c6709ee25cc1f6809f18ee132447e490580ea06ec27c81a9019a030c43948ff81d2111a220c4f909ee1102409c5cb206d110607484408e470eac7f546f785b207ca379c9e10dc7131c4ed464b83ce08ba2e1c8ff120a24022e0c6a50c5116b62af85931fe11616284842c8a0f0cd417482a8879b1a9431086870b590e8e28c821486c7017403e4361866a0aba146c05d0ac60f32131c2e90429097617482ac847b184488241ff80ba158c37b83cc83271a7427e416982d211245c08be90d0a0e0c1c08beb167a2d7c01782c101ba064c17082e303fe098c61881f50dda40540878165047a44dc61a423d805e2fa45f580dd05822cf41268bbb03ea1bb480a810f021a070437487030dd61e0437280d50aca0d2c599868503c20ddc1c383810b7a0a7c2f3879d06520cac325823d02f22f2412e88130da6086c2c2828c83ff2fac5af82c1005e07fc0fa82638a5a30c20ffcc0917d62d7c06e82c1005e112437286ed0dd61d1c80a8781021e04340b88c2703fe30d4297914883ff03742248461184217141d141938d0a312c06e82c1005e0d8461a8193181207b406e84490dca1bb406a9015053a043c2e28171184211846134193805e0b0406e868504c607fa0b4cb81032605a21b0c52f0b7a07cc14e829b81aa1b920ffc29b0dca07cc28184ff053a1bcc0ff429b876603542834263849a2d6a0c9cb3d17d22fac5af82c1070e064c526824d17762d64342419396be116c22c8c350326309a130c6b10e4d08f614e829f05be0ca40bc90930ed9064e1c18381032607ee331837482d3302412b8b8116be2fa45f582bb0d0a0e0c1c3816917760c9c5ac8a4882d3037401782bb22b62e1460c8c310ac2143c28f83a10a5a07d437286ef01aa07ec324816883f71a140f083870bf230d42de864f0dc60a740fd8a5682d300bc15d8b330a5a07d437286eb0dd21bd406a87230ef205a45dd9165170905a606e868506ee0c9c2b281e3047a0a7c1b08363053615e4131826100c217042e1869b02d20b843b9425f8f021dea12ec68506ee097412f8772a2cb15842bf5153895210b21d1c49b0745141e0ff8507053931161d9820097d32e041498be90a5e4592608c01d05512fa65e6907505261a146108b5f005e30445f48c4503e6312e10d8bc8988b16ec22a914a98230b648b24be9852645925e6c383070a43525c2c383070e458a5adcbbb16b3096c5e4479b8aca1e6a5a0c05d09520f3a2bdcfab0af51a165a0868522a631125a8c283051624825a0c68522a62e145e68685070a0e1c7bf821904562d445ac8b4103d92d668b58b5916b60b045f44b59859a2d625fec5cb20612d063428bcd0dda2ff41c283871efe2d442a28217007208648a98c110d6e30ec0a383eb1682014a5fec385070e3dfc115915317f92f3633e868b070a1a141c38f7f04562f342ed8624979b0e1434283870a8a085c5e69153189600640078bf988e204725e6c685070a0e1c2a282170032003c7bf821904562e045fc8bc9186a00a47b78beb056a07b437686c1022e05945e6809f16792f360618bcd00fd2d6615a916b16b12f3602d805d1776456c60c4b41979a030c5a0517385160a0c53651718f02179289fd13f140545be28c8210a2db003c00c811ca2d70e0c1c2838722d30aac154851922cf006410b516587060e1461a8ba117d5458e034824aa2c3064c128515f80b601f28aec517042d456e1c1838722b315c4038824aa2af44e43ce45678ace0f325a8c029004e2d428aac52f058607ca7d9cfb303e1454e1c2838722a3153c0238216a29f0174899514780c6159c1e7514580ba0202899c6ed0d8202022f0c6eb0f02178283ac383070a416607985d705612ee603a9074976b07b45d6cb5500f92dd608690590bc91a163428b74974b2adc13f8a54974317341554aad869e2ab23b1c01d02391a163b18ba10d0a0ad41618ba5177218745da4b558d7a1ba2386c03517591a16342870d176a00a43b18ba104322d5430e8bb90a5e16f48a581f2974f14cc1d24b55974e1a143868bb5005208645aa86ed03d92d562248533202a2e7c5aa91450e0a44ca4d7c9b1135e0d444dd513b805e04347cc81f2a167150c1e04a478b8a03841d14685974a291c8598685174d2ec62348bab81d20472342c5310d0a0e9401a814716aa24dc5d5845907d22ec2342c685035e11c42f9846b08ca2d545d884bd028244d649e893b098e2502859c22f0e192eb629a90b2948f19f434586248ec71c3410c8383070a0aac7db90d50b9a2eb45aa8bb908aa0b64017852f03e61bac3c091468e1b0e0c1c2838122762dd45238ba105563edc86a870d0b9a2eb45aa8a9714062ee43b18315226945360fa914b8bca44e63c086ea948f2dd41c2838122720e1489d8381152e280c1c38a46973f00d41d24a47973e291a89dc38507020c8c89d51498b7a17928a3c383070a0aac2dc85cd0bca2ee28a2c383070a035c06e82a9174144ee89d8381227e2e928a1c5cb2071450624e8a08a27f44fc184830d126944fe484830b140d44f61c28381064544ee5ba870d17420e141c09139856a44d289bc5f306e944d61918ba4973f09e45cf470d87060e1438651338c3a2ee2386c2ab21aa17345aa8bb905b2) (ReplayFast.packedGroup 6 0xbe2864d09906ae052c86451818b36460221bc437234d48a61019227863e08b2912c5ed0c49488e10182308757122c2438133077d0e9e1d583a7090d430e0f583ab0bae149a399c31b2186080c3995221808a0bfa90fc52d03e148760f481e7236d486e7bc848ca433139c8be5217845236ba05ec0bd0379485627184bea3f312348fc8486a427040c4c752118946128453f520f820604044cd46338c5e05340bbc6550c6605da906c1271429482e1e283fca413375410d8e029aeb087c1128d74a40f128c4905205803a006405e520389462272900c13505fd47fe48384a313f947f61128d0293bf47f44ef89b8a3fb03fc0808ac093bf040c4ef5047a08e13f26cbc2251b2d463e4d68101153137868c78d979b2e47f46f04d519aa2376468082c51b3147f616282d91b3947ee0ea87e0a3f304bc22251f7897e12e40ad9030a3eb08946ea4fc78d3a3f1c2154d97a31e340a389c6930e25349e6938d96a24b44940294b1789322c5a048c0911eed47ce34386790c5147c60b08159088947be09a82fc988b311437240058eee1dfc37a86ef000a07c28e5c0ef239547b60e2835d0ed947ae3aa8728a3d3440c22251e7921e47962518a2aa2bf00b45aa915ea3c700b40008b5596aa07c28f0cecb0582359239ac735079d05ee26a906d1fbe05ea36ac6950da9477e82a8fe904dd47761df80b704dd46c68e680472361476e0218214a3b314c43124dcd875a14da6cbcdcd19fe0b146cb51d7914e0bfa8eac96f09462c828e9c4e30cc9474652084a31231473e0b08348a39b011c10951c38086470a8e5c337055d472656884a3127d1c4e3188712a38f0fac06951c59bb20ae46cc46f18cf21a1c31242018de208028e1c2ed0429470634386790c4146fe0c6811aa37b06cc06651bb83b23f42041d103088d01fe36083628003020c000807ea373075404a80cca36f02bc13751b584d616828d9c1a1035a03328d8c59f2339043e203919c8103043c0058080a26f0754066426385d244dc1314fb380523eca863d131218d44a681391288e2313cc388412583d604923d6c5690f593e5e2958f969ed3010c7b45079839e41e236ac3550da91ea616287a89ef707447bd5179899245e28d7c02d03e145ae017916aa2a7114c8a9510989924422847c369211d026e274809a8bef139c2fb507d83a241f28ccc6a91fa1447e0989198a1330d5c88f5095838a4262836c1c721290e4e272906c83bf077c1c9442b8d3a10aa8a1c469228546b670e825b1c0546ae02d85650475104e1ea80b50825434e30890d2a35314fc2a08690a233075c88c50dd89fa43741ff51a782ae12f28d2c6870d02176482151a3808a0ef28d0c1ab0346065a247c019025e123a8cfc56907b546762a383bea33701040de519984120bf2886c2292219465e24e84a310e1465624e84a312c9464e8c98b23094226028c9c49d094625c28c8c1d5015a06f26a8cd5105820b647634d519abe0b0c6944d279a4e0b0c1608d509a4f349c16c8eb8a31f463c76682d91a55463e16182c11acd3c5e78b82c31d5145068a08a0c9f6708747d98052a31b0874342518ba1420aba3f0c4fb016206f23efc7df0fc2149a8c4c75b0e91461e8c39189155e03fc4ac5189820e040449a518791f226c408189cea30b0d341a789b685b70a5416d507b8b0e1cbc392907aa30735646e982d91ea5400e1b89002a303165c2934f7b850602947bd906486f31a741bc517f814e161c1ff517d8cf21a04332517b8d3e1882068c41d016207640685179829a071c0bc517785b20b145be515381be454a8bac5cd04b91bce37989dca2d70b340f94585895216145a0502d847e40b2637c4f909f631ba8b2c00f07493e667cc810ca2b711542f2513780320ab2882d13903e540de55f8abb89322aea086c02f0219402617482aa9feb064408d4feb813e3d927cbc64d0bbd32062dd85e498ff039c08b4c7787d230fa637cb7720aa2e1a623c013074923fe27c84f711fd30be5d9905518852db62e6893b81ce0aba1b0c5cd06c124166178c4712762414238813f16d9311e49d8c2f0a6a311c09f890498cf3e5c1e74c598ac612a41e44c47973e2db261ac4670881308627b89e1163e13245914c0f89ee13ec5f9c0710ae20f6a5cbc5cd055d25f624b893c920b241463383e9185d24ee33d86890c4124164be893b1302125c482497d98ee13dc49d85c3035206c44be8b85813e065a4becc7709ee25f45c284c709a225ac2388c2e970b31dc5c284f71276170c0c6897d12f6132c4b684711fd60fda5c2cc77181e194c63f497d98ee32044be864d18fd25f66108b6d18ee13dc49d85c3170a320427d897d130213144b88113172e0b0c5f9900718de12a462c8c35055e146428f83db002e3fd46234c3598ee24ec27b85c306d231dc49d8b851902303c16a8b96984331dc49d8c81170a0b645cb4b8589ee44d249dcb9718420dcc61a8b6d18ee13dc5c28c8105b224f449d84c911e92e1661a8b6d18ee2e141608bf3200e31bc22985f317bf13dc5ef500789f213dc3914feb988e312e27c84f709f60eec1de8517002e0f6a61acc3502361a0c33d85f30cc930d61b98c218d0619ec33545c38b8630844bd84d512f9308626484cf13012f7e4b5896d099223ea5c2cc7709ee24f449d84c7098a25042f98936847302a411c4b5fa012))) (q (q (ReplayFast.packedGroup 6 0x4cae028804f10d14ca6306848ca64f33f41628d94a64b4284155514d8a5e4532991c017016608547c445cf8ba6173c34853219f9a150c92c80471f114c7e2a28214a63b17242e38690a637044c08a9052865f1c6c19753198d4a3ec27cec0a91f391e5e2c681f90f2d4c5e30186010a4d4c563028620a6270d8c7ca828ca59b0a2c96653118d4e46ea683c1f91a0d4ae634f86648907120c02283c0945b181424649ff80662e9a44fc50d0a220eac8fc844500320efa446c88d13fe227c13f8a2ca2e745cc95c52a1877649f45d2c54b0d2127d65d292a0911b27d41458281111927d64fa828311294c3e85f82750b3e49f213bc1e704ed1e2e0e7878aa61b0d541ad8ae0a617073c1c8507b839e1a6c83d8390a47b147491e53098a324962020c3c100823e02983c3730cd94c161b78ffca6071a0433a85aea603139c33651d7826a434c7cd85ad23ad4bfe04f819aa5fb1a0433a85b28aa7155c2a88fd88223154c2ac8fd882170444001810aa5f7150c2af52f9844a487a4cbc985132e0a044c652f782de05cc68852f5931a28bc1ab8a1c93db0d444f652d38d321a54586522f947a47be52184cf13293eee7dd92d29ed303ac7b451b58ad646d28e6c609245d41fe2c6907e891f182424744378c7a10da877c61123dd16b62a791cc86db0db487743d989f616b21d4c3a907b1048e0938122a36315248d852f38a7e14cc2af44af895e058a978c3ef04ad48269048e7895bf2b7c59044b5835612f2037c06f096a058a977c279050e2a02510c14d02962882976c0af0199381e6ed821d1c0d4b562a4821095bf2b7c4b78b17892225da56fc49f162d04a6093812915bd3eee96a8279050e2a3a6f6c6991f76169a6bacd751bd94b4e9698a2aa5d724644878281120d4b2e24a8a38a36b15248da4d77a59635dc6d852cb9aee08746fa4d77844e08846bb4f5b8a8e101c2d0478ba0521e2c965456780c6159a6b0c44f08b23d6a653c45b08ae11346b04ca3994608746534df7844e08746fb52e993f2289c1408a3490ab1f9442a849910b9201e3ea880709322022973c52f1d1d4b962a48212a5c736042978e5ea5c33b9422a8edea5bf16f42f352dd9cbe116c6894ded9b1608746f652db8f024b662dd85e69bf736ec10e8dfaa5af09f449052d5961209f453952d394820a044fe4fb380763eca5afc69916bd4b462058fd2a5934674967801908894aae2eb92aaa4e34b249409270a59f1a1c2a383ab24f94b3634d8264a5971a6c2d340918f1640a2043c08701214b2694081cb038a2402963c0f308f14b1611f815506d20d1a961c62f029a133c255472181d21762385d06d0e42422a16dc70b05b54a960618ccea5231a3c346856b04964a4403581bc95272a4c14592a489bf137c332520b8e4a482a960c37104ad48c60939230849f07a41274261824e098211ec8a704794ad61ad92b4a57f2d442518a869107220c44283571191275e1a9835513ad220e1a8835d11054af61698d5ea2e745cc95e8afe95274a9413f8a92a57b09fc54052bb838203fc86452b9919e237c14088a8a56f29dc525835514bd3a466978e9105823682537ca6f11ad40361b8900ca56b0d5457352b381ce48b2958c28110fd4abe07392ad813e48b2955c0f308894aa61ba8250a54f0a0c4cf52a5961a0a0c53b50dd8d2a4372951c7d105021f12950d2a111452e965d2828b0506292a950c8bf050222da537c8b3050223ba455ca6f254e22aa543ca87254129be537828304fe2c12543d2a305164a92537ca6f05162a1a950d2a111d54a9e468828111c94a8e584827f151d2d469518b5110de0a0443352a5850629ca951c96110f209fc49652a1915e0a04469529f84a20e7403481a125094a760748472a537229c5b68474a31f490c8c752999fa2068c17e529784a6005c93f50c9852a432290fc02d243d49d614a84d524e94a561228072a5271a6c1c7529180da49fa947cec705763762946cdb71d420b0c787528b8a8e0f0a944c28115214a1e2e682aca4c7498c55b8ae706a62752942c681049a0d1493f5283886a122a940c1d3038e073447c527f8ad6092a933d26713a549f62a383baa37b068c8de4049815a04c4024527b961a27541ab8ae6a4f324d447c835f12c549de4bf895f050224aa90dc3a72435272e1a6835906b6272a93ac0ff219149ce129825706d2092a938c95f0382274a925c5cd249549be0f48252a4db16842b58252a4d7025c067526984aa0d14125441f812e107a0bdc1c702f5499e4f48281134d49964cd835d14ad498e93189b9069e2aaa931c359069a272292fd25f050249861ac835b1355497e1ac835b13d9494e34786810d1a19e4929525d95a21eb61408a5280cf1eb41fb406580ce01940de525b81de0cdc154525980820efa92bc0130551495614a90cca4a740d410b52519202041c49e524f88e649360748116a497430c23c5249835a0d22923c1e903d621048e7883089c30584270524589ba448a921c0ff020626fa920c1011411138626e8fca886f138421b50e583d2079c0f590e4a1db0d648764d71844a35c291fc53f0abd48f600d83bea477079c11652398872176291bc5190a3e168291ac2fb05f204c410945ef8bde4862919c13505fe430c245441f883e033a918c35321cd48be219848a82ef135c0bb522d8062045a915c1e703d6) (ReplayFast.packedGroup 6 0xfda82ec9fd04fe28aa520c36920b91ff63fe8a40a52b057494a53a3838e132482353a18946246a7c5c4d5038e3e2a9cfc4a31f754c9e2b7833b049512ce259847a86ef4c9c1bb539da73a281a50ac311060e28529ceca0f050227ba1d4c4dd07511ff644e828313f902f640287bd04fe1ff2032c065017948ce503888f04fe27ba586c9070506219253aca7507391846308923295ff2c3457f538fa71e0a24143886ea737172c2fc4aff956e2bfc45f4b0d961a22dc1448a06961b0a1c145888e91df23bc1428b0ca7330a1c4675397850a2c229c8c9df1206041c49f527ba722246257bc607224127b634f8628939349ec4f689c906ba2bda4f6c34f13d9222e445827f13514e56900938581e63e6a4a5c94b270a0c2c1838ab6a727127c594539190f20a144b0538f90ca243c1458918a71b04bc68152838c0a4a0a9c5c5eb0be2149a1ccc36f07314e261b28b6c8eeb1a9c3ba538792c60d544a65385927e0c0c4b04aff850a283a51acf7504e9237e46f8aff14694e0e69e845b1e052bfe1428afea7030a241458a2695d30d7c574537f825e122a56dc68104e12a7e76f844d1dc9252e54f894b06222b6a977cd4f08ae352a889c54b0c0a0f0a6cec4e708f9340e302848a94db4bbc536827d15fd22a6454827b04f2233a454ca6d050a22a246acd03057a3672458c51f22251e1e3c388d5116129d60d2827491ab09ec13c88d4916322c41428a7492b3095c034825082732f0c4ac40d982720364086537d914e3e7a9bdc59325154de60578274895718bc0a684aaa6ef071c26484fca6eb4da498a5373894624d2900c61124014dc671782c11a3d0dde1bb8dc6a6df091c3218348a227090c3d550cd86aa0a5486c91132199078e0f19054a6cb100499652f78aae4c5a753c2151efe00fc139410988020efa004c0090211348e16182d505b2348a696cd2d05820b4c7534d2d9a860aec69652d9840609d2922c34f205d42be0a5835702f108f611e8f9e8957071c2648fff215e12aa8f4c50f0a3e17e2862c28b1171421e84388a1051628ba843c2870512235a4e0c471023526be4d789cb13ae27020ccc09f03311c6e39787250b0e029c84380a70e5e1b2c063807507e90cb638d832ca14713e48514faf87da095a5c0c36f170137962189244995f428415845ff801a17fa63dc1d726c92dd62dd80df16e9318e7c1811c98ab14bc7d74c4386da0d1431f85f8985f1a1410f8b7a978730bc4888bc31863013c4384c2f92da1a9c1908c2f073519c63388330985f2eec47d837106ca25c449b86d5129d309e1eb91f698131aa41cd4beb86e24ce25f4d32d21a52f6e1628d8e97872f0c11a8bc9812e094a5e1cbc3200625c25e1cbbb11f61a9c7fe8365129e1c2c4b64bbb8d4e44625d9c50d0a3217e25c0c09304ad2cf605d85cf23d12cce1138de48eeb0c7430386288deb4b84698429d8a2e147c15792348537038414d829c8b4b09e45d945798aba16c229dc5550ab6149a1bbd3271d660b046a7427783d209da0f1cf9b1ee905a686985ad21dd018630382fa80bf410c2d7400597921a1410f803b184e2fa45f58b3d186230245dd856517862ccc1c18377070e0e045c0816904a214b40028029031a2f6c0f88c4506ea018402f86e50a7a14ec32486f5076615e40f181fd0b4a0cac17082950eea266c52581c50db5309e60490c49833030c03e4c099792302459e80c318322f24342821b17013076296857b243d30666048b3d070e0e0c8ac8c1918622e0490f802d00ff01fc3764c0997921a145c0821b049a30245f48beb057630c429681ef0dd21de41c3838322b230642b1857f0ca630741f68c2698570074008811697b72eec3428bc3043608025e1c68504b62eea5d9c30903f237925c9d2f7191605c4657423b972608ec61583eb18c52d2627c84fb02bd08ee5a48bdb18860894617802d09f213ec82a8bb318f631546078bc304b608ea63dc05d018600b403e86c10dda4be463d4c2f89f213ec01d8c2ea20b14bc88292d889ff17cc8bd442d8b7610b211dc05b04034dbc28084ff040208ea9b7c1f1188a1b9428286f50475311662281f08e3b1aa42d742db85b61c729b6c5ad01764cb21b3c36720654dae3028486a6d317d42f68526a6cf0e1c2ce869082bf150c1dd415b82be056a9b2c36f213d4d8e07f8abea02f44ac01780dd202d4d862e485cb234d4d7e0b0864506890e4e3228392a6bb14d41d280150a4d171e98e85cb0b8e06d4245415b82b6008221cc4390c120eaa9adc60507554d661e88f80a127424c1c7477182c21dc29abc63d0c82149a9aac5931f014d4e0588416a6a315043048526a69f1a842d9534d806a119c1d2534b80660e929a4c1ab09154d1e12c91508eaf0f243ab9188a68b1a9498a5343881a49629a0c1ff0bba3e9299fc18d25654cf627a84f12679462627884ef267d109e27884f30b76109a26cc4f109e616ec22884d92312109a26cc4f109de193422884d8a67f193426c43c989ea13c42b183c8a67b01741e5533b82de136a214c4f109e6037c214530787961d5e7be8756853b171414e44eb89d64c1a99cc6a307354cde00c820905510f3e2b183cea66b13541ae907c9f8f074c7e353338bd617c48c05331870a181c348532d808e4cb2997c5570aa2149a7b3cf67042d4c9e99382d905863492996c54f077d)) (q (ReplayFast.packedGroup 6 0x188a9edc03501d2119c08e53cf8b96119481853bf8a8a079c29886191f264c749c5c56f0a4d2e962a38ba4874f0e9c9c553bb874e4eea868c3a721a14bde1d392f691630e9c4585375874e4dd229dc3a70a754da61d39368a6bb0e9c9ae5357874e4d5a9a8c3a726a1017e1d3805e82b70e9c0ad531b874e4c6a0a9c3a702a504461d381108aa70e9c2a95317874e4c5a840c3a721014cce1d39332a65f0e9c9974087874e021a8c0c3a7230146961d391a4a18f0e9c8635129874e44a287dc3a721f53f061d38fc0a04f0e9c8134125874e04922fdc3a70bf51e9e1d387a6a0870e9c82147ab874e1eaa7fbc3a71fed3f961d38fe49fb30e9c7ec4f85874e3e127bbc3a71eed3de61d38f7880430e9c0104527874e149a969c35521b1475e30391d685cf1cac393870f0e320b9a966c3a71f2615bc9b452a38c9a15f2942c26b04a52f6e5ed8d7aa4971874924c1e71ae9491e338881506e61fba90ac02f241316f49ed51df86d2045a8c6c5dd09a219522dac6810b6943b60d793ce8c671444319507b851641ea788c6971e213c8e22b8f228a27162428949cb8712272a15ec34b057910e628c84388b8f13e42e344df8c72137a3cbc27b0f2d01a60349284a1cb1a9c9df4c2fa31a30ba829c639242931560168c54a08f1aa47d84fe3839e4b32750c69d25a5384e1d382590256414a706c1c7208d18ce28c924a83cb133c319412383ca048a6b0c45b1ac1275e1a689d690af0714876482f9f4e477a415c7151ad608846be47ff82561ffc13f828310891ffe951812a8feb02c47c047d7803e005408b47c9a0023f8c1334773871a0c049e6437d9062052c3f8436d86da0df43fa471b899e4382388c62d0c5e18c4923437d898e1fda1b6c4d5099e215a171c1eb03ce0b8a194c32127950c9e0a5817685c70c749e642e18a2a14742af412b8fae079c0f491b7025509de1378679034a3f42127c09f24dd04ae3eb827702564fa4210412b865248243eb82e303d6079c0f4921d226235bc13787bd0d0e160c34087d1014206b40d281b321ca0d2488a86990f8a074c3e187c109de093c170836d0fa61efc09583031f8e131c268832686db074c1be83730f7e1eec181829502963f1c38884d309921f2c193c7c921d21f32170c37d03d6079c0f48ea11c260b846fc424f8696093c9f242e385c60ca490487d703d6079c0f4913104de19e434081ad034a0d241938803100a0e743ff911906e21fa436a880c864f1f5c19482e3064e0cae25187dc864f07a40f3826f034a4452171c32903a213bc3eb827703ce07a41b6832b05160c9c7fc90010e3644c413786870b06028487282e310550c9e3eb832906da0cac14581eb03d2389c1938e0c865707a43b993e90656029c89886870b064394417924906161f92924c42b07ff1cbc39283fe86db1f5c194836d03d6079c0f491311ade09bc340924910751dce13b81e703d235bc426436d83a209dc0f5828b0ee63fe4800871b10664e0442484c9098e1fcc1b6884e8e37130c145871a8ee707a4195c34b04a10ca63eb82771096482440493e910ba161c27a81eb03ce07a490e913104de1f3c3438681014206b40d290e5069220b441c82e3222a210a171c37d03d6079c0f4828b0d36073c7138e0d1bd20b86194832b05c20b8c3b953e983ce07a46b752098fae079c0f48d6f0a2a147410c81e70abe48229f3cd991b520adc68053e58f8a1f0c1a787baa08b13547fc4f1186a24c2a13bc0bb0b3e09da751cfdd0e520e326dccf111b720b0c751481583d607a41b590448faf205425187d6849f027c12753e380ea49ba9f0c3710ce307a412842e78ce20b9a9c0c16127014f7e0e9858716954f761d3863f0c864cba9edc2c322993c8e2268f22a733115c2258f24a0a3133426b84d3165d2e4e5c99050a71f0d5c55c538183d607a43228348911b07140e187c482571f043e287bf0fa61f0c09587ca8f0f1e1c44649e1a7020d6c1ac89e0a7032b0c1ae89b291bf237c9c09399112d2d2e34d8b4aa4f74e3c93d53d9874e17b42fa9128a7af0c845f5422f8642157411753d58d4a417a599c6a50aba417a38ac21d16651b9e38a86e6a5b3181c17e504b83aa024c9764853815e4b623f1c35720951f7e2278f228a470a1c1bc45218896352228dc25704a60d9412545138d360a042d443a78a261f8c1d34513892e0e9e1d388530a46144c290851b09461f7a3f1c49b0fc54f4e3038624a7a318bc34b8654a79f06c434853cd8c0e0be296dd2db0ef510be27984f1085d2ab63538ffc93972ab44e5457b805214b42bd81f0a7971a9c1cd53c988de0fda9e3c67f0cea18929e2c6231a5b19fc3334d239a4634b29e1c1d722294f0603a90aea15337746cd82b91b5942367148e8905863622837c1a51f51162e83686d50b1512b683790a909590e9e30283a682ef041c2ee81768caf0d5c32b5085a11a421411c466f817619ba090cb97114e03bc09053bf863a0e6a9dec31d0c0e0bec0d1839ea777143428c855100bd4ee62e9843ea76f3dd48674aad86ba26ba4e5c9af13962ab2833d06707ed4ed620d932ca7673bc46ec82c71e1d0cbe318832ea763371c77282cd1a9d4ebe1458a2a857b0af416a8d2c857b0af468282bf19ed0af615e82d71b3d4eb650684a312114eae867919d04e94ea61ba8256a74f173c22253a5a2b2) (ReplayFast.packedGroup 6 0x7763028624817b053438d403d83ba1f4405e812b03d6079c3dc803d279a1f0418382670ffe09f411b87bc807b07743dc87d1017a04ac0f581e706561ef413e803d03f21f0490087cb09321f3a195c30103ba1ee409587d10b120c843ff87c505cb072c5a542e39c4e39f41618d86852f326465582c3197100f60f581e7007907760ee87ff0256079c14b804d0fca1f543ee8589045a073c1808b4a852f012c09587e50fba16240e7830f169507763388371046e14540f3851d0abe35d40ee426783d6031e7218d7d0586388205ec0bd018e099c338812b045e1ef413c87c505c60dbc1b293e10f821ee43dd87c30fa6070493a40bd818e099c338812b03a209ec11780bd05c60dbc1b293e110021f543f4880324ea2032133c12b0f9e09ec1178808849f1f542518808818f003406381758d4a3e3a063c22f018e093c40581750f79093e11785150a3a157c92440c7a7c208bc0f581e703ba492c9e680c70f82012c3ed41dd901a1ef440581dd02eb05d440241dd8ce20dbc1b2880903ba1fa211bc321247508be0f3823102f3187411641498d3216a207dc4cf23d5031e09581e7217900f66f18d6b058637c2006c671069604ac07d800d02920a0c0bc803d018d05e614186990b121cf43c185a8818f052407d80c722fe19c44278371107d052606386710fa605241b887c48293003409580fb0ce20d2c082c2810079031e07d800d025619c41a580c70f8e0414140883a820b1f1439b87bb020a1efc36a87c2818f003407d814903a21a6409580c7050616242d387890e4a37b426a917f02f1031e063812b09aa4f8c7bd41dd8daa200a063c12b05061624052869902f2415c2ba81d10ed61b2c392911b018e00947e1805d18cd05e633887f306de20fa0a4c12b01f60a0c0068671069600f6800801b8e5a1e14289400d825603ec338834b0f9e0294006803d10850036006867106de1fda006c7cf0ce205241b8812b01f60a0c006816503d6006c0f3851d02ea20c440f87d702f2343414a882924020f0c68a417981fe1f720bac12b014a19c41a5803c829303ec006884b10be04ac14188390f6e0a5a03ccd1f1a1a0b0c67a403da7c6408a006c0fb0ce20d2c006803d06ca2054423907b109d00f6338836b0fa5003600687bf001a19240b2867106ca1fac410400d81f61a4c09585a30ce20d2c1b287ff111a00343e387c527ea0e42006d3810ce20d2c00684cf108241ec424400d825602943499381064a162400687b3107e210438884f5095a0f1c8bf814d02560294338834b06fe077439f87450e823f743aa87010db619cc0a481791f22099c01e853d05ca01e42df84810bfd003609580a50d261624338834b03ba1e2c811930b0aea01dc03c872f0e4e1b5c3928fe102924014133803b204a1bec006917f0f6903ee338812b0976093c07d8175045e20e41b288151086217c13f87f8845f04ac052867103a208bc11b832b27c20d94419883d0b1a135486e432b83a204ac052883f106216349c088151082211c26490dc846f19c41a5812b04fe1a747fc900120f2130c26a84c909a61cbc03a8725046e20cc41e8837106a0ff4350863909be0f141fb8465097108de9c0881510b508be338834b02561fbc923938106ca1fec3f8836d04fe3fe20bac0fb049e1eec3e787c3020b4e043e684c9029a19c41a58365102a1f143e987bf0d3a3f1c7b182d1274503ee1278671069604ac11780fb0f761f1c3e7882510761f1207dc22f049e12ec09580a50656074407d93e124de01d406386c50d923f8439e8769020a41b483f884e820b0e2409587f30f621e5c17187ec81f70cac0e884ef025602941178325049e19c41a5837f03ba0e341be87f10f6620fc40f926f00ea031c36f90850d8a1b1c11b8fe10e7a3f747ce83fd02ea45e401e810501f61aaa1c6c12b0ce20d2c34e93e320f10cae117824f0ce20d2c0f581e710961fdc0e1832b1086208c1c6882d0ee64fd4095438d82560294338834b06060e3439786cb27c6031a195c7b727c2217c14bc82327c60a5a117c24f097604ac0f3884d04f609fc3d8832b101208bc42147b183ce1fc411787e88657213419593e10f621b5425187e68f63077441387b1212d0cae426812b04fe0caa426c24f097604ac0f387bb0f9e20943e282790f7a21162ae8230904b4f843df86d50fa51fe6338834b0256210c425869727ea4c2a39bc36f0ce112ee33887370ff212ec1b787fe897719c425d836f108912ee42e884d104a2184338834b025640047fc872f09861344263872510a221641fe8157078a12ec2188854904b0dcc33847378256217442686710696209439b886127c2211441dd3f520011cde338834b09aa3fe442283650e6d209633887ff06e20d944308737904a1b5441d42978296070c27a812b014a19c41a5837f03ba031c36f86c50d8e3f8438c873d1fba08e47ce909907fa42bc0ba8237007a0a5c26781050d571aac39b9146817b04ac12c827b01791fae09587eb104e207c13f909527eb1cbc9f9c72520fd4fc62c48b4aa7df14c42fc519b808a466a820c699208140d681a854512090b6e16d90d89b2736f41628d92a7db02e401043278c620c9a8f8c09901123de2819c6630b9647c481951eb829a3e448f591eca7d716b420a932c80ff030c014807f25f14fa624390d30c120ab29f2c6870cf2)))) (q (q (q (ReplayFast.packedGroup 6 0x1b8c15647e789362caa3f2c56d07b512de25b90ec8fbb38146fc86531c011f6e6eb8dd30ca636da3ecc4b10d891f5e9ab84be8fab14ac32692db25450cfe19f824a8fa70e0c9ee86828fa3413c1ba45a592be252448b85a5125514e602e85388f9f0b4c16a8d1e8f9b1f3416682b51a511f3669a82c11d2d1f2e64e8dad02de33e23e3c15d02b200823e2c593247d1f0e24d8a388f83009460c4485890a42da3dfc28514220a2c13f8ad51666295a3dec0b5015610823ddcd231b2633ea3dcd03b07e51ede1128e8c8f6b0cd445347b3808600fc0de47b181e6175c12e479da23a04b42234799891604bc08e47979a9635242288d4e8f2b01b40de43c787024ef438d86e32715034e06983c68f1f034c8cd478d81a64efa3c5c0d317491e2606992cc8f07034c992406581a601923b9c0d3274d1dc60698c628eab034c657474d81a64d9a3a2c0d32315173e06985ce8e83034c98e473f81a64a8239bc0d31ecd1c6e06993308e23034c8c8470181a646a2371c0d321411b8606990f68dbf034c87e46d781a63f02365c0d322051b2606987988d8f034c7f846c581a63fda355c0d31f251a460698fbc8d1b034c7c245b781a616da344c0d31f051a0e0698690837b034c0de467b838a0d3c849904c8ce707141ac8ea310ad020e06985cf010517fe4af849112b5179e2f385ff1466126451845ff893e4b2a2f3c9111226124448b45dfa62e18922d4c0d323360efa001c00b000601f22c2c35d1f8d15de24f8ac48acb168c2bf45399f4a00b45d6450b892e128c49c44f78a3214442af423b829a4e8a069c0d30476241427b8b4918ed13ee248893889f311b47fa44f78a16241225dc49712d10cae00790ca83c321ac181886e81a7034c0f0867b0d1218a20facf7d0e8e16120d8c029044e44120d4c32b09aa131c4da41998a860f0a069c68903c219ec27b8625033212ec5a480d30aa2157460a84710a7244845e7868d0cf606a40f08fd1098613e40d881f5100e149c2d983eb032e110612b8253048e0dd20ddc30715b1034e27b81bb0d1a09d433d81a903c23f4411684fb01a6110227dc1a9037613ec2108097019913de5a481e1033206ec34484f709f615dc2b2855d084244848dc85c3028e2ffa2bbc54503ee079c5a484bb03c2066433d86890abe168c31293690ac215da2d3c2250af515de0f08bff189231bc113857a897714c425d4565969230fa29cc1e1033219ec344922483c3159427c84fb03c241542d38c4d0a5e066422484f71892193429c877b0f02177c1d085bb17de1c8c620453989f213ec0f090550b4e3134624864d120a151411584bb0abe168c2b2852f0aee14e42b18c388977066426185110a6612ea2bfc5450abd15960f081f718dd0786482861d03c114f62638992885b00b48a641f5843e08945bb41e1920a13e427d81e102be31320f0c1f503c224140cc84490a5e142c5a48b63189230d43268c410b76177c3c6878f1efa1d1c3bc8539187212a41e7800b085914e6607879b177d142e27c84fb02be30521d0c52f05864b7a0fac90516922e1a0f0c1f516ee07845c58c4b170d07865ce853903c22e6428583a08a7316ec2de85a9171d142e27c84fb0a720eec5c343a1874215945ce852b0dc2142c3a6878d22a61e745c790070a7915962b185651716303c5bc41f583ea14b42978c8483eb24140fa8b49189907d607b8199098607d4211847683eb0b64017857f175e2edc8038ba30b7a07d43ce457f85b20664224857f04362f8c32685e905b200bc0fac7950dde07d22bfc19905b200bc22481f30dd61ba43c087790afe19348a485fe8aff066422485e70a1216f42bf85ff89f213dc5fa872318e516fe16a81ef0dd61ba43c087790bce142470a45a9a00e2df22c6c097084111063c38bd6884b025c0ce4199833224120dbc1b713b9066621281990236110430e813f028e2d72220c44103322f7a220c44b084a204c6128425102614d422c8b9f16d1109633d8683098619940cc8441084a3082220c4f720a2110426284cb13d5110627b905113ce13444f24425833213dc21286e313b9109627b84d5099e2c6a0dbc49713b106660cc84c3035206c45c2419983320dcc2208199036e16a4265858d084a2b4c1b789050b7e301422b861d18e916fe5858311130116a62c681b70332130c0d481b109ee027c1b78373032e2b2c58385a9062225ea2d4c4f715962cbc2ee84410896301463a85a78c3a24122c6c1b703321344262858d09f213dc1b98b268b1b12440dbc4f909ee06dc58d8497162506de0cc81b70b1a169c27c8fe71631169e1b981988b1b0dcc59141b783320d2c26184f9035206c42638b15013e40ac1b7819715d62afc57e858d219a2b740db84f909f641542208c41187e12a461c83dd182906de0db868905fe0a4c7df87190e4e43fc4b6458d862225b20ccc4c3035206c40cc442589f213dc5958b2f084a2c8a2bac8db09a223a229ed17717ee0b045ce44bb88fa23fc23944b386562b4a258c4e70be640fa256c59f09f60e1c59e4481896212ca1fed02721a10f1e1c086a90b9d0f1613f828513f90e462d690d2871b0b4409e8b7486fb4fa4097848886db3edc3b8432b936e133c565403d8e5a1e1434985890b510036006882309461f62006c03d0d4a00342c985b3007a106c006426785b2348211bc63923a5) (ReplayFast.packedGroup 6 0x34ee0fb8f6682ef0d7c0bb4b7588aa2dd2621c15518850a9e16982d51a7505660ac82a696c72d8c97750f79a62113c76f4d15883e003468a50cb9152432a3dcc51f0f71438e72f8d8105b2344a865d0cb144d437672f8e231b0248546894825904a44b2865c89704fe27e285ec3f307b6425e26e83f8a12b425484b835b06ba26da6cdc2d5057e366a85bd0b712be2ad41898a2aa16f42dc188830f122d42de49e83151419364617d922b1eed0bde6c881e705ed429612990a104953c962298f24a14708946d450a184a60cd412b5097956a0d7c4e9509593d62c2c1ac8ad2a10b2c041af89cea10348ac84050798b9e122a826c245069106ee0dd8a9d953a24f41818948953b0c2c1888a9c868f0dac12542a78ce20a9c1a340ef81de06f2824c363214a3e8a518c497146140d64788987062226324e3c9c7206a2ad41a98ae4a06b46141ac8aa8938f274c8c289c6a0570c841ba448f8552123c155502592be126c58149e39202126c4f15023920212844ee4ae9a4fe005c92942a7848e0a9c1a24aa3a71e2a8a4ebc9d715d13de67bc848a9a2b410c68a5007893a04e2802c6710aa6187481e4ff78d424eec2d7858f074e47027f8c06d049537ae6558deb043a36227f3cf2720921e5a7f0c09724dd3f0e4e592f49f834a4412946cb8d961dca7dec2251bb53eae993825295b31a942d94a778c0a27b2088c1110d05192e2ae864b0d422b6489393bb14ee1b241d34fa5a0861a0a306c60d0d053e762a986c69adb1a949dd481381ee204a38ac7151afa087c6b64f998d4219aa7c9cdcb1a9a0b4c77e4f918b2a4b5238ac2250e293e2619c82aa9a233dac71888471a213e0e340866a84431a141108f829f0b17348214f838d0a08745bf4f7b83ee08447b3c68520693d8e2d6854324420f021c8c39124013b5e98a84651a053a8e887898e80e706ac0398f769c0b110c3d14343868e05643f4834296672ccc0de4c738e2231ca700c499027125c64b5896d098e25c26fcc4d309a226626d7d10d1b5d37b66c08e5f0586388a6dec671074e199a4f3c02922491f2626289e6815302a43e4438d804e0e321fac035074a11b41fa4d93870a149c5aa86e324691cfe35286210d161cfa505ca0b092e283239fc6a50c424d1433f873e97d32fa490049139a220b6472748898a5a4b9a412c913104a0b3c6af41c9839222226c8cb5505f535ce0d9858104e935ae88389169a9301349014d29a1c63e22691c37707d635424f4c9e915a134865aa82fe9a2b15cc2934caf990a08b2655c225043e35ca64cca230c62290a5ced20f11e6041c48e463f869218fc5ce4c858a8a1cda63bc5cb26b531d6135822c98e702ac87d4c6f8c7e190c29d4c67a70a3e7a631d17d0d8931362a19328975b0e0c34186911759312e34581b50919310633f8c409893125c4ad4c418ae62d524f4c97f01fe27a261fc645239d2cce00b8b3298733e7c85f4c358b9e40c2612c3d51f0116d633a85b493bf277c9c8896e98434df47cd4c1d864208ca60cc31b046530563d9820e981f07540cb4b7da2ce0ab2065c65d16f9032606580c9037930168fb843e97ff19fc19c82fa97ef0e1c1388273007e2eda5fac03f04292fbe25884fe97c736cc6c882c519f12f7e86783be97b71a7c38d4bd7a62e18825e7c26905fd2efe2ca825902560e1c35293170d052ede81a8214975f0bbc341437d9f6e0df20ddcab50376257a5d6c63f0a4d1836851860d0a4d22d645b8869061622d22ffc5ff174b04e457c849915f917fe2ff849f092a2c0a2bac575098a131c4704ba38bb21b2c2198136973b190c2934b99870e1e2c7f44b8fa6ae48e25c5c69f046d2e1e5f984e307f12e16365903096fb19843414b7989ce0fda5bbc18b03b52da6770845d1dc92d8e22d84591e4d2d763c583be96ab183c305852682b74d5c0ad84be96930964095859d0b324da48e0456d8ada1a0a59ec6150c361a0a599c01d026d23fe370818702fe23fa595c9df27222f0a593d25904e91216022848495b319f434785ae958b3de48d14a77a7ca44ba4fecd3908b23bca4ecc1f70d0a06f47bb8736936b1a7c3334993842a054c7bb81bc8c4719fc33a8622922720946804905a19e108247fc137037923a676b82d91a5d236e1c3826b0a8a2232153c2a70a4d1fae3f58f0e911b4c5c362486b8d4629d2430c7410a4d217e174915090bb0b446de485ba06a085a42cc0e70041215e32686531c9d204e4098bda90ab14d4232939a90a3214442a8869020e218a42ac10102062202428c871117203fc443484f92fa2002426cb97055604b496c484b8d3e21267ec8664908f0b341688d8e90870b346c348418a3e0aaa41fcf99225520f60ad84bc90771a7c3124839811a0fd40388252906f091c2b94835a6ae12e2419c52d1cf520c633b86870b65020601590150d820202416c163037920a60758136904f145c1254825859a0b446ec4823a26607b2410c6530ca23d623dfc8c10f7e2ae240fc27b050a292a40ac8af04f2234a409c2d926e11bde297802f0ded20360f4857126d120267d581f0900f3eac95148058a5a14bc6b44803805a2d543fd4801956224e41858a9a8fff3de424447fb805a0d8a3fcc56318391fde9b485de8e6b158c39a47f38b1e16ca3f8c28704fa29da3f7d1a50b651fb67c492f304e91fae16c8d3e8fd3)) (q (ReplayFast.packedGroup 6 0x283450889870e1628120b4c2db0d4a16942d58169278e189438d86050f860c144be416985b616942d5841f001a184c3e987150f864eb4877894317d60e640b48b168b4b155c35288310c4a16943c4c7150f850b6e20f800d1ada0b6c2e3cb390b56171c3c44b398aae107c0068d6d0d4a4c6441885b31efe48d47c286248f131a9420f800d278e189438d92f7271608422e3c5ab03ee1a142ab841f001a35b435286130f1a1d0497787d30d8a3a9c997829d1f5206940d9919900c22e5c86d92a885b7155c20f800d1ada1a9438a87c30c0a189416d85a50b560fac2e38253265e3dac2b88b391802301c5e3807f16fd169620f800d1ada1a942d98f8d18ee410a16dc6a50e2a1f0c30286250bb643bc9d68557083e00346b68edd0b56171c3e9932f055622c498e8e3305b6169486590fd0aae107c0068d6d000a368c74987890582094c128862b1a610b6e20f800d07022fac60483990d064a641a59357122e28f44ca8a2301fe0b6a9c9c90f04fe241a9c8c09d006d4e3e08990c6a717090c7535385802e42926facdf5043e390289fc533173d201e296880703e10c26184913e808301040af47d588a21f5298ac01926291b9e09f8d3486330c6437381f2a27f250c89f5021828e40828d1c56f0c8d3a5e99691a2861b0c3474b538188e24f227b5c1e90f1135fe33f86011a29213e7b5884f1afe393a3c4c78925dd4df69e392b8a6e34c7c38a40b9817241ca415cd87044e38e238ac82b04521c529b3c71b1efd4d4e698845b1dc94d1623183f6a34743bc1dd91a30a960bf2998c60507813a9e2a28ea6a65311e423e84dd0e454c961f784769ad70fd41f947c39ad6128c3e1531d9216128c50c44af802e0064257878ea62b005c0b187b2a58f14cc2bf4ed3a46a3dfa2f4d04f2555178e2b5856f0d55140e2f485030bc52a5e38b8318942b0b547694943942a4b1a186cef1058636a2184c943061a24d41848930861b0c541868a969bef37dc6d9429da0e6006414e52f59eea476c51652ef8c32184c362874127dd4bae7cd8f75090e12242a691daa5d314c42bf4bad883a4d4a0b4c6130c3214c4250849b09460c1c5198a39143217b487e81691f3e43bc1069027172e2eb42af51e5862247924a4c94912812a6e29992fa92fb2a6c4be89389537126c1868a9a9293128c569430586260c144a384971291469e15c8d7a9b434cac9d648e991d236826bfc2cf1afd38c607782ae909f3dac71848019002126c4275085855a3edc9c64d4ba30210423e4d05109a21f224f0caa906a22b4a3efc9e1210a2aba290c7df08b214823efc7df1a952c4e89191a692e325c424c8b12a5cf3b0c1608dd4a5bf128c49b4ae595ca0d545854cc1992a0b0466052bd85aa4af23f5c7eb1b6d4b6e45382bca51732f41618cd89e573cac1618eb09d5b03ec51e479788861e5a3ddcf2705863ab215fc2bf05aa0aec75942bf9b8e0afc6ca42bd857a1eea6ddcd2b1b752e1e5c383f29633167c9454b139632131c58952d78316060c0de52cd8c4e18149b589ed10a9474e9ab84bc98831a1c6204cf5a3a633d2965d2eb259624b413c89609fcf0084077c0eb01dd3c962518a528f2f3f9c3cb845d1e494b2e14392d6962f2c5c48b52c792160c0c48752a1928223d43858932a533128c58bcb1711e1295652a939c9c4b46349b44b179212243436a891a942b0c4c50a4adf962e2b7a45dc8bd10d2126445d4ac795a224fc24c8ac68d97094c7128256896f12dc365524ba49624da941c315126d49d682788a6908f211c6be8d0f05b2390a416c381072a0d9441651a7a34e0dd24a1c313061e0c144a1524b89462afa52aca55050e09f45254b0d85863b0a48ccb0d1231491e129825706d6456291ec5cd0bf148e65578937062a28228ecc6870cf2476491f5225a6d20e9c27652219afa343c1608e20a41f483c2fc521d86ca4562907d2370e8115b62b4856c887710ec68152038fca467c38d51eb85523542423c84719ea0b3c68f51d385ae363a520c1d51481473e15f82d51b31295655b827914a9210e4218d16976f1c6c5db4e25847e0dd2489c9131afd36166c28e25058639ca8d4c0e7258d466e45f8a0f111e0a0c4f748bf917e09ec1448a54917f22fc13e88a28aef12542bb510f8d4e181c8875191a1420aba8c6c56f0ad62cf28c5d0a1172d3aee3da847890270c3c189813880f3204c03c46698d3e19a2625cc4b0c193a969db90f8932f3aec7528287132d461681887a29c0b090c70247b9837a09a496c450f8a2e143c3dc517f8a2e143c2af4b17a2fe2c5c4bf517f892a4e4a8bcc68326f24c9a898c289226129b653692e8a2ef05547f846758cfe19d43104ebb9d7627528b3c6870d0217648c051538ae20fda899ca2f050228022d2c49d09421692898c28711a544b68138274a25332c40158d12a24b43ac8634ebb932e09e44d44ea5932e09f44cf4e05841a149a417c5ad0a9e20ba6a0c4491c0934ae6a082d3057634aa6a0cea5058235026c5cd1b1b160b047154dd19ba23aec1608d54a21f0c7494c47d38d4a1f4a0d8c2cf03610e3622a838c864f0d54193403d851600f2886c6952319441e7b393d8958b48f4562503388c240ca868d13121a122c628788b08c67147c31951039ece44a23d5cf670f553e262ea8f88a1fb04bc9414fe19fc200327b3d21d0019) (ReplayFast.packedGroup 6 0x235669588d51b7514e629c8cee9bb7372c79c82c31d6d14e66ed8f5f0a723d0260ac38123663ed460a4841a1422104852537b8bf646f2919d1c7019948163c99015021944b62fd80cca1eb133c26a8a3c838707040e148a3848e094240fc81f1145020e0419205088d231e25783c283f3231c0fc889c886b007421a8f7886fb434c1be4abb957e2aec49b50ab8406433a714caaf06f22afa15fc2bf215534666508ced05b232423f4d3f70fd10b1668c8e29058a3a22851c17f022d406e7d48bf504e12e665cc82748f6f1a1c90082ff02624dea3a6c7b71949183e307874c9fe31f3468082b71b313f3e77282c31d25312e30693fd189520ae4158df98452428a26bcdf909ae290a76ad01b06e936f667680c31cf92cce1d393170e992b9669d82168997132c5674ae384963fc40358b32903f207c91948a3911e22dc13c88a295a7408449b4acb932a127c47849e1940a28441a88a0693a327441a98ae28997278424f8954898b2b942628ad309962b2a6dbc2b51da131de1638c769adb0a9c49d82b28b7f193c2df4d43a1ea0a9a697cf6722592e8e34c8fce9483024c520443b825e10ea28ec51d1ad922c67b388b090b307ac42c480b801a107c40549e583662e8a426c5cd1099264e0f3899291b7079c46d43c78d4e0f1a4ecc1e713b116fe29585be8f931a7c6de46f38de61f244f24cfb859e3b42662c897113a127c4324ae595ca2afa0b8c8e902e605c46464823805a208a2bac0c30ae9301e08a8113004123a66978ed502de33120e6c1cd180d182e28c860b24692176813827285af0a0c46442a7854e350c16b885d19f50b5e16582c91a090a9e47482a71b660b5c67c460d8cee183250aca1527660b2c1678db6942b4ecc50a8da89a870b3416382cf1a854af607782a88bd317a445352a784d641ca843c31f046209ac9294e7f85164a9a522cf750cde4af207dc42301f523be84388ef1489115673f8d1908aa3a221dbd36b26b60edc6124c93840a324aa01c205218d239e9968415251115d62ba88e69c570b0c7155401a18e085a9ffc0e90ffd4fb69f68078866f0cdc1ba51b7a36e24129fec5d3090d4fee05a8416a7f334f416c8f02a7ef0e0c15453f58482384a612c021016a30929f6c36505554fa66a682c11d5d22ae4558a868bc317840f753e3a65a08c29cfd39f25954f861408a4ca61f1eac8a851dd845615fa549c473253a111a537ca9314dd1eae7d387aa816f4c3c05b80bb07791eae3d5932d0a1a47726f8cd8f043a37c2624c18518914f661448ac686db0db4155529da53a11f2723ce471cfa0b546c353c99aea0ba46cb4cd9818633626cbcd9700f137e66fc8ea29c27384c1374c9384d6431a473c8e711b923b66498d1891cf23b426588e6a77f1eac2d653bb9cee030c6734fe99fd209d2649c0c319254ee64b78871051604e23cec5190e461e729dbc1e9040e09ac44653a784620c7c8a8538f822a4e3a862cac1218a2aba9d1c181023d3f9e0fb868503d209a410282411fcd4c26044809900414a2685f8f9b22a1262e1a6898a9f872abc5708353139d2cc69448b308cf71a6c33d49c981863292441c9c91f86421c14488828f573e9c99687ab261209ba9cdc3d120254e6610b831f04254e4e5438b51115712644554195834a06529c5c1f70d094e1e118831f0e6d395e2258e56a6ff45cc5a8849f150d4c365a482708e4309c43d5826f0d0e1a0470980e70e41382e8fa8e7895472d244f1ce1304e5275e3b1811d1eee039c17f49cb85aa08747054955a70e0d341ad8954935f2a8c4d789cb13ad23f64f184a3092e23f295ec5ad041e4b5401f84189547272c55189aea51b0ed486952378bae11ca0fcc1f9115d245648d8915098e245a564d2370d0502d605a93ec954f27842488ab1154e0d445644ddd8c1a122a27dc49f09f506266ee928c830306240c081bca51f0b4c16a8d4e8ec700443b152379a7616828e7cdc1043a37f2855cdb51d3e0b0c7814f27a1aa3dc42ea90aa95eb3ddc17f4aed8c724ee24f5d39913d52b9656184c715792b3e9868b01069a2bb2262c4c509a22b3a4f0c9e115ca0d6c1a68af49d473a8c5194f23926625041a8893493c3278455a49eb9e463c9a4f2c9eb099627926dcc63b0f05366e6cd8db880df03c40374ad5855648dc3c146fd94ae230456a8ad30dfa2a826eed1cf251d366e6cd8ddd05763b22306c67f0d0e1a2c3064b23a6fe2c8a3f5d2bd0fd54dfe56e8b1515d6433458d52bda57a376416b8d00a6a328144c3834f140d13069ab84c089af135c4ca48d791ae135444253318d3a08ea98ec01921654a667ec8666a1b71e3c0de85a9016a00823cac06b0f2941e6073874483c3078445a5025939e2bec2678b009f1b28645068307122d3e1630193308deb112481886f49c9f0cf48d14d7f8c0635fa726c6a5083e00343e987449b2b393c726864d1c9131de16a8ee496d32da46984073836601ca626c1a52636065a624c11302fa1e3c01041c3838621da603c1d1038e218a29ec4d50a7905a61168168980340942518c48953b2a7428584a3092e251e181894682d305a42e0d1270b810ac6158905926fd2dfe9e6830896734e4c432497d989a149c9a89078887f173c21f49438b2a44922e3cd950572371a2d2ce931b460b0c7724305848e149a0b4c41f001a35b42e3816885b7))) (q (q (ReplayFast.packedGroup 6 0xf7c3374f23856a086a5c7c3b526d525564aa8f228c1318245c74d95835a06940cb4d7b999205bc69a4c3b83660bec5fa408b80620074045811697a7459c20c46519b2a1944a0349d58b32420a485c6a50c491a2e8538a3b0d8919f64ea8e7f11090b7e2ec853a8443001411081b9034e471a110c2df070e0e04110878707d62f4a110c221036a1a3c33e868b27b6188468183eb0aaa0f940208c3a85bf1a3c33e85b307d60012110cd7b070a0e041848d7b227a088404b868f0cfa0e1c1c08bc70b5e1e1a110c0971af60e147b78685070e0e0430e822124261e1c5e38bc505be051c48552138d0a07dc0b44a9d953a30026bdd1df0c3a35ea8efc68522bb07dc116515ba2ba092a8a7caf505fe023c8de4443903e107c9ce437d86fa110a87cc26d04a53c9e46e8ff9119d0d060aa8f270681428e05b90f881cb03948515137815208ca880d24f1b392dd609f8b749d9f039c8ef90d49d9b3b3490989869d9b03fc92047ad8cfe19dc69d87ac8fd319dc17587e89d931a9c18e93d291d744c44754ec78b76456a75ecdaf0a8a1c52759c22b258d3a7609a930e9c5f0fac1294df381be20fa6cfc2dd062d330e2978029059e089c0f9421b9d8e38bc7598e9d1be6367c10d83eb07ba0fa46618ecf1d7a3b2475cd21f0a5a158c02e8ea30dca43b47be91009d3b3b347178eb91d3a330a75cceb307d63b1a74ececf0186367c112802925f21bb437486b70d821c0c03e800700a6051c74e822b1d72096414785a3258e3aca75cc5ad1d7133d61f585b096b72d6c029491392260d7c1ae8a069227261c1ad898c8f9f244c3e78cf4a1eb1ecc98f4f8b8c620d5c7c550838c6e420a86fd02724fd40f6338869f0aaa156c94c4d2d8cee34b2818d2fd207936d69478db49fab17ac02f4f87883e00347c1c55326053afe3328ebf0c6e18d429d4ebf8c461992751c02d229e46ba6f1d32f0ce93736224903113d535ee9c5823084c7144428682629ae33edc89190de995f35ec10e8de290af1b7c42b4c739ae23f5218ac287062a09923ffc7ff0f8509260ec86a7073a445c018831d182a31cc1c091b3237a1f847da8011001e400c129851b10820d941248235231a185c8898d751bb60b6a639c03105cd318e00a801f02392eae2318baa928f48ac17c85cd0a4d024614080910a2524e64a389388bc314bc2f042498ad609248bc4baf8a5e07bc37587810bca45242dd8ebe9643094c4ac824506e928fe0b78822947719e47c1486b86e221aa26bc4d71d4528e651d8995148628e421890f494772c8426a84c9147610c451f4b2193222664218853c95d716ac3554ad1883e2274352800d15a2226428e85af0b1e4dd424e889695bb107c0068ff695a3107c24b889c95530f7433741098a860422413c68305d61e0a3d6c2ef0421097e326850304be3e1a33dd0cf0b3e2eba247c0e70fd102a68568097091e02a42758369195d02a6054848f012e0754976817f23720da40558253104e4e1a247c097015230ac08d926b23661074247822b0aaa185c30f8253252245e490c8cae891f02a408d8bef222e0dd4054811b24d6107404b91bd04623734850932d145a107c7328ddb0f590dce8de91b303aa31cc89b42e786de095a054d0ad222e02a404b926b24de10748d9834b04560c042aa855b063e185c30f9291195e0dcc631823709860fa4273867b05ce3f1c600848f06ed0b9e9389023126a0b9c57e49358f46229c1bb42e7883e2c6c56e8aeb164225b40a68127052a0b9c949467b883e2b4433d8fc7126a127c557467b957e2ad449e8aa90cf626da948c253083e4284122823f26de16848bc4caf84a646f481581d5226e412c9488caf0d8d36e634f86671b7226d2054c0a924d541de1f7866c9b6b4fe46da485ba09e0c6e2a392d0815302a418d81d90462025c8d98fb5019a095c3d98caf072e216a563c60522f512ce340824d203102a604b8257096602a228bc47707d211e2259c23104a6145c8508375266e402434f90870dc502a605491bd0a2e37349d38a2d089246cc563807921ba0f741f48e8517de19d425f850b096537361298231048608fc1ba8dcd276d2b1e8de841f274e28b46f087ad98022b1c28587ac95a32adc7e38ad08153145c1299409015208fc1ba83e920ed1f464db8101127902a628b9409069608c40fb841f27fa10741f483dd1d0a41dc3e880a8a7fb107c6f093fd158141de81f917a8a2f46cc0ea9137209602ac83b8517270d502629b82530462079c18f9409040e090c11f826b111a0dd2a04d1512812399233dc1010cf550268a893fd083e349c5604b3196622c2a42bce3105fd194632888571d1d501e743864f1d11393e3718e4f0d0550168b78b78a7fb107c9f0c4a1093a49da8b7c2370fca199283bca4120ed199e33c86810ccd447619a92bc9e9b112c22b8f4c9ae3087c6b84bd78a6e2f5a876c52d20d6487a812c62713da17e2430c5350c364634430478b8f160f027d5d201223a0f0a657c0ab1f552c7678b8dbe867f18ec4da406d80da43b42b7833e84bb0ba48b7825c95832abc9f08ac0961f32bc1194a7d83ce011c01040a98de644248288a7d163a2c3c58d90250b1202a2518ca3114654fde2698e0ca7cf3c748598f12a76717cc9804eb79ca242cc72d4e699cba398c3268e689b7710741dd47cd8f9a4f9a695c4b12241) (ReplayFast.packedGroup 6 0x3586296906b03e1329e69d8ae50a4e409c2b94be39ac2329c001426797c6099c00182c10435099e16182669d0714b47414fc181861e7a741c52b1b650cc67df83310296276a244c2e91f11115622a845308ba3a0a1c6ce7d1a2e361c73a852f0719001600284888fc300143f04fa5800a47ea7cec005226d1a2e002868a8f2b00143ca4857800a215a7b5c00521e902a600280a89b7300146dc4827800a209a3c5c0050f1519ee002867a86e700141b94aeb800a2baa769c0052239393e0028e4e961f00145874861800a2182712c0051c493a4600292bc918f00144634083800a020a571c00515c531260028c489c9b00149d14ac9800a2b220c0c005030138c60028e4c992f001483c497d800a25f221fc005087d321600290da9887001464b4c35800a30d25dbc0051c612e160029314895f00142574b73800a2dca2f1c0050bc503be00280ee96bb001496b4b3d800a463258fc005170915b6002856c962b00145db4a09800a45e24c9c0051f39032e00280ca92eb001464248ff800a23fa064c0050191228e0028b5c911b001459e47d9800a1f623efc00511191ece00287b28f1f00144c945a9800a16a23c6c0050f1d1e0e002878c8ee700143c14065800a01923b8c0050ee51d5600287708e8b00143aa4741800a1d122e7c0050b9d1cde00287408e23001439b4701800a1c42371c0050e010f6600283d88dc3001437146c9800a1b82363c0050d911b1600286c68d570014362468d800a3f92344c0050d551a0e002868c8b6f00142db4611800a1a2225ac0050d0506f600281bc8927124c250849b1629124e4ba849312d90f3e1ba8b36834343a421884b482b318441914069846614c49a58005079e14c40f485e30c32155429d87410b92172c2e68c7522c601a4126815926be06840d58155045a44547b282f722a2182e27685210fbe3bf21e7c531269609349e588a30c322c7c08d93ef0b92172c2e6860b1ef60c2438a90f7079e3a445044b1f800a14c412688a30bc6458c62193ee96370014135878c914707a400285311766228c64b46f38de644248288b1f09aa2c6a763c4d5038e41b47ef90ae9a4b0b346924ea3859e000a6b4c3d10cdd32a681390188fe31fc48994ca59e3a4bec7894be5994a08746544bb9802235a25aac7671fba1d9438c8bb9215d15662f885eb0541044610188b11ece16545f281110ab22d52734c6290ab61fda702c203218209048404d69803a4fd26b3d40321a1358e4128ba10f99161626a85849a7f16541cf83c720dd34f630290e8985f00147b385951f3a2faa5f2d1270223001435081110b5d2f76002920e97732ee48454bd98b2a49fa549c8e90be618e431a8a92979b49945254bc7a2b20f8412a4bc587a210625bdc4f71a5e1e1a5abd0bf21fa29f259bcd3d04ae0fac69f48a38b2a157a382c1690f0d1a3e01a8c7e8d0b0d2c8564387806a00c41fc438587da09521c0c9af069614fc12888a3047e16820ebc1d7064508865e181f991e2041c48441b988ce44fa0d3c3dd08310016002868f225e1c12002c221185e0e1c1c0800516721a141c284a320ba07e2002c0050372069c9194705844200140dc81a7070e0e0491992be8443358c5e3822117ca18745ee422196f608845ab82d90a5e30bc37b86ed096e40545ec9075178a0374382422196f62f746b18bc7179a2f141108b37000a18745f282c30b7a10b4224913e9ac70e141c083090602477a6afc3531191355e2a28ed29a9f079c82185950c163e4269bd1b3181d310e2e68c429a3f18347bc488191ea261c02588809a2b030c675482fa5d620ba685c0c31d1534261fc83f708362fca56ac029004e3402521d3a114851f8620f82a924b62b5407587e09a0b0b34113913a97f34e347cd82ac896f1bac3c082d91d8d06be0d784b695d300d45fc460983d2437a18ac1cb062910d600984348a4b149430446d784421b5a3f4c6870fd127961358ae882bb057482641c3838e070a0fbc41f001a07dc34286a11f49217610a851903ce143442e820e836b06d44f24ccba10e08ca64bc53125dd0a7614e8f7e905b0dbc4164c4980623122631c387276d275e63189d687074e9c119434387060d0a25bc1a1096d1ee61c387b8878f07a41e346098a321822020c54300812dce2988f6a96e307a47024a2f874e4ae21ebc52707ae3452489c699047523a62f992b8900b072c1ac83112126403a381c4d520da1c2c3b382351fba4f0412945a786ca3f022bece691585158601a846720c112260548322879f244c5178a1106b226620b8c555046505b60b888e9199605b469b4347815e34ba192ce9721a50a860579102853f122c8898488852330ac42c428f88924612130c2d91e5105ae12b834704a5000e0018d4e82cf433c7e640d5894e0f3a001cd051abe0f746ab83e91ac635a41f58c970006201406a40039ace14cc0018219043a15fc68440d580ba487c39a85631d46133c87640039a9e347c89e8c97018600946b485a316e62dc46828225100a4be437286ed0dd2035435b86c10e061de4148828f04b2471c6b185a722be478c001807d0afa14242b08d0b02ce05ac003805500ae092c02983252142086c14f82a104c243fa8e3cd1f1ad244f464b8d0500fe0f8c6ab513d9a0a347c1128805005207c437487791ad2168c89e8fa31aad44f61f28d4ea107)) (q (ReplayFast.packedGroup 6 0x76c03241218b9a0abc00e866302420aac0f583f10cbe196c38d933324051536179854d042a00643a243bb880e0eea358c41f001a410a357c5ff03760c444fc8491127104ae12c812b204d17166c482c71c79022e0458a808ac3022c87344f581161b720cfc08b033d13ce04586b089e3022c36d44ef8cbe196c25a44db911a08ca26cc8591b21129634f8ebe88af41545cc445384d2456a225cf830e3510a677a8dad05863a6a14fc29f0779109e35285f1083e00347ea43c9842205a21d0c2e91ef5063e29887370a4d06162a1935b02bd038661c930e811703845c183a1185a022c30e8bfb044e0b3460f84d92255038604583c907d60f241f78c6109ea0f9422b8c69189e3164383842881170f24229808b0792061407083a081170f2404583a1031e03863868c1f079200c41d08bb118fe308c5f680e10949063e26d83c900620e8427a84ef031a063c3388c4917621d542138c23183e30a4204844b1621136e1e48c1307d630f20bec0310032045c0228019006205f40c28c8489b31b947be84a587920f843578c3288af0e8429a83c926960fac2328c5e88a72d841f58b66885f0e6408d40e18e0e03821e4c3c908a6115c63283dd18ae31f42178b9488af0e8422984570e1a0f241ee83e316ce31840b783a109e213cc277861d180611640a084db094a1d3c3ac445788a60f2422b8bd118b60e843868b65189e0fa4629816f0186000436086ed25f22e2222bc4d907420fa4386845717ce2f8226ccbe717a9115e2178b531722116461b4453985a115c1e4856109b22e0c5d48bcb043e030c61992f90a5a1bb48af86c108a62ef22b0c45707ee307c9b28c1288a715c40388bcb074214c46148c1f182604242a18401001e006481d83db01864d843cf880d02322d82214c453085113661fb845798660f2426c8457170513661ef8c1e88af306c217c4f5051a1cec37786c318d9109e38683a087930e841e48b350e1a2cfa070c5c501c210ba1e4cb3f084e2d1c22c8b4509e613bc09f83dd16862d341e487390ea21292213cb4507d22cfa1d0c45709b20e842b08b4d084e2c041f483dd168e1d5c5a1445789b20e842b0842716020fa422b8b468ac313641f5842689b3109c1d08b0109b215842248b3f186630a422e8b6117061d243728ffb237e302a3a4cf7d07c21abe1e48c1a8ac3136421383a116022cfc6198c290eae0f8460d44d9884e0e841f68b3e884f109c1d08b4507de307a213cc1f07422d146308c6b18d22c041f28757189d0e8658083a118d213646308b8d084e317c22b91890ec21d743af86ef0ef61e4c62a879b15c230345e087b517e113661d08b0118d2307c1f18c4f171a13d4146873b0dde1b0c2138c5f005a077c8a2856116cd109e60f8427189e13641f18c60884f13d414687390d5e109c6388b8c874331e45b78b0116d60e841ee83e90e9203dc3ad474996d60e841ee874916ca119c89f8c568eb72e246298b65231229cc0ef474987422dac63c8b6f1602317462884270e921d6c8c483e918a531761ee83a196d6306c63c8b6f16022e0c1d08c2309b231721d0c3df185219348c487610eba1d7c377877b0f2631543cd83a118162ef43da8bec96d731e45808b6f09ea0a3439d86c30dde2dac5c18c6d8ff6013c90f4b6b87d213d414687390eba4624357842718da2e4427a828d0e761bbc361802d03be45145b5856182ca158263ccb6f160213d46358c7918520f745c88c7118a531e65b78b0107d231e41ef8c1a98f313d45c18c71851a1cec377852b268131ae22b8b0096df2c046198c6b08920fa463c845d16de44fc63e4c3780ba13d42789307186d31ae61983dd18b631ac2998c7c98d701746198b0109ea13c41e587390d5e1d742138c71269a2dbc61b83e918f131761ef8c28986f13c4277933a97cf017499e8f950f812e6e29784b694e71bbc3b043c5878a28ac13d8a729603320c5cd8b01186d2d3e11281f096032c045a783eb18d52c0663583dd18ba01fc5f34afb80c20c2225dc4a309752b86326845707412b3e5678aaf154a0d44561457d80f215f2536d16104a522de5578b0115f22bec57090cd15ad22164428d5f116d237e53688df191309642c34a839196231447088dd09aa4322540c0ff143e48c450b4a7f89ee18044854a798a76407a530c78d1f9925962c38712924b04bc2fd4587924a161c20f80971f9210745308a7914fe25bc4b2828727bd29fe2518a7894f725b49b189dc94f301444b64925924a28cc25189108397074c0e5896c94c30c3c94149f993f22514181893694b702a411649258e26412c49249f986220c2c54c49258e2624940578587071227e42ad822b2206147c52d809704ae29841ba86f10db1298646d825294b702bc2ad91030ab22c6c04b91b3149b3b5412b49f98e26161c1c48f9d0ab2025c36549a1847e094a492c7130b0e0e241188925063e18740024925815e4de463a826e8e2724942518a7e8b0f405c353930520a2293409c9017222e27e418986a7083e2a040ec89a100ea4c441cf839d019a46f452d8c15016202b46ba8a790c2e3f342c3848d14f6400c1b28a830e2629824d0d051149a04e44d080ff0236405c88b89f903b20e7c04b8c151916087c6445051a02e02bc212504d8eaa00c4066501795fa403e25181389fcb263c5198a270b0a28da7efc2c1202d) (q (ReplayFast.packedGroup 6 0x16ac415427d80da087c28e86a71fa206942ca8fa916e6107c006824325ee1892094c22904cd01b610f8557083e003428e86a704320c740368f911efe4c7c2c08bf50b661b14991801901064d5c069c82d04ad01b630e831d043e155c20f800d0a3a1a9c88c806d208e1ab42ca8c2f264222c404187730d8a35cc53a932f26ae28b41a580d311fa411c20f827d01ee04a43a285c30f362c72094c49b0946238c57781290ac109f669385170e8a15dc55d406d843e31cc30b831d0aae107c006851d0d4e020c2d5825304ae1b143e9806d072a15bc57185a90ea24cba10fc2190d4e44644e4831d13aa45fc10f832b18564c7c4f5851b012e09f24f5c31d043228c413ec42118e5087e4e489d504fa27ac10f4a318d4e28c455649eba65a3acc6a2427d9392275430e821909ee0c74353911904fa2cac4f58a73239127ae15682ab1f6e46a499290a084fb27244ea861d043213dc18e86a704fa27ac5568365055628c45398f25123929ce1bb8a9b1a4d28c60ec8fd725da08bc12684b317ed27ae4e489d5084231cc9968eb31e2527564ea8d7513920c7410c81d9012e30524eac42123e927263538df9131746ec210493987d6095a492c76324e522167a8864f1ea5216e0418252902b4b641844683a16a13d22fbcc6f203d16861e288151139161e08d80368a0f039c283445188a232021c2c0c31f650e0611182cd22550dce8418420845f025c033415da36a094a033c41f00ce1bc4054917f09ee14fc8de885b0d0e10742d08fb5000a0574117928505fd08be37882e9045e4e548c8422f84b24ca46a0858682bb019c29f841f015245fc20e85a11f6a001405791b9247e46f442d86810cf21a1c305832b0bee043c1c0928505fe1d6477e406780ce107c3408679024208bc42d815d070a025604a8372870b1874343885b0cf2019c0ae91212376025c220415d8ad2057404b83f682bb47a42b586630709019e20f86810cf2048411785310a7e1a1c9b485270b960574305806707be0fb48dc91b309824892305c11b03aa41320aec41f016202bc3414067883e1a0433c8121045e14fc298885b0c3a025c29385cb0b9a0e9c9b4867923761a048d991bd181e12f46ee83bb0c160dd40ae806690b714fc33c8687083e4bcc1f5853310b61874117841d110a1a0c63a8252910b15ac717485b8d0e19e420f92f301521892424c449163e1e8a3cfc41f0bf64bb493645d3a37a04cc492429da6d6172c8fc40b9a13a393c694408b883219bc05c40838d4a107c006809f013a023428e879f0aba155c2d580830c3a063c5b986130d12190404586a50d22157414e816881171a9434886c70a3a216c80d40838f3e16ac046809d013e0f8420d83ed07d6022c2ae85d30106181c30b857d9efe05a2041c6a5083e00342ab851d1092157425a87d30c4a486c9ab909d04a20dd476483951efe1dcc041847313d6046c3798a31195615f22e9c55d0d4a107c00685570a3a212444287d30c4a486c2e9825120360c741ba45d3883e003428e85570d4a12d49ab8849049a090c727932f0ba611cc4f586f31b362aea442c557083e003497b82431afd216e28e86a5083e00347bb80611a7e393c954484d84220a746c9479f87d6022c78a473f88b2344a0bed19d1f9a16ba045c41b265a0fb41f586a5083e00340b4808b0e7e15442ab85ab1f9a057c362861707564d5c00c877102fa11f2045c3eb08364cb40b483e107da1874213884d265a05a430e86a50f3e107c0068e5b00be16bc6ba930320be2b442fa92c924fa41c48a0904f162e475c250808b131d213620d932d02d2187411848278cfe18143c5480d805248223cfc7370b96164c96747938f261c6a3cdc3e91bd51e4e2b782528ef7107c00685510aae1a9438d93570c0e1aac2ae856f1c9e4cbc2e78f9b1ec642fc7f4454b8f064efa1dcc54b077210d401047618062095a3afc2570ebb094c1b4819127491d6e7db84768eb342841ba46dd8356068c0d986dd0b511d5e987822c8ea3147c6254083883e00342e7852726ae15bc6b780828133026401b474f9a2a39ea0fac1f50d7245123a4c9c91b1d1d1649e825704a631ec1b2823525411ce637091908e0f076c0de415383521efa044c2cd1d4501961018099011200341048f7702a6019236ec41b26a9197e73f92b0843f089410f8cf28c130d2c2ff837d24c60a2414388848bff42443c3437da6a20df44c6835314390df61ac898a86c303fc1ac8b3685d7025c064825685470074151824a83d70bac179822c819317348e586630cbe196c0f588e90be21b7438d90432302409c1b0837d1f364b3c1b5837116da0abc00980eb074a148412981110192259456f85ff050239821bec0f3114e0df442d844486c3173419a8361003a182236ec36b1741183e6bd8eee82230dac08841218a621b8c2af4111822204841f0824d06e2173415780190556197c32d860f0dba0bac413810f0e0e1e1c30e8e648e0f07ac3638591074d183e32f865b0b9a07ac3d589d50c1e19bc293906308411b762e682af0032213436dcd3b0425044687985cd055e0dc4155812d0032472c32f86dd1f1e044436d46dd8b9a0aac36e823105d208ca36ec5cd02420f8412682ab03d614c462084ef23021082090d0f30b9a0abc1b8824d055604b400c91cb03d6048429a83e5188213bc8c0812b0db7) (ReplayFast.packedGroup 6 0x7be29781ef0dd61e042f291490b7216ec74c82f11ee107ce10c83ab0b0235f40148e330a661c3489f934d1c8611b471d852f1c7a07cc89c8450890b35a421043ab9302010c2c081b3034606ac2a2848505e203bc7db82ad05522c3c09b85d1047e3e9c1d545fb8bf64bb2242c4850a6226040d181b30c5603342ae8581035615144e49115142e488450f88ab13b306cc0d181ab002600741d2910713b1287e2c0848513923b6250bc58101c62ba476c49c98086151485984831f361e4a242c9810b02151413380e3090a3694241932d2512167c4e444858b0226042a2848504ce3ba40718483265a4a242cf8d67006a3f3a242c5811302099c1618e951f9e14cc9a68035142e12147029288942f16044c0862b034606ac587928504ce038c4e4c9c91acd275695280c319760b0c64e462b8b02275413380e30c5527562c089d5002615140d181b3035600744ec812f0a6242fc4bc934b1db127ae42891870516277a4eac981034615742a29115008616040d581e70bf64c2491692211157263c5a88711026a22aa4c7c531008606cc1019103026e1e4c2e5936a8c57099c31582b2930316044c0854513aa010c10a82f120e606cc4bc8266930315144ea898f00860854178812d20e616044c082b30c564a1489280351b4527562a28043042a0bc42c081b3034627543aa89eb139127564c7854500860854178812d026a41cc2c081a30736099c6be8bfd13aa36ac33c85951fa2113c46f49d58a8a079c621498f931e1514021821505e204b42c081b30346079c4ea89eb073648841608225142e4c2476688f1020e244250bc0cd1976030c44b810310c927ae2a28043042a04b48398feb1636094a4eac545131e010c10a82f10b0206cc0d182670eaa272601a85a4931f1514021821505e204b483985811302099c7e780350de244924c0c04320e606cc4bcc531163617b445fc12b04e522ee0bf81870379216e08d8b36905b09fc98541298a7e04a2406d0130dc51fd634f84de8f9725e424b89808f8b46f4516479b883e02a454d4793a2a22c6c987477fa2ae1bda14fc409053d1dee36d8d748e8312d419c87408e8b0b4c16a80028d9b0b3c7914049809204b49bd441195822b4a05ccf4d1e8e11347a9404193fe0f9401983eb0a661f1405c87f51f02010400684108d873c343268f08882343f405a42c5a17e08b205cc7c5082102ce04f825280db165420f800d0d4a4f542a885572632020c05c806d0fee1e4c361406d817211249ea85570aa215743528595083e00346b986170c3a1b143e980b3063a31ec80d87730ade25f416280b706564c7c867818100da1f0a0c0c1810f8637c44068d82830332bc3e140b3a7aa107c00685950c2e1f4c4c9931901064ea49ea85950d8a02e498c8083083e00340c090eb271e0b142b78fa9035a069405990fa858b4f5420f800d0b2a187405c93190d4a4cbc2e7851683034f542ae83228173165435293d5083e00343a286c50aa2157405c901b0ade4cbc2e786170fa6264c2ab93571c9e08d430e8181177613b4379811b17c62f0c366808b058a4caa366ca1f146e0b6c4c792bb142d17765c2821483034f543a2855d064602e63a2831d05ba4f542a88557083e00342ca86c526ae185c3e9861d132635cc98c80830aba1a943bf82410ef615bc72780b90bba4cbc134843f0b721b3408d913f03023422366c6cd07d22f8c6938aba8d9b1e8c5678efd1d5235141ba802702ca349c366477f90b64c623a2d3d50aae1a942ca841f001a1b0c303844b0e36242c2e485f88d874f542ab85510aba165480d8b73278e090c5df45dda1a64bd22cdc1ad189915de245848702663f322b2c35d208907d66d5839b01be36b464e87cb1b4e00ac0fa44139b660e6c01383e91dea3be41f58533199e05bc1ee8eed228a1b0c3bf8efb1d063ae47d182190aca37da1cdcd391a1e33e41cd8c8d1a6a01fc69883dd1a650e6e69883eb1a690cf686182f6843f177400140d381960fda068c61509de17ac2f890268117022c068831d242d03460368219011635d452280d101a60dc43538d3b06ca4e6a069c06d011635d410c8f7501a2166c353839d034a105c52283e104ad034610c808b1aea01b4522821504222fd48ed801700323a940698dae811701b43538f8f01a21a9c19e8fd1034a1d1403682190116105c2d68714811701b43a2833d0432034404587148253150c3718bc52025022e8bf85450b5a3dfc109808b277a005c1f090a481a30cf43a2806d043204a420d80d08253433c2a28fa70d4e3f440d281a307363a949ac83c70e362ffc808824d25810346356806d219e15143a28fa716e60cf43538de701a2086476481dd263e1dcc10f832b02510cf63a2806d0d4e086418e8f8f067a433c7528fa7017635cc98f8a4500e20064069c3e107a2034a19ec21922fe034427b88bf0e8a1b1430e831d001a01b4353833d0aee14cc54d8d4b08260f9428d433da23208647bf833d0f4229cc1f58c2b0a350cf61558f89067a09423a2c06d0b3e164c34382190d4e4bcc27b857707361c541b292e51aae0064157457784320c747bf87a081a30344036427d842235d210fd3d9117501b63538219043e14740368d750b5e16c482f82110426163c0419385277901b6353806d0736087c13e83650aae107c006851d04321c547bf8607109a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8b42a285271b0e086430986190ada4d2c0fa42e385960b2471c81b11086361c68b82190282113c6f942cb8362345c1648e390282210c415890885930a6c30e8e7c853739546c3852f0362345c16c85db027e0a6c71c882b22d62424375838d03da1c5c6cf8fb6853706c468b8d871cf214cc09f852f05b2116c14d8c730dee44ec73084b701ae03742a18e751c4e3edc45390c30fd2187c913869122fd0a6e0d88d17027e361c29782d9005e116c5ba8e750f62389c06e9205229106c60d88e7883eb39ac73d8cb3243e017439a41b1836211240fa41b19caa06c473b853304bf11b45cf41b1836239520dcc52f059e452c66141b183621c3473e41b1837239d46c38e7b0c9a176c0d88e390052097c2d1855d1062201c3ea8c7305c60ba40738f911c61097e0dc8e751b0e176c0d88e39005200d47598c73220a0b8c7238e6115360c7c76741b9837239520fad13f1ca907b6180823303ea37a46c3813d1c4e0adc06e821903da0b7412f913b08b639f43c98e6084bf20cc6c341ed9b0e04f401382b7043207b410c86eb0e2e0c5a0fac30122b906d60a386e68357046c8c3839a826f46f4030412f86021b3485440f585960b2400140f181e225bc140813881df03d40778019003a004c0f386130f26486c21640f581de01942988019263e151410b801303ce0e9430c86130bda2c6c232936912f215b481381ad0ae603d46378ba081df03bc00c931f043204dc0d5812f08263bc2097c39b01ae04ba0d5cdb31b520fac1ee83e91b62369c0fa8dad1d06097c0798266826f368c00c931f043203bc1cd80d71dca04be16c812d827e20fa078c965277103be00c931f0ab604dc2a28019042e04b40778449263e15741cd801300ca0e9497080f1025e0694881412f837a02ec92c812e826f04b4077844900324c7c2ae8545042e0e6c0098511074a4b8421e90b3025f2da41b98edc825b006429884490a8a085c009806503ce04b4813812f0f2643dc30c8689145a4d5c21f412f8a620e92096c4490a62004c2e583a521ed03be00c931f0a8a085c0778531015e04b42e59102825b03bc87b85310892311a077c0190a8a085c05784490026412c04b8257033a0d2c5d3844907364b845b480f30986099c8c38fc70fa1019602180650aba03b6036907280cb01cc1d58065126e03b409a903681db0eac0398065126e068c0d5897504b2259402688b880cb01940f783ab008616040d981a303ce03b409a812d1d9203bc4248a7f040638cc89689f481df010c09a90b3025a0eac2c081b30346079c9638203225a27d471a40ed81de01942c080430366068c0d5931f12ea156c881860101da4f1c2ec40ed8346010c98f9115035625d403980650b0207bc1cd854503ce03b424181370bf61bc471a940113d647c404c91a107d2116c77840ef80e601942c081ef07360eac02181b3034606ac2a281e705e203bc1568fb7055225d42fd85b90a221754356902d258a06d409789eb08a904be1cd81b5097a04bc379802f1b5906d627684c107be0f8c76e412f897a1bcc6d6914d1de901ce2c0804303de01940978545042a04b417881e7034606cc896907308920e6c1d593bd036a2bfc03941b592860ebc9c8412f8aba112403281ef0756010c2c081b3034606ac2a281e7222a06d4388812f025a44b20dac29b0ab601940f780430b0206cc0d182032206180431981b48537068c88a855b0aba1124032858103de0eac02181b30a8a48cc097820322060a6c2eb882926d611441d78fe6853718040d180430b0206d69e381b4825f0e6c0d181ab0e220bc44fa80739c4235f490a8e4280cb16040f7839b0756010c0d981a303561514032807308ca04bc10c855d12f24454388923313ea0b74178829a825f25e48394073808606cc0d181ab025e0bc40778072825f01942c081ef07360eac02181b3034606ac2a2812f0e22084c16e8135025a08642ae93cf053627fc066911513e90a6e7108d7d1c76009c14d81ec825f151409781fb8a6207ce036855e825f0194298854513b2263a032c043034606ac0328135025e01ce98f898f12e9019629880430366068c0d58065263e25d488185c90d12010c032931f0a6206cc0d581a312ea440c2f685810346010c032931f0cf23f440d58975026e03b412c855d03de0eac87b8e3312ca4312032c531035615140f3812d00e607cc2c081a305e214c40f783ab21ee019449b86791fa240840fd855d040610420fdcd4f11bd019629886790b0215140f387f70cf20bc409681ef008616040d181ab0a8a079c2cc85970ad64dbc1098fd10f3e094c128806503f611d20f9c5cb17fa118422385270ad21f5a039c61905ea12d42a281e7031e15bc2b6812d008607cc010808d00e507ce9c881ef8b02010c07181ef03e6151410a8135217e3b620f9d073006a431c57486f083df07cc0f785811db216044e48ee4885b42cc76c41f38086038c2c081ef03ce07cc01080310756331c2ed85450bca120c54f8edf0b7610b46d145e58b023b620f9c1ef008616040d981a303e61b5c76c84519d3a42fa0f9c1ef03e608641d58581198e01546d1802903da1bb436087c083df07cc10c80e30756010c2c081e70a661c3401a913f269a0084224846d00aa023422881ef193a36b46d580c3004a01f42dd86bf0f023e5c6d844519b664a9466780291769) (ReplayFast.packedGroup 6 0xd4087806d0ebd043e10a803104ae07bc08787590d964804018825704a60044993812f026e043c01a800f0d4a1c6c3c585ab1e290856018825304ae04bc087801500221a841b58bd9089504be0f78073021e00c412b812f042a15c418f850e8ae3043c30380310d9601cc00a80d122f5143e10a850f219e00c409781ef006a1b2c129810f002a004c00884f70c0e46448a785728a1f00c409781ef006a01cc10a86cb04a6095c09b810f002a004c1778203250a13bc06583f726ca143c28890d31b9a2a4c46f450f841a090c3ef421580e600d401881ef021e00540098011001e10bc10a850f20e616b478a450f80e6043c0088015006207bc01a812f002610bc10a81370456046c2878f151f364d949a2450fa17e3c5210ac2150c0e453a217d19105e7147c8524215863e1e1a0f7c073063a043a09bc03100e6043c01a8011001e095c1fc8191063a094c12b8137214208fc0f78f1d27ce08ac90041ef87224f9a09bc50f07f20dd41258b870cba198433d4073826e01cc0878031001e0e7c0d184830d0e19e434082fd250a1b6a09bc073021e00c4009800f03de08540b482f3026e41cc9428e30826f085409b85b0842b07bc09b80351e3a01cc018801309ee46420f7c137021e00d40078f9f27cd04de039810f00620054009801104ae094c3038215025e046c21783df0ae215d40b588e90be61a7c8b790cf041a1a0431184b70e7210740f7813715fe0c4c93d457584ae1b2c3ac8787237a0bea217c10f0c0e00c412b8073006a2de49c086cb0eb2189c6ab93cc842b01cc00781690a3a01b4109413795fe49ec85b8311112a08549b4849f11bd01ce119855d025e00c41298257046608b42a2810f002a156c039856b048e0f1c2b4837480e708cc08786070062095c11682030022094c993855d0a8a005428d816b214a14ec09b8061023627d45a88a8700e64da418882150d9a176446b846321510e5e581828b1651049e1458af8821f049c1cb810f006a00c40088321085e1574115812f02364afc45890cf0ae910be0188253021e00d421783831e2910be0878231024e00d4018823f04d210bc08d910704ae14dc2d3902a885f043c0078ccb225e04ba1cbc10f0062004400782570152094c30a861d1996223427793270676412c81542158d9a030c3a482b91935049e0878233001e08b42a28217006226840188253021e08cc007822d0a8a085c01882570466156c00a8243262e08b42d38c750aba04bc2a283750d4e0e32087c0310026003c07b8215021e0e642e28beb04ae094c1a58365046a0aa421786a726223f440d182db162e16e4093887d072e27542348d02824f08d42e48127094622742b08a228b93286450d870b142516e658b82db1f1a0c1c50d8a130e162622217c215021e10ba1cbc99509322642087c03104ae0854173811b0b720e5c1298249006a0054008800f1e2a3c74413810f0c4212d42d78e2508d24c9c2108b8f016d16e610a803104ae0d9412980110b724c9c93f86c48b73003c98f82150062094c1738249006a004412190cf023601b42bac4212179085619182150b7215d43c345c5a6e2485a2dcc03104a6090c11f821504ae16e400a85c5025e0dd22e2c69f0cb617c459945b9802600c4129823f05520c2401a82150b4a15d457f4215801e0c8c0b4851d042915d69cf8323061200d42ba8f751db115d60578035001e4eac76c4485883a2fca097c03500620b9c2428575025d121601882e70b72121400a8011001e301c01a803104ae3fd43af83f9215610822dcc035006215d2242c035006212142bad04b0ebd121600a8011001e301c242412f802a00440078c07025e121693d84a111bd04be01a8031025e1d840c883f8825f00c412b803500621d7c482818702fe064401a80310aea25d411585b904d20fdc0de93650456061c0bf897521e60da40d98485025d15d601a803107ee4d9478a412f86ea061c0bf81bd03220054008800f180e00d401880130552171411981ef131e06ec097849d218904be366812f0aea327a2e2c3091db116e60078233045a151410b87ab1f4e00d42108f128b4f090c631457388422e1a2b4c6070ab61aaa260c61d015112de33f8bff192e0bea241c6a721ca4ef438d8339192d11d65598ab9258626c2230c6cd061911561e98418888f4f1c212901e887b046c87991e88853143428c8603204910962aa8c428827046c0ea875483eb00340fa8420882314d42e686b087ab131471443ab825e10a21c6c4b5203e2dcc312404980924b6217ac5ed23021a22171c0a1262107663b5911a83832cf41d3419f8b8a3922058c679253d02860588b8105c60bd488b831d155a0d2c1b280a103b2107c04b8425182a3ed40558d7522fe146a050d003132a288c64c8a1903820dec0a582cb024e109438f80a1033d0bd688b82e30162014450642e3812e095c05881d9222e0c7421291bd1f6a3054055891704a6169c6ba93270d8902c655683651776400c05884a3128223d449981c7a0da13540e38b5481632ab41b286a7063a076404b819d237a3ed405880ad01561f842d382530a364c9c3628b3d1146376a165c14b21ad0b26027804d12290a6e21083d5083107d605a81a6836306c473c41ed8b9a03242fc41b185c639d40d88d1705960b2471c81ed053639f472a84652556129c2e685352476)) (q (ReplayFast.packedGroup 6 0x3ec42d9858f0b220e9c90c878d248e0fca3c6cba7002220c43508fb1006115f603282fa889716ac20f800d0d421574225806d132615f23c5d33309dd1d5646e804d12d918ce3198389009a04e2319c38902722eec0e188dd110e18cc470811b10a222e43c58b370eaa23641b28a83063a30823aac3891c0118ce3c6863b17761a9c08d885111724f5c35688970e261d544098633063a23147bd8d068f1b2eec46588870236214445c835306e22cda3c5c88706be22e23b0d03f0c491d7608d89df07351d5604588de8e9313bc1ba473f8f96128c3f34735a5d61f0a38fcfbd1d091c468de8d02839311f45b189648387070c0e681c88db302246e382d119fd19f634f903d278918ce08d88510735167605491b9012647a42bbc0ab24e5135e26b80511861135e44b804d1221063e30c818e88c318745b1406b80d601c420c44398d4e177a207c73f1cb10f66117926a87871e3420783c287af105c1f0841886db3d646768dd90ff23cfa148c29108160882148d1d10816202c148831d07ae020c1ec84ed07be106c3e1843906da30fc58b84a3094228ca1ecc4d7083e11821ebc4d71ab20a4427685b10aae15449ab83d907ae10e42f3446191da3312148c461063a1a9403682910c2e18742878557265e3e3c2bb859d06ca427c05881a304ae4acc7db848b0fd6282a2cec23505b6456412591631ad600748f545778c2e1a942d585cf0aee1f0a148c4610c661a9428e85af15a216c48e082e50442046c26b88ed07d20a4472d446186e240147fb440b98f647421b7c5990de216749b440ad83aa06b405580ad180e065a0c9c1c50992064a0b2c40124d6100470581b1081610342d886d906de1e1c8678fa7049a06c46748dd50e221bb4360867d08c2059400044618b6206c457f88950f0e3a941a5887d06ea11847a7816f07a2226c998889c88c3032c331854d05de1182388d21f1ea90dbe20081b1081a102c2d886d91c160dc41b787111f4e093433e88931142223c43e86d511391c4690e825307ca3c7236cc3650db21e1a33ec0c319d1176630085d88417003c00b820b2101197e33e865f11151c1e7b68a6904fe2332373c41f19122b02351c073216119ee7ec86a31f8902c612b80b10e85147e251867a854b147c152824a8c83107c00686170fa518f631e864114f11b7e2968f608c1b107c965899701fe29520fccecd03f10c3645d832a849f492412742f38c1a347c00f843305e50a460618c9484cf0c3423091c48493099c12482cf0521088676682208daf2e7438946cd8cb213b2348c12f1ed519ee49e88f509aa25022e2d2b50b8919e63618f0e8cef3ce46e48f550b7e3c1a330c9f5036118ce04185b08c5700749ff46238666053c3188b2e8c0718743e745fb8dbe3a422f2c251031a094a2e4caa7159d171655b8351155516e620083f68043008410290d085970d4c16541c183d207022bac643106d02f61af80bc8a9b19dc2a645738a5a3e822b8cf67195106be0d681ae8a8f17cc3fa43bb8a8e0eea21ac029169d0c5634d8314803f007c21a456f89ce44021ebcfe107ad15ae9e48dae8a4b28e426b451b8d9a3f3a202c30116fd0ff60f48860870f0c047f842f39ece0ff2172c1e91c490ae64bb828b12b50a4615c82d119ed0926001821b056e099a0ecc1d90e3d05ae19580230521058e2c482e481a714bc2968f5880cf395c72c40318d8e05aa011c073006a396c0b1806d0062094c11f80d30046095c039800f00ce1b2c815831d04924c7c86781fb884206c2033c16300da008c0188257006a05fc0c8818720960e1c1fb8067084210146b981bc82c7008c007856b0062095c1298011264e143c28d86c50c2e058c009842f03f601cc01a80150236019c23185d90a760c8c7cd8eb680cf00d4018838707ee16ac03384030841058e0188257006a1d72069c02303f600c412b825325820dac008803500e60bcc12180150d3e2f5c06986170d3e43cc01a8031002600442928d730d8a032c31c87e502c641a405d8bad0e0d14962cf8237233d034e00a803503f61a7c0188253002201cc011825705e6090c5eb806d01a6167c87c8b7907e6182c21040d38c2e034a179c25302d6143c72d41fb804618742b54023804603b411680310026004485082a92322080c179402381da00c4129802318ea15ba011c0ed045a00c4129856f04d2090c11f820303f608cc10c8257069601cc01a8023002a004400787830ab614ec97180c711b60dd4603904b032223fc2928e33098a06ec45a8d891ff2013418c456f81da08cc007822d0a8a085c7cf80730add07ee0768233045a151400781fb0906085a0fdc03101da08cc1168253002a090c3c186a70ab6177a076c0ed1b5e1c542a2800f006241cc00981fb0ae229fc8c8457181da36bc2b887148adf00d475b40ed81da15aa082cc39279903b60188253001e03b4953816923b103b601882570696094c03980350026003c07684f7232215c408286190add041607680c7141e39442b78fcd0d4e28348678a07020a27ba2b8c00f006a01cc98f8f9f1d6d03b607681688adf3adc72881dd0a862dca2b5c073006a396a287c56b0ade1b12063c0c70d9a469c6c74215912628741458a2483df0fe408483f6826f1574119412f85da09a40de410f83662f3a039c12f00e6003c087851d00da4e62087c031025e) (ReplayFast.packedGroup 6 0x3a40d88f131e3a150c11181f3059e3c7c2988f21016e49ac75290cf0176105409a8ec900de23bc326864f1e363bfc1f38b5d0d950b3e0368222831f008c42c40e99e3a03a476e822b04463c4c2a190cf24b209d43d5823f077e01146fe803b04b208640d8861d1fda370421a86e5076607f416e8029188a141437487790dd61e047908f1f259e41647558ae11e360b3c1c2818e859f04fc6a384631c99063e66a824d1c2a3bfa074cf1306020b1411183191f4e0904121859f1e263c740d88301045a37042e484350dca1d1c2a1926b001a11fc0c78f210b4e29f416780e701d23aac78c844d148d0b3e180822d04460c647d382411e26169c53e80d71e3a37042a1926b001a167c121818f1e420b3c10c8d470a961bf441f45a7836201cc9c843199e260c04996822c844706c49358f130fd20c0411183191b823c74006822d22a208242d682cf059a0b1c15a8f211a8e3bfc7558b6d01ce42841b483390c321c6c2d38fcc8b5b088c0d8926b1e3a3c4c3f48301063215744fa43198b5a1c12111cdc10fd2204c1c481b10446172401481470631204e16782cd058e0ad47908d471dfe4e2475547e99e3a1fa476e926b03620c843fbc55d257d1fa676e8f130b5a473c3f4926b1a911fa678985ad1bfa37040d88f1d0c3a3fb41c28cd503623c4c2d691cf1bfa3c7493589071672096c70b824d073917262968f1e82f305e452d457d9a221fa2265c4cb0b910be62be82f88feb246c1ad89088fdb274c07f8ab48fd319445c989ba8fcf2b341408a508fcb196431d865b178e0fda3f0c41f24ed1c1e82c938d05510b5e3838a5f05ae1c1c573421f8206087a3eed239102624441888a268fab0e7431346fd9e42116c6a3460394aa107c40f4263a4de151494282630d550e7602093ca857b1e8c23c86328083028418e8321073a1bf402082bd1f6e36e43d184790c66168c84f82910346022c68186030fa3142c24942bd873a1bf415e80a1064236821cec6a7073a416c08d439d8fa23ebc1ce47d18dfa010494e875ba55a095a37ec61d27950e7602086a720b6095c08d832b245a43f49f34041a5e201041ce8c090c3a0c7412b806d07d627fc3ad80b0873b24e41948041073a2eec35693cb04ae094430e9077046a1fac0d8808b05b50e7697880410d4e3ff49e5861d063a0e7415e8fb717c611dc319439d86524f2c18e8f7f25e2187433689390d4e3ff49d686fd0fb608743ee40418d4e3ff419485330ce24f2c30e831d04ae4f6c1f5809f0d1e0cac98f8041073a1fbc0d281fb0fda06248cd427784ee09c23e5c4110d111f2630e923b05c11e7e3cf89b111ea0c2c4d6479f8f3e23e418188f68f3f0c4418389bc8ee3101c96747099176011460346f58c3a182a363c5550c26186430e81e90bc639a233ed3330d5519ee24e8492820349440808103136d182e09f839a8bdf134426a84a311f5169e340853105ea3d922cbc55d0c3a05a40368d568b2718dc34445918bd604ac3554087810e46f22b4c0230b6d154e0138cfc8a9704f46a34461a14e1b1a1ecc78304a50dce29885430abe16ac2a5816882b305645f590f300620dcc3c3860d07363b6401181170656046c87e90b286e72fac01881590d3e43cc69583730bd63b6491d853b084a165c8ce811f07361d740d582810dad0dce31281dd0c023b64859837323aa1c4c14081aa82b334ac8798beb08c2154c0ac846121e62fac2a9923b07b210922a9c41f0d3e0b84184917f0c1a181c57b862502360e9c2a18d4488c334ac5f5803126fd0bbe47e8497094608ec4b9415982b208b20fbc1e70a8a3f648ee83a5132617bc0fb426382b201be1318fa704a6155c2c6806e84c70a3c2a982ef04b2098c13580cb051e14cc8798569039211822b4c11b0046045c87e8a9288c308ac230847d09ad154e131828f04560dc4191428f8ab60a3a25bc03f06190dce00c8449023e1bd2147c03104c60a3c12683710ad2154c1b983ed00dd0dce7d3869f00ca45f495c90191d4e108425b882507e90a3e34f876104c6154c12c869f0ad214cc288865d0b220dcc067822f015e139c065871b12ca182c30280ef051d16467ba91b10e350dce2a9837300dd15a62b4869f27a515a613183710ab60c221facaff0361098e3368faf00dd05661fa81e70a8a01bc0ac803121e615a411585ad20e63dfc1318dbf1ca23b24754832b14aa0b046a2456987ea154e34f855b096718943038f7e87eb00c42a2855f207a0dac34f81e7109619ec8ee806f02b243cc1f684e3248e2de412983f5042e45444f291690032047c3b882490f462b0472843f58062079c2a2855f23ba12ca0acc53307d2212a037c5450062079c0378533258e3acc33d884b207a0fbc1b580cf04a6169c8ac83f502b212ce378856882b345a46a8866080df01bc78981590f56090c2ad88da82b33c4c85f806f045645440ac836b18410566115867c80df1a7c8798f13217e3dd42d6936d008e46c49f58b150c7605641b884b3026a076c0de806f1a0512ce2598fc882b319b41f38256806315740ac844b0a8a154c3849073002e3dfc2d6841f001a155c425860700620fbc7894553883e00341d3858f0f19056620f800d0aa615442ab859108961a842ae934f0b26163c1d385df145e1f241f78f1324fa0dc40ac478d883e00342a986888b23112c20f800d0d42))) (q (q (ReplayFast.packedGroup 6 0x107420f895f12ce25fc03d92ed047e412c8d981bf12a224041a7814b25261c9c38c8333029e18b425f897a80f71f84495823927e61bfa024c07b046601ec1f5822f02f20f641f5807b009205140bc8555042e0fa491d8229065610741f5807b009205140ce8ba702f202b41f4923b07ba46cc29985550fae4c4428b8723049220020cec00f046605e42aa8216828b02bc8dc83eb1f6a01ec91d83e9046608bc29982b10d9501ee02493110611012620e841f1d2e181c915807b028a4b1c024414580f608bc4299311083a0c941f5841f18020a8c0a284a309362ca40ce8a84854730041f5841d083e0a8c495896712fe144c7ed907e8547107c24b81d312ee249c0cec2570696024203dc6270e1a181c4f6931107d20fac8de809304ae1d64030400980120c0403d86270e1a051c8f9901f26220fa41f583dd236612fc6078f5f0b862f6c26d830880f70fa40048301045e14cc03d923b056210740ce82a28563155425285930fbd0a8e1f591bd145a0fa4004830100f648ec1ee91b30a6615543eb82291e6a0a7647e873f0b861354267849b164908a68d98095227e303a056d32d0f8901ee03d841f15360fac3e2407b8f860024180841f043201ec9638d7680f700241148e8a801300246ef8009015a01ec1f583dd017e3d846788f430a5e200a056c009222101f6299841f05c213dc30b92c707d20fac8de8d3703aa02845cf80ad10ae0012004c07d01420fac0048533083e0b848bf84f7258e01ec0028223a37a094c1a38d2103fb0a8c8c8407d8012107c77b92c71bea002420f8ef7153614cc03e934d26d61f0a03ec0bf07d201ec1ee8eeb07d63334012822280f701ec0048ef70e1a107c11782e3258e1bd49bc92cb1c8101ee1f5861d19e21874888861d07d61c34643807a80130fa41f583dd03fa002430e83eb19e20fac3868c870c3a086403dc3dd083a359430e807b00ba3d0a03dc61d017e04fc03d86b50d7a01f203dc053007638249968f3680131c3410c80bf1dd63334779839b00ba00940b7807b0d7e1aec36786b313fa04fc0048052844701747798efb073605bc03d86c10dda1bdc6d841fd81523bdc773841d033b4cb40bc4197a0961b2a0bdd1bd0919021604280ab033a2c82049c1d52372024c0d68196826f181414e413396e24de205cc063008a075c09b80b902661c3408c86c2826f02e4099870d02323c3a05cc0b90e1a11b40bd41338e1a04cc23680b902f504ce38680b9026e19b450a822d142102e605c8133026e08c2099c70d026e02e4099844908da119c0fe81b104460ac441087db1ea616fc7a842b19b9200a479982d50b7e44147a541fd9e1606c41118f04826700d438693db023a42c49c681890fa102e6386803501722e9c23693b302663c3c7868f090c9a290a05cc70d0cea26d405c846d1e1604ce52181199042221205cc70d0cea26d408c8f0b0e1a0f342f386050c421a9c09993db017104ce18088df144e28dc519882106f1046601a83a50a22143438691c10ce2046427290390bce340c9ad938d0266309208cc11920c24e342f34137826e07f42338734826f04dc0fe822b0e1a119c224825707ca239c33b4201a3864f6c68141fd84ae027c08d41378e1a04dc0bdd13f0c4d04de3868a1508ce11b4338803503621f5437893c70c4e19a40fe813724d61efc3308d67040a4e3c073883d035205ea0a9c053000e1f02031c04503ae018c01a870d056213e49ed8735036202e4072822b063e0c8405485790cea470495c84bd1d9e05ec2ec8201218a27d4102938f02a50ac638681e7006a189c37893c70a6615145d381fd269a11b4158937d0aba0b1439f81b11e5e49ac07291d3059e039c089826703510b3e08b8d6727864e4a152c70d0c4d08067b88dd5161a3d5a0fed2c700da1a949b341f7a07e13fc29981f682f73d4c0fe8dd280c7075c022817b00c6380a0fec0b91d820b0c5d7406382f61c34031824d1baa3d5c7aa81b119d200b490f86eb0f024f6c7a4844d0b7648247cb8ec31e9e11b43514063836205ec6ea82531c3a46b401d80290402018c1f28f3a831b030c0d8417b8a6607f4152817b27b6033c006818d059e11c44e0843d12490b3e01a82cf1062242a167c1b123361e1c133839918fd063601a806d17722a6c3ff417b869600d407b8075267e063412689c103621c841338603130e2fac506817b14210ac62aa86f121fa0eda152c22d03fb07f49ed81b104461874054800d006a14cc89f855506424dac23680e50fee428c8e988390e4222c41ed824d1ad5088e30e80a9030a0c8486787f683fb18749ed81fd1536088c79682a501ce4cfc8c842a5854a3724799844d175d0a967998dc905863ad2111d3db09ee07f630f85330c3a168c03685b3101644fc8d2846d01ce20e499f842e83af01140fe8c731056382c30f821927b616042a281e70c3a14cc01a81d70fde4b1a0ebc0e705d231fc3d381d70bf507f60fe8219008a382c63985330a8a07ca0fec1fd044a06c20fec2191a0237544158c7315aa18747bf8dd905ba0ba409f87a91b3103a61528305055d016e02d90bb235501160d88f1301d2088c12c8f1d0a861eac05b823f03e614a428885311e423c7c6e08029044a10d437286eb07661e0430282cf265a0efc92c8dfd007201140fe82dd05623aac57092091e36112472686fc859f) (ReplayFast.packedGroup 6 0x4df20b9c4eb02c6053c171841f0cda4c0433384c3023605cc3ae81ab0736148c1bc8fc70c1a1e941be41738cda138c2618667260213ac0b1814f05c6107c34f80fb02e63f1c1be852324c505ce1718005023600248c38b371f861e8c9558be9087d058e0b180a921e6053c1718009083e025c5bc83f70eba046c0d584c306f20a049a9896482c7058c5f9863907be4ae20b1c1732032058a0b9c3df22f9058e20f858d248d053e00490f3029e03b46ce8009004615ba0a7c2e30d3e02a4879841f046e05140a7890112be24f44bf891712da058c4bd414f85c643cc07d80a9028a1a7c11b841f00a2053a0b1c2870ce5053e8e88a2b141a28cc4ca8a3d14421a6c2668804828b1a7c004841d012e139ca028c2b08f903ee1b5833e81db046c1cd80cd820229ea057c22f084902862508afc811f0024076808e812b002478a409380e631fa047c08f006d01f63f884d5132d01ee20f8903130616144b04021845e4f9200ac4a723de14f4264899880130fac20f80210012005403d822f0a661874054917f0c3e01f48de897c80fb0084050807b0c3a02a403e92710c3e00245d38013227e08bc18083e9083e30d45f1896523aa237c2c48b4b180101ee057802101420c8c04a861500f600d41f483eb083a107c12b80930462094c8da888d06761d22057c09500f60ec4004802101420fac20e841f015e186c0cb8bdc815f0254004802101420c0420e841f05d643cc5f492710cf62b7c600831f12ca237c9f84095804202841f4807b006a19d495c801100120fac04986cb088242946f083e907d60f7405f91b3097e1bcc29c407b80f600241d2802121120fa41ee841d0cea144428680a1000a181c04a8c0517c645b44eb8413015e4e6204acf9b17d249d444f407b80120e94288850d0042422405480a106020fa41ee841d083e259446f825900f64cb410982110f5a434c00c82e90cea45ec8fb811d1bc20f5203dc41f0042002484480a90142237c8ea8965074a1444286830107d20f7420e8675257201ec04a907120724d6c5d281cb27e102560108009211202a41f48675257201ec1f58d3680f7107c01080a10012237c8ea896506020fa49388fe51c0e464c2f793f115f9005600a851507490026010800903ce01ec118824e80f7107c17087c90151002601083e907d601ec00480950c3a1e6c66e409580f60fa41f58cef0013025403d802101420fa41f583dd0012187423285f3019a413c4d7837519a503361f587110539002607d809500f6008400483eb083a02a428b814517de033423f852519464cb466f414587d603ec010851700f6185c3cd817b075a02a420f855f1d66028400483eb0f862f94326873f0a8e1e7400240fb812a01ec1d78021014200241f483eb07ba107c3868467015203ec75986170d1e30ac57a800481f72fbc33a80cd09724bac2e18ca3094648ba066c73f0f8619343a6407b812a008405083e907d60f7403d870d0c3a186c2f980fb019a23f414e817302de413c1e740fb80f617b423280210c36028430e85db075a0c041f483eb07ba107c07d80cd180223f434b835d23da1614394879127a21954316888d097204ac4bd8b2d029e2a2a07dc07b0be6008430d861d07d61cfc066d1bd1dad01ee01083e9083e02a4056807b019a3acc07d80210f360284869800481f737ac3e140cd815a01ec01080a907d219d4066842301f61c7c3e140fb828a0084050830107d218140d080fb02c6128c4788585121d058e4ca8ead145505165f78a4301f70fa438f40cd804202a41f483eb237a1c7c68187c2815b08bc8e0407b875a0ebc01083e907d60f7420e841f236646f403d932d23ba07dc5168675097e0a7203dc3eb237a008405483ad00f62fbc6ba87c308fe1814292848a80f70fac01080a90142107c30b861f09ee45fc8de825304ae282400e91911a420012010d311004101261b79018804338bc01080490946300401081e9093a04e46958963075e107c4b083eb236646f404a83a91a0623e44ae84230955012601081e9009201ec05680cd012a051434e81d3009200241f583dd017e03ec4798d2b0b0a24ba07dc28101f50516024841f120634ac2c2898281f709946568e370e5e0094392907f262503361f483eb07ba46cc12b834b1f8e033407d8229054a024a07dc49d11f503362c284d30992464c829896a815b0964056849d12c902b605791b907d646f40f48049083a0ebc1d68243048202b447e8d2b0b0a1cfa03dc4a30043012420f807b019a00842508965029e4752010c04900f600840668235093607a41f483eb083e0ebc1d691b3237a0254695814524ce2cc48f687270e3203ec845828115e62ca41228247145a47341dc852681f72a1484d8d0301f62a2a0a2d021028a119c681414f8502058a0a2c49b150a058c59440cd80f601242508afd18020fac8de8d0308ce182a010c07b03d20fac20e8259237a03340108c01145a1284996896506de4de2066c25903d2107c250849b048609044b28b29075e0eb4056ca2d265a0bca010c3eb015e03340df91b32372096403d804907d20f74250849b12ca0ebc11f805100421c6439389c725250086120823f046a07a40a280ad11fa00844ca40ad869e052c0a78333015a18b425f414594462bbc010c36f21fa0082056caf1029634ac311407b846a01241f483eb07ba)) (q (ReplayFast.packedGroup 6 0x25c27284e9209649bc010841f00f612d40238a41101a40442af859d088d01ee00f81d5012e46cc8de8fa500922984937814500fa13a48dc80ab0e020084171800900f6008c42c81911ee6132c77e407b812e46f417180490c3e01ec17d801f03aa46cc7d28a6124de05143808009153a10b203dc0972366007c0ea82e30092187c30c91bd1f4a2984937814500fa13a40048d411db21b643738e508093007c03e84e509d20124955801f00fa025c0ea84e9236646f43808fa500420b8c04a932d0b523eac5d980050851012600f8097236646f438091b900120a7c78a4047803e01f404b80398322095a00fc07d07be012403d82e30042007c02380870072107c047925d00f6008401c841f05c6012400f8047010e023c3f08fbb083a0c441cd84c1015d012603d82e30042007c02380870072025c20e807d098646f420f8049011e2f24050932d24be2cdc7e38335060208b457d40a180123512047c00901410126171927100fa130c010841f1d4213f43b7873100f600e404b91bd0d0a3f1c024830105c6107c47a89b90f3e0c5414082fd206a080c4cd404980f601f426180210d0a3f1c00f804705c6021c01c809724de4cc402484dd093a1b9a024c3010042107c27687e7047e012203dc07d011e01ea050c7a5045e353203dc07d0012007c02380a109ba01ec17192710042107c583909516122ad44e98b0b017a1a4c36981e50ea6176c961842308f1028603e804700f60b8c050807d011f011c251807a810f0dd44d78b3680f70b8c010841f24f223e44b0895f1226257426e9006808f00e4023809700420b8c365860c808f107c0478047015a27a42518097237a0084171841f127e01ec48189830602252c36a80612142254a023c2e324e201f42618021083e021c75084fd0eca1cf405f804705c6107483f8956808f0b8c938807d0986008420f80871d4213f43b28753008e025c8de841d09ba03d407f84750846125c2458ab081eb0b8c938807d0986008420f8ea109fa1d9439e907f139902fe525892101fe267a056c2e30042023c01c82810152011c04b801f00fa130c20e90ad06ea02bc0568a53123a05047e340af80124f8c78a40ada4de08bc2ba80ad0bda14ea056c4c104a60cd412440a9a4c22f32023c0470071023e04b802105c61b2a023c09700420b8c20f918713be0a0436586d68073023c04b801f0012107489480bf1ca6394472d8fcd008e00e43d08cb116b60d8a047c0091fde007e047841d00fa046c23780231756045c00f832b02d603dc04b926f236600841718009083e1cfc60088fd077a1374056869706ba3bf478a82ef06ea4dbc3d28fbb18de0b7a047c023022e046c00f832b00123ada03ec09700120fdc099809700fa46e48258576810b2d8c46f407d80fa023c0548097237a0084171800904ae094c36580850a6e4c9c3ac8485045e1b1457d8d570e2a38cc3e181a1015d02a6004855b0a6d023e03e8133012e0084171841f0a62095c12986cb010a0dd49938485011e08cc118861b02c63ee2047c09704a61214171802104ae0dd48918759010a1b2c993926f083e023c191888d229e100c8da408f80420b8c12b87590d9646f4004808f15f62ec41cd860d1c6501f60998097237a00840a78519179201c4242807d0bf234f405480f51d7a1f0a07ac519090a01c404b926f05c6186c19182230a9208347dc824a8153146401085f902660a84363824b0c8a08cc1188549111901f60a7807d015205c203ec14f001201f42a2854f1e2901f6171814f179201c4242807d000a1464099809724de088a03ec51900420b8c004841f01ea35c4184816d068e3af48e88e330c063eec03e83aa82db00241718309004215240b687a506ea26bc768416d8612083c19582490c0638ca07ac133012e46f401082e3083e0bdc17e816b041a092c19a857d0c06265c306816d01ea2cda0b9c61d1e29053e099809724de46cc01082e30a4e053c2e591d3090a29320a7c133012e49bc29391b300420b8c004814f1f96121412a83750c7e430c0b5847a829f025c01082e30012107c08d82570eb21b2c0a780a916c6237c86e416388062b220a7c097237a002412482fb16c60b8c004841f15822abc49b8a99061638ca099c0970012454c12940878fda257a010c0870042187400481331e2a107c0a78f5b06362cf404b83f70cc609520a7c08700420024099888d012e1f92099c0210bd617c404382e30ab215c40958133064502be171841f02361d740d588df07360a1c0fc4087815e0b8c87992710042107c2f885f30bd6046c0a785830256021c1cd875d035618345a54087804217ac2f8814f02561a1c05782e3083e0c240b1922b01924ccc0438251236a20520b1c3090d0e48d42a48404829f43cc01085f3015e0b8c20f814f0c0e184c30283090eba06ac2f382871c7d053e87980210be61a7c00484ef096a094431b86390c761b340a793790f0618a20a7d163274902be010923b0be602bc11941458ba61232010c0211a5a0514180883a8043053c32e814506020b8c0108bdb0196181454e414f8d3e05141808760828b1074275814502e60d2c2758163029e0b8c0bd8179144e014409c417985c6053c2758173069605e40028607023600245b180ad019505ee08d809700123f1c21584c3232a1cbc1fb920b039105e60d58fc70986) (q (ReplayFast.packedGroup 6 0xcb2137c26f04e6217434384d881a7034c7774427833a08bc22a418983124abc3f5437f92be0a2c09640a586fe029427844258052154a1aed1871f862cda182c35d060a4e5a02fcfe100bd108e7f0878a81373f8404d44219fc216420f0cfe10e1103a67f080e8800b00140f0441f9fc219f215ec00505790b5e00282d686df3f841b741c3800a070a20ecfe108711056002875487eb00141fa4413800a18ca208cfe10c79102e7f0862a83f700140fd44059fc2109210ac00504290bd67f082f483eb00140fa429b800a0a6a201cfe10bed0f9e7f085de87cb00144f543e39fc2166a1eccfe10ea103467f080d087ab001430443cf800a17fa1e6cfe110990efe00285a0877b3f8465343b99fc212921dbc00509ad0ece0028904876300145bd43ab800a22021d4cfe10f8d0e9e002865e871700144774385800a3c9a1c0cfe117a50db67f0868a86c73f84637435d800a23aa1a3cfe115e90d067f08de2867f3f848b3433d9fc2212a19bcfe1180d0cd60028a6e86673f849fd432f800a2462192c0050ff902d67f080b4863700148624319800a220a0e6c00503990c5e0028b38860b001489843039fc23de217fc00521950bf60028b7682b73f840ad42fb800a22d2179cfe110690bbe7f087d885d7001442842e39fc21f4a170cfe127b90b7e7f083a685bb001445442cf800a49ea158c00515fd0a8e7f0937485433f8429d429f9fc24da214ecfe126ad0a067f0931a84cb3f8498b424f800a45ca125c00513e909160028b5084730014543422f9fc24602114c005232d089e7f086aa84473f8434642139fc23f62108cfe11eed083e002842083b700140ed420d800a21c20fcc00510f107de00288a483d3001445c41e7800a23020f2c0051179077e002886883ab001444c41cb800a22420e4c00510f906fe0028894837b001446441a1800a21b20cecfe10a4d065e00288ac832b001443f417b800a22ca0bcc005115d05c6002887a82db00144714163800a221a0abc005119d055600288d8829f00144724145800a22720a0c00510c904ce0028866825b001443b4119800a21ca088c00511850436002886281ef001443740f5800a234206fc00511a5035e002887481ab38cc1138d8081a7374c1668d5880bf1a9402f40cf8b460034205811b0521003600692c0817f4c0c3bd400d801a0fb401885b0801b00347c38fac801b01b40068f9908c218ec8b18250801b1a8420f800d0cb602fc57586e30fe60e9a05fc65b083e044405f806d019e1a840b486db1ef6003c00b91271b2102fe30e80be819f157405fc083084e16d495c40158aba0052058c9f902722b5c1838aae815f3c2c12b83eb1e0102b65ae83f68103124c33d84ba802b4ed42d84003a24e18a2000c003002a00042d88579083e06c44158c7300da151410882e9031202c440f400380060052013c41f001a143c9974015808a005405c80010fd615e412b903107de035200ac5b10af202e4000841f0c3a30240d8806d017d000e2d8861d105500062d885a3004e005400580af0002375c6e98dd925461df436080031f8206c2000c5b1002a02bc00580d303ae46bc37686c1015a000c0b780011b7a0b6422e8080815b00540eb85b1015e018c0139183002a009c2bc841f2776223a00ac1b1049a009c2d88579083e168c02281d700c6033c6eb8dd3013e0f946e780152546376430e80ad082201b43a180be802b35e42bc85b1002a1dda067c0270b6201140318ad503ae4bf4126809f07ca033c6ae8f51027e11647ef8ec501ae1f2c06940d7819e387c79e85b10af207c437280159efa451c0188014819f168c2968809019d000e0318ad503ae009c2d18d591a0235744038002804f035c06f80270b62168c00580af005a034c02281d700c607c46ae86e90ef23e8c1f18d5281bf009c0318d00804f009c06bc3ef0089009e2d8800b015e009c6eb8f5903be011437683e30d823cf43a787fa804f16c4057800b0af2107c2d1804503ae0f8c1b6802705b206c4061888e804f14ac013800b0b46373c0c6904881ab284408c8678819f3e8c2b98e1a817f06d459c40af883e003412980ad0b9a178c99740ad9062165a005c0b9192204fc67580b9192202b467681d719421bdc37690151a32116c08680dd197e002c37587810dca3df45cd8ce519aa140c3268ce707c6117c67080d5255502b666a80b91922075c6508ce90c3a33240d88141059a0e0405680bf0dd61124227871719ca172c66d85430c324d7418b87f322fe178c16e8756815b335429a81d701be037405680af19ca32fc21881ed19a204fc674861d199206c41c58381152e1baa05fc1d7025902be06f80dd19ca32fc23292aa815b035c06f93cf19c9026e0ab8d3d0752068c04d40aba17e153c228930f067a122a050c01921fa0f0204bc2ad210a4c7204ad2f32381023e29786de810f4b9c6ad407d9082094c1228c1080f708fc1b48155211e0d040ca404987da413a023c23f15b64b12010c29506060d3419785fc803f03fc1a98560800b025c00280ce801306f445d833705fd001600f80050c0a15046dd801f000a185c0048ed9003e181c30282e31539001600f86870cfe001426d8f9c800b007c00286151b5e18143e14005803e0b8c30380050c4d007e04b91b3237a007c3808fa500120084117919d1e290086024801f00fa) (ReplayFast.packedGroup 6 0x2eec07a861d0c2e01041ca80b30a7e167c02382bd00e630ac07285b706060f0c09240478166167c07a853f003e01041ca861d00061ab45dd803f035e011c081807508262d8c2578fcc80eb10c4463847c808f2eec0d7801f063a1ab482c80b30b3e166407a853f00820e541b8861d011600fc2ee8bb907b6011c1f980751aa20232023c0b30b3e011a0d7c0732499040e059859f024902ce00f80f500820e5430b861d063a1a9c3568bbb007e000c3628d73020606fc86780bb0cde15140598f6b0bba0af424081ae837f007c18e80f50206049601f80471e25040e7ba8543219e2c9a07ac01f063a1a9c3568bbb007e3c547ba88b1219e038c30a80f5020612d439b827504e229d443586470366093421d90e90b0e4342081c01f007e3c5418e8f75219e000c0458bbb1692088408d820f1ab503d601f80b71e29038e31086752382181422b40bf86460b3c15890f30716237c10f80730d46027c2f2811d021e1b2412b4043847e024a01fc01f00860c7401f800323a202fc001801f00860c7425182ce807f007c021831d00060ac41678607060a038c54d8d7505da153c01f856b1aea000c10080f4807f14d421088550932340c01f40e3803e010c18e8003060a0b3c86980f48087038c2998043000648fa021c01f01c6000c02181031ae628b40eb87c282073acc1d940f5893200fa071c0431e622aa479880478006083a021c00315363dd48678d7500862eec10780470172356a023c6ad044204fc5a4886b162d010e191801f8006007c02180f5024a038c02385f508e2040c7ba81bf219e4c34353820f047e358c1584103808e038c0218465024a3e6c05b404781ea010c00f80e30bea011c3538775037d011e00182cf0562011c18991e4808f000c167860b0006010c07185f307160ac407a85ed0bea04ac092801f00e6011c6d7821506aa3b441ba8281271e005c0f040e3824a010c00181c5059e0ac446f810303aa0e6c03990b1023645b408e90f301c62ecc0308f7517bd075600181c511be0ac416783130622127c51541c5824a007c3538fd1034a47cc3ba8a34837f47cc3148bf7048609920a7c3dd0cde083a092c01f1e2a4b346d787c281eb007c80f409386320dd40574047a58a08fc19589e30752039c1a44043803e189a010c2a9055600641d1401f8006010c867801f07322fac35686a701163f448878277034a08d413a82db0d0204844c58d630126099a00fc0431162000c023801f0d0e14fc0108531128e0a7c184811b07ca0e6a010c6f1003f000c16780470562010c1388275046a08fc0d992d9102a1c548e8837d042a00840df801f05164832037ce9104da1dca023c06f0006010c02390cf0de209c413a81ad034a06cc3dc8309059e000c15884f714c2126c1558a2d013e00fc4ea81d480df43cc02180030a6213dc1d885f903660a0440a86f5059d010e12a804307322fac35686a701163f440d181a500de08d458d826b049a02cc07a80190e72092416d40f5808601bc58d8ec9263d02ce241830d263d01be02186a71fa206940d1808b0d5a2fac1cc82550006094c1398b1700de01cc1868c2b016502365028a11130e3b1c506406f8de20dbc0da8531082617e41f583ed0b961482021c04300064ba2021c04304a601bc03985e5011a0cac059c54504de4c7c0c7814e80df010c12980b3011a01ba059c003051e15fa037c00304aa0ac402180b30492094c1ba809d024a4c7c00c84f70559010e00182b104aa15141208243047e09ac134824d038a0674963806f0d96010c124854d114e0aac5db820b031607bc23d823d01e9010e03988bb030e010c3c7425580060e7415883cf12b2094458d81c99ada0a9c1598d430c0201cc1058858838b000c27b414f8c0e30ea07ac79711bd02fe9d78144807f00fc07a8287029d00fe1428289160900860e4828b1319000e03680010106094c0008003004200fc2d586410aae147430b86a5004e45642e780bf09161b741ec40bf80421f0a01fc0830b56007435281dd0f85007628e8b7304a5000e35285af23821a942d7858f27aa0004041851d053e000c3b192730235000e001800101064f5435285af0b1e147414f801d0042147418b93bd019e0f22001c00101064f5435285af0b1e000c00ed0a5003a462a001c51d224e4f5400192350791000e28e86a50b5e163c16f829f00422b4400193d50b460a4419182ff0722125451440218002020c28e86a5011600840e293d5260616bc6ba80bf0b1e010c01f860304f20e8413d825504fa0a7c16e810323f909f60008083038a4f5498186a5017e16bc2c78d75008600fc13c83a104aa022c6cb860284ab006400b800f061a045c12a917724d109ee07b827b124109e690b81c580da071400085ab0d4a09e438d8f7f0e2909e62d585570a3a1a9433f82e1079a1c520e2c0010b561904036808b00420c8c8eb8c00814f14749ea827c804301b41428279011604cc25183be80070004036827f083627dc13f89ef04fe072c5008083038a029c0e7851d0d4a000c2ab85ab052a094c11a8b73071a0f9c303824713e200844f942958b56155c0e7827f0a3a0e2418086c50eda0a7439789fb0ed6446c1e240038396280435280030b5e0c042c183ff0ed9072e0188adc838b0e24221835906b626148798a00837f07240df81cb02961a6c0e2838f052a))))) (q (q (q (ReplayFast.packedGroup 6 0x2c402f8009001a17cc118820702024d2c12b40d1801217c42f9869f0cd603440888233046234ec9a581c104a50446004869f0cd6017c001811d0c2a044208ec5f314ee36bc2f340d18162017c004800d081e000c11980d102034f8420740ed8006103a004c0090cc617cc879811b166e0034879849d020103369eb800281230c441bc4009801a1284004800d093a24f2004c0cd06b243cc04892710bd617c400486b10256130c08e80ed12c10476250800c81db257c07b89210d3204ba066d0f30be60034066849d1201033624f9022812317ac2f880090d0e198c00685f321e60e74812832101222b2c2f585f10012198c1ce877502561a1c2f9902506424b546ba409186a60024331839d0eea17ac2f8812b0d0e17cc812832125aa0034048908501da35d406640eda0664d241b340cd921a127c51140918012198c1ce87750bd617c409586870be6409419092d51aea179a004c6630cb2223499c809121e617cc32c869f096a1814446871b001a002427d80ec801317cc00440b1a1e617cc08d40918be2196434f84b50c0a198c00690f301220d341ac814901622712048c6590d3e12d4302888d0e36198c00685f10be643cc0a4809113a102c624889c6812306ac3cf8353092a2532006c5f10be643cc34f800d019a047404881250cc602c408f81491f8502c609284c3019a1a7c04885f3001a223438d90f3016206ac7e380ec824b033434f80910be6003438d80b1019a0244446869f096a43cc2f9800d023a1c6c302866b0696046c0d580ed036e0e6c21580ff02a21cac4b4870f24aa0dac09e411f8292047a048c5f10bd6033434f8125098619ac1a585f3001a04ac35891d50e2643cc93880910be6403c20a41258be600342f585f102561ac412791d50b06049420a8b59070904962f985eb0be21ac48ea812b0e260034879812502c6273c0e7869b13ba04be80584fc824b17cc00685eb0be204ac35891d50e2604741ac8157024a105208ec0cd0be600342f585f121e61a7c4d98aaf023a0d2c1a78aa5029219ac261812e82931c6c25a8343048e0992097cabf03d204ac358871323aa04968059040823b17cc0068aaf21e626cc0f480cd0bd617c434f8abf00be475418d907d205e130c264872d157a1e1408e84b50b06052208ec605184e099202fc5eb0be21ac43c6805e819b17cc0668abf0be600340668aaf21e626cc31d8aa5069e18e455e81e9099241f47c391d4819b18ec2f9800d21e6033408f8fc2819b17cc879865b10b617cc00690f3023a1c64393863b0cb60334097842b20020c043ee864b07c9047632d85f3001a43cc08e812482a3490c4a2400d801a104a08ed0f30be618ec32d811d025f046c1ae411da1e617cc08d92810c7218ec32d862d0d3a047c59b812f027a0c0408e8331071e0a4c397876b02a2064c1b0896a82a317c410985f321e606dc4df928d17d104be08d8b37027a0cc408e812f231e251209ec94f01fe270a097c2931f3e0202092cafd13ba046c1b0896c823f0d341ac89c2823b0b2c86c89da8223108c0fd410f83f613a42dc41038be2107a07ac0130815038e2a283cc817f0ae408c40bb872e05b205bc2d90efd02ce09e8d04815b14c417a406f84a601bc03e409d841e0fac1ee8d95083102663de829a811b11cc3478476811713a423b408581124ec41688cfc80eb008c858404380460472020c59f24a5001617d800506220c1c088403f841e02e200fc959031d002635780b109f606ea001c00300124e7c045832f09460c92004c003007e010404e801f008600248e080b3048614dc13280b7015a43cc1c58085011a01d404c8f751e2901d6001803f0082027400f80430012470405982430a6e099405b807521e60e2c0568085011a062c0c1812f013102de039809f04ae0c8c05f8191030e054489240098006007c01f804100860274059824121e6185c05b8073013e095c19180bf01ca061c1088281025e002205bc003007e010404e8075003e010c05980ad21e60e2c042808d0316060c348801f0086000c01f8041013a43cc1c580ad010a023430b80998166090404c8323017e3aec1a340b38bca29b403a40ad8086010400180ac813b010c0208003013a02b61b483ce813b007c30e80030082010c879838b010a02bc001801f0c3a010c01f8f15013e02dc78e820f219e02ec0b283b5238602b2042c2b10b8a0d541ad8215051206f2021c041003e021402186cb01a2095a021c041010a1b2c04e8043007e000c02082b106d6367449a88de813b095c042c04100060f5401f801f010a187404e824d0f563c5204ec01f010a024e30e80ae810b010400182b1008600fc00f8085011b4e0c46f847905620f3c96d408580ea093404e83ed0dfa237c23c83770f6203cc709407588fa0212021c1af003e00fc03a8f15008602342a7882f05ca046a046c0030082007c03a804307aa185401f8f1500e62ee4181808d1692047c58c408d84e208fc3a480ae808700fc78a80410006470404680e303c61a7c0218270811b470433a803f1e2a010400190cf1f4e3dd411f8bdb012501d60398041003e187430b80750b3e433c7d380bb0482023408d8b5707ad01d602081db003e185c020803f00e9023613186ca80eb1874039832318fe045c08d832b0b6e3e6c94e810f0332094c023c3ed1e25010601f801f0006) (ReplayFast.packedGroup 6 0x67c0348e890ca2385428485e080d31b1c03441519b120054296802903e21b947be802d07f606c401f8e6d0ac60a342b38d61196a383c12686511cc63a1430e8372807f0f7c2008e628003000401f414f80024f8204ec0010139034600080d0829300040a740958002025209fc001057904f600082d6827300048db41378002104a097c00123a104ae00081f48133000404c412180020482093c00102b904960008a9a82470004652411f80020e9a08ec0011d6504560008334822700042bf4111800213da087c00122fd040e00087bc8203000416740f5800246d2078c00125e503b6000824e81c7000412540cf80020912066c001047102fe0008fd2817700042af40b1800207e2053c00112590296000893e811b0004534408380022a3a040c001135101b600088188073000440b4011810211c430e8e5b0c3a01b4040846900220cac01c8083255a153c9c683c08107004430e811b08e23c52040c011023500e6008811b0c3a11c423780391cb63c741fb936500db08c4001403988e205ca008c039022a044c04f825706d20b9c2f2918b02fe061c30a808301020c8c008806d066d02060008b3d00721854234846f08e2027c18f808115c64564243810f07e1020e23880030ebe020614091068073020404f803881031854001807327862ec43cc808100022b7c0008083017612541bf40838002127c24880be810300048ea841501e212640938154807300e43868001010207ec83380a480db01c49c0405d87a200b200ec0011b1e3acc1f583e907ba37c400e8cb880434284174802080770004107402d800207ea013c2bb043500767398eb91d11005600a8e5d003a00961f580b8803b32dc0008d8d004a005472e870d1d1e3a2c0d88e67227e0f741f48a9b0892119c7388e8704320614740805d09520fec20385bb079606e439d8e410dde187c18f848f22aa38b200ace5d1b1a3a2c68e813f0002347400a861d1d1e0b644448533003a3a1c1f491dd07de37bc3a7803b043a279a00ec0011a3a005430e8e8f08ba0b6429991dd1bde087437b86ed202a042c0b78cb7002f0fac0d84015800234747208e5d1d1606c473383dd07d60fa454d8e71196e3a1c10c805d005a3632008c0170f660d1a000c01100021a9400e831d002a029c2d7851d019e163c15187c2803b00442e0816900da46640d2839d06ca020c00a8f7f20e64a5c04640118d4a00042d78015000216540ba80030d4a3994996816901620c8a000c0110b560002008c0f5002a155c2a88ad903e6009c1f483dd05e6112c0ba935b019a020c00186a5003a094c07186170c821b14727909d0022005c5d3939908920602071c175004e15449ad80ed01c503d6066801500063942076c6a5002a03d2013c6a5002a009c07680f580da007425940ed804e1a9400e81dd004e038e00a8788803b020c00e40278d4a173c041802704a5033604185570aa205d4352815f0c0a089c25a82e3053a03342e791a304a503360af855126b502c60418015236205f43db8017003210ba041c0830001023e4a081e700962842024c3e1009100b61668a3e802b15740588cf5019a15742d18219002a038c07687f91ebe017401680b101ea1404047870d1aca05bc8a288230d720b041698f7d1d9602bc5a080c910aa3d7207ac55d0b46086400a80e301da1fe4685880281db0054071802d019a02c42ae82190b4615e41ee8e6f1e823d0c403921f1e8a1bb438686c11f823552071c0b10aba038c67183dd0af1038e00a855d19e208642d185630af500562ae8845002a372a066c0b10aba0fa42d840b18aba211400a8f14814b03d402140a385b20e6a046c71d0a8a1aa4303871b277a155c1e385d5117e038a03bc36926bd016e9b98ab48063135483287670f223f743b287190ede1a541bd86572132052c85786310e1601dc32a85bd0246029402d84f2801743cc046811b01620c04026800d0696002434f82370016028c01880d1019a1e8a068c8fb12da25ac09c91d5099241f2066c0310c2e43cc0ed800d00121a7c5b186fd0196083c2568407048a3942051c0090d3e45ec56391c1207e10fc26187a312da04e4051837880171a7c0048237011a002c563808080170234058861713fe14cc04080cd07d2063400540cd80121a7c332833d0c6a150c8fc408d816243cc004869f0a8e139c5f784b1039619948be86350c6e0a8419180cd075e0eb47598a9b05de434c3ce808d08ee30ac1a340cd801243cc2b780231b39028e0e580f080b7028c02d40b180121a7c0ee8d2b0101019e914800280bf00245c5400d801a0024696903d22f500360049301001226d431d86350cea18dc1a0839d21e6000c08d866d21e6003496e87cf13662abc552834f1c8900361f487cf07e9002634f85f30be2003400480b100be28ec335836d080a18e42a18003026e2bb403389ff04ad017e06680b100be17ac2f8861309de04ac21180c90c3a00242f990f303f6083c0ac824b074e44fc4ff83870c1d033605886130846017c06640b181a200240588639201902c606880090162407c80640b18be617ac05890890026111406883210006185402f85f303f6040c5c780808163034400480b1001a040419080ec820317cc53b8080819b03340fd40d18162002400685f10be6034432d81010006095c9a5840e820317c406882130cb6)) (q (ReplayFast.packedGroup 6 0x603d8533002a0094129870d04be4d3405a8001219e035c41c8071020601ac94a838101e2489c86a40d784a6143c8529327067e1b1205ac01b04ae0fac0c440b192764abc850407b802a1c34378801b006a000405880e7045a000c0634015824a08b42a1913f014200d408b809f177614cc12f870d00364d340c290cf01ae0cfc05a83fb024a1b1412b85e506c607848ac8839003a0054846401d819a128c0674015802a007414b807b1b09035e2a1913f014214cc9a68185024a433c06b831f255a01f206bc22d0249029689f8533269a00d4386822b0a8a1bc405280a11ace4a22052c70d04561bc4052803501ce0004058c12b06650296386853304564f1c9a685d9054200042a283d3084e19bc0d681a5036601844ba409181222852028d259081a10241f9404f809e014401540938036053c4238079063e01f2048c0631049023e0018e5a80f714ac32681fe80d301a409784a3009e00aa034c077076e01a402590f30516006c04d82c906f241f4048830f0fe901a602787c280bf017c1fc404b80d2012c03bc4a3005501d684b84dd02a101a602791e68097037c4af804b23cd019e2d2851b0b8d017e2dc803a80bb00ec412405b859a2cda024c249003500f6423801a80630a9c00d402b825a00f4086802b01ee006c1ac80491f8e3fe40028067019d00ae018812d0056035c106815f02e218bc0588693007a04340a681cd02ee006a024c02b01ae00f408684c9025900c609680310056035c01e80b10d321ab40998365021a4ddc3b4878517460ca40a04031825a068401e810d0062071c0b84031807a04341b8801b26020d4c0498bea805704b401e810d00be05c400d835f005601240e381a102c20d9485c8645068a00c410684d509ba13848278f091ae20f840ab4049807a043407b80cf0ac900c6224805f02e200f4086801b05d6046c1af86d5166e0d940d0402b8056017c0b8402b825a00f408680310aca00ac07b4031807a043401580f7020200c42c2402b807a043483687671fba1d9438c84d5039a096435681a11d8e3e2c38587e3213246ac37d80490daa00ac06e86d0809302c4349803d021a0c9c00d403d807a1a9c88c803d825a03dc879817104520124096801b06b600f47fc4049825a08a4096801b177603dc879817106b6040406780311f8e00f624b84c70232026c06b4031a452001200dc16502da006c018800a803702940b2803100b6006c99a89488037012401e801b00ba266a00dc0a50062016c00d8fe280bb012401880e300b605941bc806900b900f601e814711e900f601e834b21e100f6024803101c6016c0b281d1014a41f48148075007a051c4a0407580ba01240b2806994ae2474263849914a2026c527405d809200c4071805b02ca07440b480a50d321c4c02e8ac3266a00f44d9882d06962b3c0b784c3098a4bfc03a807680bb00c402d8169014a059400690f3069626cc03d907c8063057c4a48165014a01745dd815d0062013c4c3405d806201244f7804b123900c60248165014a1a645dd832906960d9402e880f102224744cd8a4909aa052c01880f91c1901765dd864902ca029434c805d0ed6147c832405d8506162482b4049809201a45dd816502be147a024c00b014a016c145801500d22524329805d03521b2c0d8804907d60dd4722405d80b60594052828b011e01a42618169026e4b7c21b809f07c6440c1d6805d07ed023e052805b02ca03f499a800b011d03f600580fd00d204de0b284a3226903f607e8165094623d207ec0fd013605d207ec169249501ee0b480a502ca4cd42648ac300be2af2034c165014a01ec02d907d069641943b7873100d203f4848805b014a278418a895480f701ec09b86a70c0e0e7c18e81a502a904de0b4813681fb057c052816500b6058c83e406980f60294399805b051601a203dc0fd00f62a840af80fd02ca0294832876f0e6201ec55090f3135a016c145907d248a0d2c8488a9480f703f44988165014a419407e817d0ede1cc40bf89ad2786016c145809f00f63c4454a417f82ca029483280fd02fa207440d87671fba074499a805b0d5a0ca454a834b0fc603e4018417d9406012c49840fd82ca029407e805b051641f41bc834b061600341a58251047e255207ec0fd02fa057c047417d81fa2eec1d580fd0d5a0594052825902d205f4502804b126505f683287670f223f743b2871903a21a6431890af0cae1c2c84c83570f5e40748d5829922e21be207ec169026e0c8488a81a50d4e441c0ee8174806341943b38fdd03a200c407e87e282eb142c0b2417380120ee20b7c58916bd05b625181de82d312740b240a5814a128c0b2c1e5009a24f20b1c34b0019057e1b8800c829f053c0764107820e4fda0aec589050613545ac415994a624ac1838a5c816f09846a6402f8c9a00bc05b85091ac1055e0fe825282ab189431485ed0bea25e4697415187ee0f4401d4069a15600b201fcd8900520054296802d07f607c43728f7d02a201a401f80150a5a00a40f886e51efa00b41fd81571cda158c2b38d611c1e0934328861d1d0901a66c480150a5a00a40f886e51efa0fec0aa81571cda158c2b38d611c1e1924126806882af0f840d841559b1214b401481f10dca3df41fd803f996a0a34736803f036101a61198d89002a14b401481f10dd21de412882571c92) (ReplayFast.packedGroup 6 0xf60158033032200f400880e7016248dc021403d805600cc0c381eb045a447c178818f0f2a1792019c16b005700f401580330c3a023a020c2e9001d00f601580330c3a08c4244861d046245d400c82e90f62173430d888d17f22b9458c8f14806700ac2e680c9006600fc119822d007a15149f78365172e4a6c0508046807f00346d78ebd0a6202ea01ec02b0b9a0324119822d0a624fbc15086130c321b1c2b6803d218208147c483bc807b006c01dcff3019e344c1668e32806700ac01d8033001900ee06485cd04664fbc3638252807308cc017cdaf001900ae017801b21c600ac05b80030456006c871824d008a0fb41f0847d16c604e42f4813f01d900be017801a805700ac00d90e3016e000c190801b21c6000c11582530f6a11e43d180ed219e00ec0224033844a0352017c08901464ec2015c033069600f46e2842503e21bb480a8ff30056030c0628cd90182335c6478b3b198e116c16c802f0166042c06c80db0d0500ce10c800301a900b67158e8c804b3d5c16c8d5a803b1ed42394015a4420ad41668d0c80270b1c02d400f9aea0036006804d028a128c006c00d025e00ac48b815f1236003c478906d038e2434356900b0011003e5dd800d8096245c015812f0016246c99a801311e100260198009240e00548ff803f06ca0ca2004c01d0066074c00680091ffe1dbc398801b06b643fc83e802a801300cc00684d10e26131c261800921e6003c1b4801b004a00e40cb4025801a0d6c01984c7001243cc007801d094641ec494839312450036004803321e60092004c033001a00240168041098e13244d5404180660034004802d008226ac4d284d10e26379424b89a2808300cc0068009005a010400e933509a62a343898de5092e2a22020c17b09aa0652016c033001a002400e81d31ffe1dbc398802d02f6006c87f802a805b00cc00e800d00120e24054907c8013002407d400d803a00cc34d8389005a003c006869f0012002c1a581950296006c083871309be065c11d937709921d947e38719056e3efa01cd123013e066c2338074806705e4026892a803b0074041400f801e0096251892e801f00b4012800f007201b4019400f807e00b4020800f038e267a007d335001d010601681c70329009603b801d005a009438984d100820d4483e4041804a1c4c26890650ece1e440168631007e006c95b910c804b00548ff804103a200fc016809b00360d54024802520fa131c251892880930c7c6104041892e128c493403f805a00fc0af892f177624ac0e388f2807f00fc251801523fe4f5c548403f802a47fc9e181c3007e128c4d3403f805a00fc349801523fe071c88a801b03460c9c07f87130d4e00548ff832109362a1468181dd1a7a30848a18159073500fe00a91ff007201b40418321073200ce2c58080805b00cc535802d003500ce00a91ff27ae002c0fb402d811a07dc533802d14be04f499a835b1ff2267426884c70e26299404d849714c500b600a91ff064200b41cc899c805b299c00a91ff011a13548208767222a3f7448f81a3017a2994016849914c500b669e9210804b296452f8a7103b24b4a00ec4a3014d005610c804f23fd004e24e8068801f128c4794001803a000430e822d0c32000c09280f1024206c41f5825704a60cec0194001801e00041f480248003003c3788001009200c400e85330036004c96c90ef036604c4859805d034e105a009c34b1f6e35c423b8be3074a004c154803f06d20344015400f800214cc30f801b008200b46938d231aa2150c129850f033a003c23b85cf08660eea007c001003600b469381251a46005400e8533074a024c0078166805b0104000802d13fe0fac23b81b11f6e0c7c001402d80820054000853304ae094c850850f0f6a00b423b8111074a0c7c92b40418036185c30f801500020fbc1f48041063e095c6a890a105fa01ba020c3e90036000409280951a4e37243a28f050196000429980bb012a1b8c3a08339002603cc1ba808b074900fe0a3860a805b0abc15588a700260e9423b83ef09ce13a43658156802b007400080150c3a0c84887839d000604449f6801a802b0074299802d045a0052016c01d0a6608b45f5861922160e7400180bb005a06941b281288067052404c909c803b00fc08e80010062012401990bf003a3e6c68184510366068c769401d807e000408e80490066175c04b85330002047401f8033217e077435381130406007401e403f806642fc9968533022604743c981051f361734232822f25561044344403380020474019853302260fa40b983eb07ba0864129825700d61b1c3c185e3163607b434080f5045e010417b93bd0b962c4c8d0814f0de600fa035c1730092428401e86f1029200ec04e8419034a44549388115027a0334381811e806714cc089811d000201ac03880330d1210440d881b50a66044c1018009023a0004067839927964ef42e181ed08d6034c00d403380e214cc0898203041201ac0048001023a15140d8807b017e049c1f78033013e056c00d81b50b86034a03dc6810c26002429980ad247a0be49de8147019d01c6035807100f601063408533008202b48b2407b823a1514000812713fe17b41b7801b16fa1f32038c533022601ac08e80010d12100c6b1801a80d70474012c091003500062998001014a044a00ac10f0839))) (q (q (ReplayFast.packedGroup 5 0x4401380070042004400c801b043200ac115802d07da018a016c00f1bda00a412687bb008a0f843a581391ac200243268dff04b63862003c0190042004400d8007004f003c79540078432006c00c80210022009c6e2802f0036130c01481f10dda1b0435b834b005a030c03f87c123c6001c02c805700c6014c87083df0276050c7ee8c1709e900be00c821900360084008802707f20fdc01580731b8a00a40f886ed0d82003c01687c11e2e150c084840126860c3402a8ac4805b003c945402b801e3abc1618f28804f003c6f640218032006c00780210c3a0dda010c01b001e4fa200ec00f00f218746c54019804200641f580628033000401080350462006460c8395003900660008021002200d411880190036000400783831bb50096007802c8043000400d800f00420fac043402180360004013800f1b1600940104027801e4782012c001001e01fc6e883dd010d00860078cc0803b03943d982e706ca094c2b48c2b08a50066129826919261b240ed8610802f0ad4160839a8027003c16a8026801f00640098001005e00640098017001e006600c80130002307200cc0190026007400bc003002d007600c80130002008400e803e8043004c00086270032003e00980010042003a00ec0410645006600c8013000208cc118801b003a4abc012801305d22e84000909110be0fac7984025802600043a280ae803b095c00cc013000208cc118801b0056006400e83eb0049006624482e90002173429a80c922ea17e430d888d00322d24572402b80260004119823105d200d4073850721622a8c01e401d80260004119801b04621ec41a582e9060201f412990a1048609a480482a90a221744075848b18c640ac5ae847717c635c459188b712e23f1a009c01d0036004c01880110c3a00ac05782d323fa346a015c00d002600c430e802b003a488c8488ba08063007401880e70eb500c66da801a8027006c015801d00262564128823f007e007e0e4884e8027007401c801b005608b41028203003e3dbc943801301dd007e00f8030805700cc001801b0056007401d861d1c8a0b5472f403b803600cc015801d008e039c008825d008600ea023c0330006006c00e8e4b05a6344a021c9cb001900ee6fd800c806700cc073801d0eb500ce00d802b003a00cc30e8db48067006c015801d0462217c7c9402b803a006c0158003007e213a015c01d27960074119822d0a8a006c01585cd16fa07ac88f801f007500ae00e801b18ee33ec781401d8056007486a8369006500f67b8851921aa085c7b484b6803b0074174803d0f42003200ec03d005605ac0158023216206442f2803f0039) (ReplayFast.packedGroup 4 0xb14303855b04a64cfc01c81ed0156012432180ac807300040424009a122002200fc01f0011000e0018dca806b48a4004403384b203a2018c6cb001100be12c875e805b2c6c004402b97720022014c7ab0011009e12c8382804b000c6e140218e66002200ec0031b7d00660018da2802f0814004401584d20022008c2410011003e1358008801b08fc00440078ec645b45cf803527b63e1428683030781000e0038003044a0032001c0110006005400d8007001e031c298812306e6394200ace5b0023000c008800105490046001801b001e0052001c0070006005c008800f003600940008dec802f005c00d82250039005e003800c8027013c00640078036001c11980010026005c15d8db6802f003c74f82c71d25004e0038233000208b400d82190026005c00c824d003600640008021001e3b8c15a8eb08043006c00080290a5a07c43728f7d00420ad470880b907da0f847708edb228e129c25491431dbd0086000800f01c23aa200cc001004e0ad4014800f00323ac465e921f00421bb2013c001001e019476c80610f25008636086b71d2632f40a380c302a500660078e23056a38ca00bc0070466000400d8017001e349474940138036003c03340078036003c00380130002187415f4013801e235405780110025001e00d80190042)) (q (ReplayFast.packedGroup 3 0x445ab4009800a006c18f80090002187c30e8045003a0ddc04b8fb70ee21b82004c003004a001400d831f0462009c98790bf0a9e0034007870707fa3782002c0050466000400c4005800a002401086a7046608b401d82c50f260772004c00506520d94119822d00760b146109346800b08cc002801b001609440088009003e00b4116400b800a094411989590ab61554116803b058a4d1c0828c670065001601c8233006a00140058001045a005c01d8029058a093400a80110062017c0c58191006e088a01cc233045a00ec01c93468077000400e4039858a041409a80390f6a340a01cc1050466006c11682091f9a) (q (ReplayFast.packedGroup 1 0x1c12b400b813e4ab4050811a800f000402880071fea45b40f740078046028408b802f00560782001c003000a0024012800700460c7c1188027261e) (ReplayFast.packedGroup 0 0x2600140048003000208ac2aa801d0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28840 : (runProg 6 (evenMask 217) (s28840,get4 s28840 0) p28840).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3919 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4369 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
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
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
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
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h4 h36 h44 h68 h76 h82 h86 h88 h90 h100 h102 h112 h118 h124
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u35 := (R u44 (R u36 (R u4 Z1827 4) 36) 44)
  have u34 := (R u44 (R u36 (R u4 Z1833 4) 36) 44)
  have u40 := (R u44 (R u36 (R u4 Z1836 4) 36) 44)
  have u52 := (R u44 (R u36 (R u4 Z1838 4) 36) 44)
  have u38 := (R u102 Z1924 102)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28840 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4202,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z940,Z5221,Z940,Z940⟩,⟨Z2004,Z6462,Z2004,Z2004⟩,⟨(R u127 (R u124 Z3045 124) 127),(R Z7379 u40 40),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4754 u90 90),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1191,Z5491,Z1191,Z1191⟩,⟨Z2205,(R Z6708 u52 52),Z2205,Z2205⟩,⟨(R u127 Z3254 127),(R (R Z7555 u88 88) u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z472,(R (R Z4917 u76 76) u112 112),Z472,Z472⟩,⟨Z1394,Z5737,Z1394,Z1394⟩,⟨(R u49 Z2510 49),(R (R Z7046 u40 40) u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3543,(R (R Z7694 u34 34) u52 52),Z3543,Z3543⟩⟩,⟨⟨Z704,(R (R Z5053 u76 76) u112 112),Z704,Z704⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z6194 u34 34) u82 82),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R (R Z7205 u34 34) u82 82) u88 88),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4390 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z978 4),Z5253,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R (R Z2081 u100 100) u112 112),(R Z6546 u34 34),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R u124 (R Z3118 u108 108) 124),(R Z7489 u88 88),(R u124 (R Z3118 u108 108) 124),(R u124 (R Z3118 u108 108) 124)⟩⟩,⟨⟨Z300,Z4783,Z300,Z300⟩,⟨Z1261,(R Z5520 u90 90),Z1261,Z1261⟩,⟨(R u44 (R u36 Z2257 36) 44),(R (R Z6910 u40 40) u82 82),(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨(R u127 Z3292 127),(R Z7581 u40 40),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4955 u76 76),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R u124 Z1438 124),(R Z5847 u112 112),(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨(R u113 Z2535 113),Z7095,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3596,(R (R Z7753 u34 34) u40 40),Z3596,Z3596⟩⟩,⟨⟨(R u79 Z742 79),Z5095,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6242,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2855,(R Z7227 u82 82),Z2855,Z2855⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4534,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u86 Z1052 86),(R Z5307 u112 112),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2131,(R Z6580 u35 35),Z2131,Z2131⟩,⟨(R u127 Z3164 127),(R (R Z7510 u88 88) u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u4 Z359 4),(R Z4825 u90 90),(R u4 Z359 4),(R u4 Z359 4)⟩,⟨Z1296,(R Z5569 u90 90),Z1296,Z1296⟩,⟨Z2347,(R Z6968 u52 52),Z2347,Z2347⟩,⟨Z3378,(R Z7614 u40 40),Z3378,Z3378⟩⟩,⟨⟨(R u44 Z581 44),(R (R Z4978 u76 76) u90 90),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1494,(R Z6066 u35 35),Z1494,Z1494⟩,⟨(R u113 Z2622 113),(R Z7125 u52 52),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3684,(R Z7812 u52 52),Z3684,Z3684⟩⟩,⟨⟨(R u15 Z759 15),Z5127,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1815 u100 100),(R Z6323 u40 40),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2927 49),(R (R (R Z7250 u34 34) u40 40) u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3998⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4726,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1141,Z5447,Z1141,Z1141⟩,⟨Z2168,(R Z6639 u40 40),Z2168,Z2168⟩,⟨Z3219,(R (R (R Z7532 u35 35) u40 40) u88 88),Z3219,Z3219⟩⟩,⟨⟨(R u1 Z426 1),Z4888,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1355,Z5656,Z1355,Z1355⟩,⟨Z2381,(R Z7009 u40 40),Z2381,Z2381⟩,⟨Z3465,(R Z7648 u34 34),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z660 79),(R Z5009 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1522 u22 22),(R Z6131 u34 34),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨Z2700,Z7159,Z2700,Z2700⟩,⟨Z3749,(R (R Z7852 u52 52) u118 118),Z3749,Z3749⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5177,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1954 102),(R (R Z6395 u88 88) u118 118),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R Z2987 u60 60),(R (R Z7291 u52 52) u82 82),(R Z2987 u60 60),(R Z2987 u60 60)⟩,(R Z4100 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4238 u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z951,(R Z5228 u90 90),Z951,Z951⟩,⟨Z2010,(R Z6494 u34 34),Z2010,Z2010⟩,⟨(R u127 Z3056 127),(R (R Z7395 u52 52) u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u86 Z281 86),(R Z4764 u112 112),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1201,Z5498,Z1201,Z1201⟩,⟨(R Z2237 u108 108),Z6885,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3258 127),(R Z7563 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z481,(R (R Z4923 u76 76) u90 90),Z481,Z481⟩,⟨Z1399,(R Z5747 u112 112),Z1399,Z1399⟩,⟨(R u49 Z2518 49),Z7067,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3559,(R Z7714 u40 40),Z3559,Z3559⟩⟩,⟨⟨Z710,Z5060,Z710,Z710⟩,⟨Z1606,(R Z6203 u82 82),Z1606,Z1606⟩,⟨(R u63 Z2815 63),(R (R Z7211 u82 82) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3831⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4426,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z987 4),Z5262,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2105,(R Z6555 u34 34),Z2105,Z2105⟩,⟨(R u124 (R Z3122 u108 108) 124),(R Z7497 u88 88),(R u124 (R Z3122 u108 108) 124),(R u124 (R Z3122 u108 108) 124)⟩⟩,⟨⟨(R u15 Z320 15),Z4806,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1282 u90 90),(R (R Z5528 u90 90) u112 112),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2300,Z6931,Z2300,Z2300⟩,⟨(R u127 Z3299 127),(R (R Z7588 u34 34) u35 35),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4961 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1464,(R Z5857 u112 112),Z1464,Z1464⟩,⟨Z2541,(R Z7100 u40 40),Z2541,Z2541⟩,⟨Z3615,(R (R Z7767 u34 34) u52 52),Z3615,Z3615⟩⟩,⟨⟨(R u79 Z746 79),Z5099,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6255 u34 34),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2884 u40 40) u52 52),(R (R Z7231 u40 40) u82 82),(R (R Z2884 u40 40) u52 52),(R (R Z2884 u40 40) u52 52)⟩,Z3881⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4630,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u86 Z1059 86),(R Z5419 u90 90),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2136,(R (R Z6596 u35 35) u118 118),Z2136,Z2136⟩,⟨Z3177,(R Z7518 u88 88),Z3177,Z3177⟩⟩,⟨⟨Z383,Z4838,Z383,Z383⟩,⟨Z1300,(R Z5576 u90 90),Z1300,Z1300⟩,⟨Z2352,(R Z6975 u40 40),Z2352,Z2352⟩,⟨Z3395,Z7629,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4987 u76 76) u112 112),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1499,Z6088,Z1499,Z1499⟩,⟨(R u113 Z2633 113),(R Z7131 u34 34),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3701,(R (R Z7820 u40 40) u52 52),Z3701,Z3701⟩⟩,⟨⟨(R u15 Z763 15),Z5135,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1892 u38 38),(R (R Z6362 u34 34) u88 88),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2943 113),(R (R (R Z7258 u35 35) u40 40) u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z4022⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4737 u76 76) u90 90),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1167,Z5451,Z1167,Z1167⟩,⟨Z2172,(R (R Z6647 u40 40) u118 118),Z2172,Z2172⟩,⟨Z3226,(R (R Z7538 u35 35) u88 88),Z3226,Z3226⟩⟩,⟨⟨(R u65 Z441 65),Z4897,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1369,Z5662,Z1369,Z1369⟩,⟨(R u102 Z2392 102),(R (R Z7019 u40 40) u52 52),(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨Z3491,(R Z7659 u35 35),Z3491,Z3491⟩⟩,⟨⟨Z683,(R Z5036 u76 76),Z683,Z683⟩,⟨(R u86 Z1534 86),Z6148,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2738 113),(R Z7172 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3761⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5187 u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1961 102),Z6402,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R Z2991 u60 60),(R (R Z7313 u40 40) u88 88),(R Z2991 u60 60),(R Z2991 u60 60)⟩,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4315 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z965,(R Z5234 u90 90),Z965,Z965⟩,⟨Z2024,(R (R Z6534 u34 34) u35 35),Z2024,Z2024⟩,⟨(R u127 Z3063 127),(R Z7424 u34 34),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u102 Z286 102),Z4771,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R Z1208 u22 22),(R Z5505 u112 112),(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨(R u44 Z2243 44),(R Z6894 u40 40),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u127 Z3263 127),Z7567,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z485,(R Z4930 u76 76),Z485,Z485⟩,⟨Z1406,(R Z5819 u112 112),Z1406,Z1406⟩,⟨(R u113 Z2527 113),(R Z7084 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3578,Z7729,Z3578,Z3578⟩⟩,⟨⟨Z716,Z5067,Z716,Z716⟩,⟨Z1630,(R Z6219 u82 82),Z1630,Z1630⟩,⟨(R u127 Z2837 127),(R Z7215 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4470,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z1019 u68 68) u82 82) u88 88),Z5292,(R (R (R Z1019 u68 68) u82 82) u88 88),(R (R (R Z1019 u68 68) u82 82) u88 88)⟩,⟨Z2110,(R (R Z6562 u34 34) u118 118),Z2110,Z2110⟩,⟨(R u63 Z3128 63),(R Z7501 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z335 79),Z4810,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1287,(R Z5536 u90 90),Z1287,Z1287⟩,⟨Z2329,(R (R Z6949 u34 34) u88 88),Z2329,Z2329⟩,⟨Z3325,(R (R Z7595 u34 34) u118 118),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4966 u76 76) u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1470,(R Z5870 u112 112),Z1470,Z1470⟩,⟨(R u113 Z2569 113),(R Z7108 u34 34),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3619,(R (R (R Z7779 u35 35) u40 40) u52 52),Z3619,Z3619⟩⟩,⟨⟨(R u79 Z750 79),(R Z5104 u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 Z1757 102),Z6278,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R (R Z2908 u88 88) u118 118),(R (R Z7236 u82 82) u118 118),(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩,(R Z3919 u90 90)⟩⟩,⟨⟨⟨(R u36 (R u4 Z161 4) 36),Z4662,(R u36 (R u4 Z161 4) 36),(R u36 (R u4 Z161 4) 36)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R Z5426 u90 90),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118)⟩,⟨Z2142,Z6607,Z2142,Z2142⟩,⟨Z3196,(R (R (R Z7522 u34 34) u35 35) u88 88),Z3196,Z3196⟩⟩,⟨⟨(R Z403 u88 88),Z4853,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1304,(R (R Z5581 u90 90) u112 112),Z1304,Z1304⟩,⟨Z2360,(R Z6985 u40 40),Z2360,Z2360⟩,⟨Z3418,(R Z7633 u34 34),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4998 u76 76) u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1504,(R Z6102 u82 82),Z1504,Z1504⟩,⟨(R u124 Z2678 124),(R Z7144 u35 35),(R u124 Z2678 124),(R u124 Z2678 124)⟩,⟨Z3729,(R (R Z7828 u40 40) u118 118),Z3729,Z3729⟩⟩,⟨⟨(R u15 Z767 15),Z5142,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z1899 102),(R Z6371 u88 88),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2953 113),(R (R Z7269 u52 52) u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z4038⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4744 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1177 u88 88),Z5459,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2182,(R Z6667 u118 118),Z2182,Z2182⟩,⟨(R u63 Z3237 63),(R (R Z7544 u88 88) u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4904 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1381,(R Z5698 u112 112),Z1381,Z1381⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7034 u52 52) u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3498,(R Z7672 u40 40),Z3498,Z3498⟩⟩,⟨⟨Z690,(R Z5041 u76 76),Z690,Z690⟩,⟨(R u86 Z1541 86),Z6165,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2745 113),(R (R Z7181 u40 40) u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3765⟩,⟨⟨(R Z887 u22 22),Z5209,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R (R u102 Z1971 102) u118 118),(R Z6423 u40 40),(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨(R u124 Z3002 124),(R Z7319 u88 88),(R u124 Z3002 124),(R u124 Z3002 124)⟩,Z4146⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4359,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z970,(R Z5243 u112 112),Z970,Z970⟩,⟨Z2029,(R Z6538 u34 34),Z2029,Z2029⟩,⟨(R u124 Z3108 124),(R Z7452 u34 34),(R u124 Z3108 124),(R u124 Z3108 124)⟩⟩,⟨⟨(R u86 Z290 86),Z4778,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1248,(R Z5514 u90 90),Z1248,Z1248⟩,⟨(R u44 Z2249 44),(R (R Z6903 u82 82) u88 88),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u63 Z3272 63),Z7572,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4934 u76 76),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R Z1420 u60 60),Z5842,(R Z1420 u60 60),(R Z1420 u60 60)⟩,⟨(R u113 Z2531 113),(R Z7091 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3589,(R (R Z7748 u34 34) u40 40),Z3589,Z3589⟩⟩,⟨⟨Z721,Z5072,Z721,Z721⟩,⟨(R Z1653 u88 88),(R (R Z6228 u82 82) u118 118),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u127 Z2847 127),(R (R Z7220 u40 40) u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3856⟩⟩,⟨⟨⟨Z88,(R Z4498 u112 112),Z88,Z88⟩,⟨(R Z1045 u22 22),(R Z5299 u112 112),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2121,(R Z6572 u35 35),Z2121,Z2121⟩,⟨(R u127 Z3153 127),(R (R Z7505 u40 40) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4819 u90 90),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1292,(R Z5541 u90 90),Z1292,Z1292⟩,⟨Z2342,(R Z6958 u88 88),Z2342,Z2342⟩,⟨Z3372,(R Z7604 u35 35),Z3372,Z3372⟩⟩,⟨⟨(R u44 Z569 44),(R (R Z4973 u76 76) u90 90),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1480,Z6054,Z1480,Z1480⟩,⟨Z2594,(R Z7116 u118 118),Z2594,Z2594⟩,⟨Z3666,(R (R Z7795 u35 35) u52 52),Z3666,Z3666⟩⟩,⟨⟨(R u79 Z754 79),(R Z5112 u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1811,Z6290,Z1811,Z1811⟩,⟨Z2912,(R Z7244 u82 82),Z2912,Z2912⟩,(R Z3974 u76 76)⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4698,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1129,Z5432,Z1129,Z1129⟩,⟨(R u44 Z2149 44),(R Z6620 u52 52),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z3209,(R (R Z7527 u34 34) u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u1 Z408 1),Z4883,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1308,(R Z5604 u112 112),Z1308,Z1308⟩,⟨(R Z2369 u38 38),(R Z7000 u34 34),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3458,(R (R Z7643 u34 34) u35 35),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z656 79),(R Z5005 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1512,Z6118,Z1512,Z1512⟩,⟨Z2686,(R Z7154 u40 40),Z2686,Z2686⟩,⟨Z3743,(R (R Z7832 u40 40) u118 118),Z3743,Z3743⟩⟩,⟨⟨(R u79 Z792 79),Z5172,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u102 Z1906 102),(R Z6378 u88 88),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2961,(R (R Z7277 u40 40) u82 82),Z2961,Z2961⟩,(R (R Z4066 u76 76) u90 90)⟩⟩,⟨⟨⟨Z258,(R Z4748 u76 76),Z258,Z258⟩,⟨Z1187,Z5481,Z1187,Z1187⟩,⟨(R Z2186 u108 108),(R Z6695 u118 118),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u127 Z3250 127),(R (R (R Z7549 u40 40) u52 52) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z460,(R Z4910 u76 76),Z460,Z460⟩,⟨Z1389,Z5732,Z1389,Z1389⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7041 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3522,(R Z7686 u52 52),Z3522,Z3522⟩⟩,⟨⟨Z695,(R Z5046 u76 76),Z695,Z695⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6176 u82 82),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2775 u22 22),(R (R Z7195 u40 40) u82 82),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3813⟩,⟨⟨Z922,Z5215,Z922,Z922⟩,⟨(R (R u102 Z1976 102) u118 118),(R Z6454 u34 34),(R (R u102 Z1976 102) u118 118),(R (R u102 Z1976 102) u118 118)⟩,⟨(R Z3016 u90 90),(R Z7346 u40 40),(R Z3016 u90 90),(R Z3016 u90 90)⟩,Z4178⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4206,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z948,(R Z5222 u90 90),Z948,Z948⟩,⟨Z2006,(R Z6467 u40 40),Z2006,Z2006⟩,⟨(R u127 (R u124 Z3049 124) 127),(R (R Z7380 u40 40) u52 52),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4756,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1192,Z5493,Z1192,Z1192⟩,⟨Z2230,(R Z6711 u118 118),Z2230,Z2230⟩,⟨(R u127 Z3255 127),(R Z7556 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z475,(R Z4918 u76 76),Z475,Z475⟩,⟨Z1395,(R Z5739 u112 112),Z1395,Z1395⟩,⟨(R u49 Z2511 49),(R (R Z7050 u52 52) u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3547,(R Z7696 u34 34),Z3547,Z3547⟩⟩,⟨⟨Z707,(R Z5055 u76 76),Z707,Z707⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6195 u34 34) u82 82),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2806,(R (R (R Z7206 u35 35) u82 82) u88 88),Z2806,Z2806⟩,Z3826⟩⟩,⟨⟨⟨Z35,(R (R Z4406 u90 90) u112 112),Z35,Z35⟩,⟨Z981,(R Z5254 u112 112),Z981,Z981⟩,⟨Z2083,(R Z6547 u34 34),Z2083,Z2083⟩,⟨(R u124 Z3119 124),(R (R Z7491 u34 34) u88 88),(R u124 Z3119 124),(R u124 Z3119 124)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4799 u90 90),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1273,(R Z5521 u90 90),Z1273,Z1273⟩,⟨(R u44 (R u36 Z2260 36) 44),(R (R Z6914 u52 52) u82 82),(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,⟨(R u127 Z3294 127),Z7584,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4958 u76 76),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z5849 u112 112),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u113 Z2537 113),Z7096,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3602,(R Z7755 u34 34),Z3602,Z3602⟩⟩,⟨⟨(R u79 Z743 79),Z5096,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6244,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2859,(R (R Z7228 u34 34) u82 82),Z2859,Z2859⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4538 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u86 Z1053 86),(R Z5309 u112 112),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2133,(R Z6588 u35 35),Z2133,Z2133⟩,⟨(R u127 Z3165 127),(R Z7511 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u4 Z365 4),Z4827,(R u4 Z365 4),(R u4 Z365 4)⟩,⟨Z1297,(R Z5571 u90 90),Z1297,Z1297⟩,⟨Z2348,Z6970,Z2348,Z2348⟩,⟨Z3380,(R (R Z7615 u40 40) u52 52),Z3380,Z3380⟩⟩,⟨⟨(R u44 (R u4 Z583 4) 44),(R Z4980 u76 76),(R u44 (R u4 Z583 4) 44),(R u44 (R u4 Z583 4) 44)⟩,⟨Z1495,Z6071,Z1495,Z1495⟩,⟨(R u113 Z2623 113),Z7127,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3686,(R (R Z7815 u52 52) u118 118),Z3686,Z3686⟩⟩,⟨⟨(R u15 Z760 15),Z5131,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1817,Z6336,Z1817,Z1817⟩,⟨(R u49 Z2930 49),(R (R (R Z7254 u34 34) u52 52) u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z4002⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4733 u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1142,Z5448,Z1142,Z1142⟩,⟨Z2169,(R Z6640 u40 40),Z2169,Z2169⟩,⟨Z3222,(R (R Z7535 u35 35) u88 88),Z3222,Z3222⟩⟩,⟨⟨(R u65 Z434 65),(R Z4890 u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1356,Z5657,Z1356,Z1356⟩,⟨(R u102 Z2382 102),(R Z7013 u52 52),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3467,(R (R Z7650 u34 34) u118 118),Z3467,Z3467⟩⟩,⟨⟨Z669,(R Z5011 u76 76),Z669,Z669⟩,⟨(R Z1525 u22 22),(R Z6136 u35 35),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u49 Z2706 49),Z7169,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3756⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5179 u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1955 102),(R (R Z6396 u88 88) u118 118),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R Z2988 u60 60),(R Z7307 u88 88),(R Z2988 u60 60),(R Z2988 u60 60)⟩,(R (R Z4108 u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4242,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z960,(R Z5229 u90 90),Z960,Z960⟩,⟨Z2015,(R Z6495 u34 34),Z2015,Z2015⟩,⟨(R u127 Z3057 127),(R Z7396 u52 52),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u102 Z282 102),Z4765,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1202,(R Z5499 u112 112),Z1202,Z1202⟩,⟨(R Z2238 u108 108),(R Z6887 u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3259 127),(R (R (R Z7564 u52 52) u88 88) u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z482,(R Z4924 u76 76),Z482,Z482⟩,⟨Z1400,(R Z5749 u112 112),Z1400,Z1400⟩,⟨(R u49 Z2524 49),Z7081,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3566,(R (R Z7715 u40 40) u52 52),Z3566,Z3566⟩⟩,⟨⟨Z713,Z5061,Z713,Z713⟩,⟨Z1617,(R Z6204 u82 82),Z1617,Z1617⟩,⟨(R u63 Z2824 63),(R (R (R Z7212 u52 52) u82 82) u88 88),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3832⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4438,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1005,(R Z5264 u112 112),Z1005,Z1005⟩,⟨Z2107,(R Z6556 u34 34),Z2107,Z2107⟩,⟨(R u124 (R Z3123 u108 108) 124),(R (R Z7498 u52 52) u88 88),(R u124 (R Z3123 u108 108) 124),(R u124 (R Z3123 u108 108) 124)⟩⟩,⟨⟨(R u79 Z328 79),Z4807,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1283 u90 90),(R Z5529 u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2318,(R Z6946 u88 88),Z2318,Z2318⟩,⟨Z3321,(R (R Z7590 u34 34) u40 40),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4962 u76 76) u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1465,(R Z5859 u112 112),Z1465,Z1465⟩,⟨(R u49 Z2546 49),(R Z7104 u52 52),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3616,(R (R Z7768 u34 34) u118 118),Z3616,Z3616⟩⟩,⟨⟨(R u79 Z747 79),Z5101,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6266 u40 40),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2891,(R Z7232 u82 82),Z2891,Z2891⟩,Z3884⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4634 u112 112),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1075,(R Z5420 u90 90),Z1075,Z1075⟩,⟨(R u44 Z2137 44),(R Z6598 u35 35),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z3188,(R (R Z7519 u52 52) u88 88),Z3188,Z3188⟩⟩,⟨⟨Z394,Z4842,Z394,Z394⟩,⟨Z1301,(R (R Z5577 u90 90) u112 112),Z1301,Z1301⟩,⟨Z2354,Z6978,Z2354,Z2354⟩,⟨Z3397,(R (R Z7630 u52 52) u118 118),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z621 15),(R Z4988 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1500,(R Z6092 u52 52),Z1500,Z1500⟩,⟨(R u113 Z2634 113),(R Z7133 u34 34),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3703,(R (R Z7821 u40 40) u118 118),Z3703,Z3703⟩⟩,⟨⟨(R u15 Z764 15),Z5137,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1893 u38 38),(R (R Z6363 u34 34) u88 88),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2946 113),(R (R (R Z7262 u35 35) u52 52) u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z4026⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4738 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1168,Z5453,Z1168,Z1168⟩,⟨Z2179,(R Z6651 u40 40),Z2179,Z2179⟩,⟨(R Z3227 u118 118),(R (R Z7539 u40 40) u88 88),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4898 u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1371,(R Z5689 u112 112),Z1371,Z1371⟩,⟨(R u102 Z2394 102),(R (R Z7020 u40 40) u118 118),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3493,(R Z7665 u118 118),Z3493,Z3493⟩⟩,⟨⟨Z686,(R Z5037 u76 76),Z686,Z686⟩,⟨(R u86 Z1535 86),Z6155,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2739 113),(R (R Z7174 u82 82) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3762⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5189 u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1963 102),(R Z6410 u34 34),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u124 Z2992 124),(R Z7316 u88 88),(R u124 Z2992 124),(R u124 Z2992 124)⟩,(R Z4134 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4327,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z966,Z5235,Z966,Z966⟩,⟨Z2025,(R (R Z6535 u34 34) u35 35),Z2025,Z2025⟩,⟨(R u124 Z3099 124),(R Z7437 u40 40),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u86 Z287 86),Z4772,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1235,Z5507,Z1235,Z1235⟩,⟨(R u44 (R u36 Z2244 36) 44),Z6897,(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨(R u63 Z3266 63),(R Z7568 u34 34),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z492,(R Z4931 u76 76),Z492,Z492⟩,⟨Z1408,Z5838,Z1408,Z1408⟩,⟨(R u113 Z2528 113),(R (R Z7085 u34 34) u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3579,(R (R (R Z7734 u34 34) u35 35) u40 40),Z3579,Z3579⟩⟩,⟨⟨Z717,Z5068,Z717,Z717⟩,⟨Z1631,(R Z6220 u82 82),Z1631,Z1631⟩,⟨(R u127 Z2840 127),(R Z7216 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4482,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z1022 u68 68) u82 82) u88 88),(R Z5294 u112 112),(R (R (R Z1022 u68 68) u82 82) u88 88),(R (R (R Z1022 u68 68) u82 82) u88 88)⟩,⟨Z2112,(R (R Z6563 u34 34) u118 118),Z2112,Z2112⟩,⟨(R u63 Z3140 63),(R (R Z7502 u34 34) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4812,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1289,(R Z5537 u90 90),Z1289,Z1289⟩,⟨Z2338,(R (R Z6952 u40 40) u88 88),Z2338,Z2338⟩,⟨Z3352,(R Z7596 u34 34),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4967 u76 76) u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1471,(R Z5915 u34 34),Z1471,Z1471⟩,⟨(R u113 Z2570 113),Z7110,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3620,(R (R Z7781 u35 35) u40 40),Z3620,Z3620⟩⟩,⟨⟨(R u79 Z751 79),(R Z5108 u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1762 u100 100),Z6280,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z7237 u82 82),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,Z3931⟩⟩,⟨⟨⟨(R u4 Z162 4),(R Z4680 u112 112),(R u4 Z162 4),(R u4 Z162 4)⟩,⟨(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R (R Z5427 u90 90) u112 112),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118)⟩,⟨Z2143,Z6615,Z2143,Z2143⟩,⟨Z3197,(R (R Z7523 u34 34) u88 88),Z3197,Z3197⟩⟩,⟨⟨(R (R Z404 u68 68) u88 88),(R Z4855 u112 112),(R (R Z404 u68 68) u88 88),(R (R Z404 u68 68) u88 88)⟩,⟨Z1305,(R (R Z5583 u90 90) u112 112),Z1305,Z1305⟩,⟨Z2361,(R Z6989 u52 52),Z2361,Z2361⟩,⟨Z3451,(R Z7636 u40 40),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z646 79),(R Z4999 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1506,(R Z6103 u82 82),Z1506,Z1506⟩,⟨Z2680,(R Z7145 u40 40),Z2680,Z2680⟩,⟨Z3733,(R Z7829 u40 40),Z3733,Z3733⟩⟩,⟨⟨(R u15 Z768 15),(R Z5144 u112 112),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u102 Z1900 102),(R (R Z6374 u40 40) u88 88),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2955 113),(R (R Z7274 u40 40) u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z4046⟩⟩,⟨⟨⟨Z244,(R Z4745 u76 76),Z244,Z244⟩,⟨(R Z1179 u88 88),(R Z5460 u112 112),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2183 u108 108),(R Z6668 u118 118),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u63 Z3247 63),(R Z7545 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4906 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1382,(R Z5702 u112 112),Z1382,Z1382⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7037 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3500,(R Z7683 u118 118),Z3500,Z3500⟩⟩,⟨⟨Z691,(R Z5042 u76 76),Z691,Z691⟩,⟨(R u86 Z1546 86),Z6167,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R Z2750 u118 118),(R Z7184 u82 82),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3773⟩,⟨⟨Z888,Z5210,Z888,Z888⟩,⟨(R (R u102 Z1973 102) u118 118),(R Z6440 u52 52),(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,⟨(R u124 Z3003 124),Z7331,(R u124 Z3003 124),(R u124 Z3003 124)⟩,Z4158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4369 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z971,Z5246,Z971,Z971⟩,⟨(R u102 Z2059 102),(R Z6539 u34 34),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u124 Z3110 124),(R Z7461 u40 40),(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨(R u102 Z291 102),Z4779,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1256,(R Z5515 u90 90),Z1256,Z1256⟩,⟨(R u44 (R u36 Z2251 36) 44),(R Z6904 u82 82),(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨(R u63 Z3273 63),Z7574,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4936 u76 76),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1425,(R Z5843 u112 112),Z1425,Z1425⟩,⟨(R u113 Z2532 113),(R (R Z7092 u52 52) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3591,(R (R Z7750 u34 34) u40 40),Z3591,Z3591⟩⟩,⟨⟨Z722,(R Z5088 u90 90),Z722,Z722⟩,⟨(R Z1654 u88 88),(R Z6231 u82 82),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u127 Z2849 127),(R Z7223 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3861⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4502,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1046 u22 22),Z5302,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2122,(R (R Z6574 u35 35) u40 40),Z2122,Z2122⟩,⟨(R u127 Z3154 127),(R Z7506 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4820 u90 90),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1293,(R Z5566 u90 90),Z1293,Z1293⟩,⟨Z2343,Z6959,Z2343,Z2343⟩,⟨Z3373,(R Z7609 u52 52),Z3373,Z3373⟩⟩,⟨⟨(R u44 (R u4 Z574 4) 44),(R (R Z4974 u76 76) u90 90),(R u44 (R u4 Z574 4) 44),(R u44 (R u4 Z574 4) 44)⟩,⟨Z1482,(R Z6061 u34 34),Z1482,Z1482⟩,⟨(R u49 Z2607 49),Z7117,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3670,(R (R Z7800 u40 40) u52 52),Z3670,Z3670⟩⟩,⟨⟨(R u79 Z755 79),(R Z5114 u90 90),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1812 u100 100),(R Z6310 u34 34),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2920 49),(R (R Z7245 u52 52) u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3978⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4706,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1130,Z5436,Z1130,Z1130⟩,⟨(R u44 Z2152 44),(R Z6623 u118 118),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3210,(R (R (R Z7528 u34 34) u52 52) u88 88),Z3210,Z3210⟩⟩,⟨⟨(R u1 Z411 1),Z4884,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1311,Z5605,Z1311,Z1311⟩,⟨(R Z2370 u38 38),(R (R Z7002 u35 35) u40 40),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3460,(R Z7644 u34 34),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z657 79),(R Z5006 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1513,Z6122,Z1513,Z1513⟩,⟨(R u124 Z2688 124),(R (R Z7155 u40 40) u52 52),(R u124 Z2688 124),(R u124 Z2688 124)⟩,⟨Z3745,Z7839,Z3745,Z3745⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),Z5173,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1923,(R Z6388 u88 88),Z1923,Z1923⟩,⟨Z2965,(R (R Z7287 u52 52) u82 82),Z2965,Z2965⟩,(R Z4070 u76 76)⟩⟩,⟨⟨⟨(R Z269 u38 38),(R Z4750 u76 76),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1188,Z5488,Z1188,Z1188⟩,⟨Z2187,(R Z6696 u118 118),Z2187,Z2187⟩,⟨(R u127 Z3251 127),(R (R (R Z7550 u40 40) u88 88) u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z465,(R Z4914 u76 76),Z465,Z465⟩,⟨Z1390,Z5733,Z1390,Z1390⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7042 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3524,(R Z7687 u118 118),Z3524,Z3524⟩⟩,⟨⟨Z697,(R (R Z5047 u76 76) u112 112),Z697,Z697⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6178 u82 82) u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R Z7202 u82 82) u88 88),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3814⟩,⟨⟨Z935,Z5217,Z935,Z935⟩,⟨Z1977,(R Z6455 u34 34),Z1977,Z1977⟩,⟨(R u63 Z3036 63),(R Z7350 u52 52),(R u63 Z3036 63),(R u63 Z3036 63)⟩,Z4186⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4210,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z949,(R Z5223 u90 90),Z949,Z949⟩,⟨Z2007,Z6472,Z2007,Z2007⟩,⟨(R u127 (R u124 Z3050 124) 127),(R (R Z7381 u40 40) u118 118),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R u86 Z276 86),Z4757,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1199,(R Z5495 u112 112),Z1199,Z1199⟩,⟨Z2235,(R Z6712 u118 118),Z2235,Z2235⟩,⟨(R u127 Z3256 127),(R (R Z7561 u52 52) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z476,(R Z4920 u76 76),Z476,Z476⟩,⟨Z1396,Z5740,Z1396,Z1396⟩,⟨(R u49 Z2514 49),(R Z7052 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3553,(R (R Z7698 u35 35) u40 40),Z3553,Z3553⟩⟩,⟨⟨Z708,Z5058,Z708,Z708⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6198 u35 35) u82 82),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u63 Z2811 63),(R (R Z7207 u82 82) u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3829⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4410 u90 90),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z982 4),Z5255,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2084,(R Z6548 u34 34),Z2084,Z2084⟩,⟨(R u124 (R Z3120 u108 108) 124),(R Z7493 u88 88),(R u124 (R Z3120 u108 108) 124),(R u124 (R Z3120 u108 108) 124)⟩⟩,⟨⟨(R u15 Z308 15),Z4801,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1274,(R Z5525 u90 90),Z1274,Z1274⟩,⟨(R (R u44 Z2265 44) u60 60),(R Z6916 u82 82),(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,⟨(R u127 (R u124 Z3295 124) 127),(R Z7585 u52 52),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4959 u76 76),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1447,(R Z5853 u112 112),Z1447,Z1447⟩,⟨(R u113 Z2538 113),(R Z7097 u34 34),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3613,(R Z7758 u34 34),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z744 79),Z5097,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6246,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2874,(R (R Z7229 u35 35) u82 82),Z2874,Z2874⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4542,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u86 Z1057 86),Z5311,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2134,(R (R Z6590 u35 35) u52 52),Z2134,Z2134⟩,⟨(R u127 Z3166 127),(R (R Z7512 u34 34) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u4 Z370 4),Z4831,(R u4 Z370 4),(R u4 Z370 4)⟩,⟨Z1298,(R (R Z5573 u90 90) u112 112),Z1298,Z1298⟩,⟨Z2349,Z6971,Z2349,Z2349⟩,⟨Z3392,(R (R Z7616 u40 40) u118 118),Z3392,Z3392⟩⟩,⟨⟨(R u44 Z584 44),(R Z4984 u76 76),(R u44 Z584 44),(R u44 Z584 44)⟩,⟨Z1496,(R Z6075 u40 40),Z1496,Z1496⟩,⟨(R u113 Z2624 113),(R (R Z7128 u34 34) u35 35),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3688,(R Z7816 u52 52),Z3688,Z3688⟩⟩,⟨⟨(R u15 Z761 15),Z5132,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1871,(R Z6350 u88 88),Z1871,Z1871⟩,⟨(R u49 Z2932 49),(R (R (R Z7255 u34 34) u82 82) u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z4006⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4734 u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1153,Z5449,Z1153,Z1153⟩,⟨Z2170,(R (R Z6643 u40 40) u52 52),Z2170,Z2170⟩,⟨(R Z3224 u118 118),(R (R (R Z7536 u35 35) u52 52) u88 88),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u65 Z437 65),Z4891,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1361,(R Z5659 u112 112),Z1361,Z1361⟩,⟨(R u102 Z2383 102),(R Z7016 u40 40),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3488,(R Z7651 u34 34),Z3488,Z3488⟩⟩,⟨⟨Z671,(R Z5029 u76 76),Z671,Z671⟩,⟨(R u86 Z1528 86),Z6139,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u49 Z2707 49),(R (R Z7170 u52 52) u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3758⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5183 u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1957 102),(R Z6398 u88 88),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2989 u60 60),(R Z7308 u88 88),(R Z2989 u60 60),(R Z2989 u60 60)⟩,(R Z4110 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4250,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z961,(R (R Z5231 u90 90) u112 112),Z961,Z961⟩,⟨Z2016,(R Z6507 u40 40),Z2016,Z2016⟩,⟨(R u127 Z3061 127),(R (R Z7404 u40 40) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z4769,(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨(R Z1204 u22 22),Z5502,(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨(R Z2240 u108 108),Z6889,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3260 127),(R (R Z7565 u52 52) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z483,(R Z4925 u76 76),Z483,Z483⟩,⟨Z1402,Z5751,Z1402,Z1402⟩,⟨(R u113 Z2525 113),(R Z7082 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3572,(R (R Z7716 u40 40) u118 118),Z3572,Z3572⟩⟩,⟨⟨Z714,Z5062,Z714,Z714⟩,⟨Z1627,(R (R Z6207 u40 40) u82 82),Z1627,Z1627⟩,⟨(R u63 Z2826 63),(R (R (R Z7213 u82 82) u88 88) u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3842⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4454 u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z1017 u68 68) u82 82) u88 88),Z5265,(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨Z2108,(R (R Z6559 u34 34) u52 52),Z2108,Z2108⟩,⟨Z3124,(R (R Z7499 u88 88) u118 118),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z331 79),Z4808,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1285 u90 90),(R Z5531 u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2319,(R Z6947 u88 88),Z2319,Z2319⟩,⟨Z3323,(R Z7593 u34 34),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z550 79),(R Z4963 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1468,(R Z5863 u112 112),Z1468,Z1468⟩,⟨(R u49 Z2548 49),Z7106,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3617,(R (R Z7776 u35 35) u40 40),Z3617,Z3617⟩⟩,⟨⟨(R u79 Z748 79),(R Z5102 u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1755 102),Z6270,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R Z2906 u118 118),(R Z7234 u82 82),(R Z2906 u118 118),(R Z2906 u118 118)⟩,Z3885⟩⟩,⟨⟨⟨(R u36 (R u4 Z159 4) 36),Z4638,(R u36 (R u4 Z159 4) 36),(R u36 (R u4 Z159 4) 36)⟩,⟨(R u86 Z1110 86),(R Z5424 u90 90),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u44 Z2139 44),(R Z6600 u35 35),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z3194,(R (R Z7520 u88 88) u118 118),Z3194,Z3194⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z4846,(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨Z1302,(R Z5578 u90 90),Z1302,Z1302⟩,⟨Z2355,(R Z6980 u118 118),Z2355,Z2355⟩,⟨Z3412,(R Z7631 u52 52),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z622 15),(R Z4991 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1501,(R Z6095 u118 118),Z1501,Z1501⟩,⟨(R u113 Z2635 113),(R (R Z7134 u34 34) u52 52),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3704,(R Z7822 u40 40),Z3704,Z3704⟩⟩,⟨⟨(R u15 Z765 15),Z5140,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1894 u38 38),(R (R Z6366 u35 35) u88 88),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2947 113),(R (R Z7264 u35 35) u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z4030⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4739 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1171,Z5457,Z1171,Z1171⟩,⟨Z2180,Z6659,Z2180,Z2180⟩,⟨(R Z3228 u118 118),(R Z7542 u88 88),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4900 u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1375,Z5692,Z1375,Z1375⟩,⟨(R Z2397 u112 112),(R Z7021 u40 40),(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨Z3495,Z7666,Z3495,Z3495⟩⟩,⟨⟨Z688,(R (R Z5038 u76 76) u112 112),Z688,Z688⟩,⟨Z1536,(R Z6160 u52 52),Z1536,Z1536⟩,⟨(R u113 Z2743 113),(R Z7176 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3763⟩,⟨⟨(R Z885 u22 22),Z5191,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u102 Z1965 102),(R Z6411 u34 34),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u124 Z2994 124),(R (R Z7317 u52 52) u88 88),(R u124 Z2994 124),(R u124 Z2994 124)⟩,Z4138⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4354 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z967,Z5236,Z967,Z967⟩,⟨Z2027,(R (R Z6536 u34 34) u35 35),Z2027,Z2027⟩,⟨(R u124 Z3101 124),(R Z7445 u34 34),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u102 Z288 102),Z4773,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1236,(R Z5509 u90 90),Z1236,Z1236⟩,⟨(R u44 Z2246 44),(R Z6898 u52 52),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u63 Z3267 63),(R Z7569 u35 35),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z503,(R Z4932 u76 76),Z503,Z503⟩,⟨Z1411,(R Z5839 u112 112),Z1411,Z1411⟩,⟨(R u113 Z2529 113),(R (R Z7086 u35 35) u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3582,(R (R (R Z7738 u34 34) u35 35) u52 52),Z3582,Z3582⟩⟩,⟨⟨Z718,(R Z5069 u112 112),Z718,Z718⟩,⟨Z1644,(R (R Z6223 u52 52) u82 82),Z1644,Z1644⟩,⟨(R u127 Z2841 127),(R (R Z7217 u34 34) u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3849⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4486,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1023,Z5295,Z1023,Z1023⟩,⟨Z2113,(R Z6566 u34 34),Z2113,Z2113⟩,⟨(R u127 Z3151 127),(R (R Z7503 u35 35) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4813 u90 90),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1290,(R (R Z5538 u90 90) u112 112),Z1290,Z1290⟩,⟨Z2339,(R Z6955 u88 88),Z2339,Z2339⟩,⟨Z3353,(R (R Z7598 u35 35) u40 40),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4968 u76 76) u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1478,Z6031,Z1478,Z1478⟩,⟨(R u113 Z2575 113),(R Z7111 u40 40),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3661,(R (R Z7792 u35 35) u118 118),Z3661,Z3661⟩⟩,⟨⟨(R u79 Z752 79),(R Z5110 u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1808,(R Z6282 u52 52),Z1808,Z1808⟩,⟨(R Z2910 u88 88),(R (R Z7238 u34 34) u82 82),(R Z2910 u88 88),(R Z2910 u88 88)⟩,Z3943⟩⟩,⟨⟨⟨Z194,Z4682,Z194,Z194⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R Z5428 u90 90),(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨Z2146,Z6616,Z2146,Z2146⟩,⟨Z3200,(R (R (R Z7524 u34 34) u40 40) u88 88),Z3200,Z3200⟩⟩,⟨⟨(R (R Z405 u68 68) u88 88),Z4856,(R (R Z405 u68 68) u88 88),(R (R Z405 u68 68) u88 88)⟩,⟨Z1306,(R Z5585 u90 90),Z1306,Z1306⟩,⟨Z2364,(R (R Z6994 u34 34) u40 40),Z2364,Z2364⟩,⟨Z3452,Z7639,Z3452,Z3452⟩⟩,⟨⟨(R u79 Z647 79),(R Z5001 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1507,Z6106,Z1507,Z1507⟩,⟨(R u124 Z2682 124),(R Z7149 u52 52),(R u124 Z2682 124),(R u124 Z2682 124)⟩,⟨Z3735,(R (R (R Z7830 u40 40) u52 52) u118 118),Z3735,Z3735⟩⟩,⟨⟨(R u79 Z786 79),Z5145,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1901 102),(R (R Z6375 u40 40) u88 88),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2956 113),(R (R (R Z7275 u40 40) u52 52) u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R Z4054 u76 76)⟩⟩,⟨⟨⟨Z247,(R Z4746 u76 76),Z247,Z247⟩,⟨(R Z1180 u88 88),Z5461,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2184 u108 108),Z6672,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3248 127),(R (R Z7546 u40 40) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z455,(R (R Z4907 u76 76) u90 90),Z455,Z455⟩,⟨Z1387,(R Z5704 u112 112),Z1387,Z1387⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7039 u82 82) u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3517,Z7684,Z3517,Z3517⟩⟩,⟨⟨Z692,(R (R Z5043 u76 76) u112 112),Z692,Z692⟩,⟨(R Z1549 u90 90),(R Z6170 u82 82),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨Z2755,(R (R Z7185 u52 52) u82 82),Z2755,Z2755⟩,Z3774⟩,⟨⟨(R Z889 u22 22),Z5211,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R (R u102 Z1974 102) u118 118),(R Z6444 u118 118),(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,⟨(R u124 Z3005 124),(R Z7341 u118 118),(R u124 Z3005 124),(R u124 Z3005 124)⟩,Z4170⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4371 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z973 4),Z5247,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u102 Z2060 102),(R (R Z6542 u34 34) u40 40),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u124 Z3112 124),(R (R Z7471 u40 40) u52 52),(R u124 Z3112 124),(R u124 Z3112 124)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),(R Z4780 u112 112),(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1259,(R (R Z5517 u90 90) u112 112),Z1259,Z1259⟩,⟨(R u44 (R u36 Z2253 36) 44),(R Z6905 u82 82),(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨(R u63 Z3274 63),Z7577,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z4952 u76 76) u90 90),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u124 Z1427 124),Z5844,(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R u113 Z2533 113),(R (R Z7093 u88 88) u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3593,(R (R (R Z7751 u34 34) u40 40) u52 52),Z3593,Z3593⟩⟩,⟨⟨Z723,Z5090,Z723,Z723⟩,⟨(R Z1656 u88 88),(R Z6232 u82 82),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u127 Z2850 127),(R (R Z7224 u52 52) u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4510,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1048 u22 22),(R Z5303 u112 112),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2125,(R (R Z6575 u35 35) u40 40),Z2125,Z2125⟩,⟨(R u127 Z3162 127),(R Z7508 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z349,(R (R Z4822 u90 90) u112 112),Z349,Z349⟩,⟨Z1294,(R Z5567 u90 90),Z1294,Z1294⟩,⟨Z2344,(R Z6961 u34 34),Z2344,Z2344⟩,⟨Z3375,Z7611,Z3375,Z3375⟩⟩,⟨⟨(R u4 Z579 4),(R (R (R Z4975 u76 76) u90 90) u112 112),(R u4 Z579 4),(R u4 Z579 4)⟩,⟨Z1491,(R Z6062 u34 34),Z1491,Z1491⟩,⟨(R u49 Z2609 49),(R Z7118 u34 34),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3680,(R (R Z7801 u40 40) u118 118),Z3680,Z3680⟩⟩,⟨⟨(R u79 Z757 79),Z5116,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1813 u100 100),(R Z6311 u34 34),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2921 49),(R Z7247 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3982⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4710 u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1135,(R Z5439 u112 112),Z1135,Z1135⟩,⟨Z2155,Z6627,Z2155,Z2155⟩,⟨Z3213,(R (R (R Z7529 u34 34) u88 88) u118 118),Z3213,Z3213⟩⟩,⟨⟨(R u1 Z414 1),(R Z4885 u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1341,(R Z5634 u112 112),Z1341,Z1341⟩,⟨(R u102 Z2379 102),(R Z7005 u35 35),(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨Z3462,(R (R Z7645 u34 34) u40 40),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z658 79),(R Z5007 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1516,Z6124,Z1516,Z1516⟩,⟨(R u124 Z2691 124),(R (R Z7156 u40 40) u118 118),(R u124 Z2691 124),(R u124 Z2691 124)⟩,⟨Z3746,(R (R Z7840 u52 52) u118 118),Z3746,Z3746⟩⟩,⟨⟨Z811,(R Z5174 u112 112),Z811,Z811⟩,⟨(R u102 Z1951 102),(R (R Z6390 u52 52) u88 88),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2984,(R Z7289 u82 82),Z2984,Z2984⟩,(R Z4078 u76 76)⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),Z4751,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1189,Z5489,Z1189,Z1189⟩,⟨(R Z2188 u108 108),(R (R Z6703 u52 52) u118 118),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u127 Z3252 127),(R (R Z7551 u40 40) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z470,(R Z4915 u76 76),Z470,Z470⟩,⟨Z1392,(R Z5734 u112 112),Z1392,Z1392⟩,⟨(R Z2478 u40 40),(R (R Z7043 u34 34) u82 82),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3536,(R (R Z7688 u34 34) u35 35),Z3536,Z3536⟩⟩,⟨⟨Z702,(R Z5050 u76 76),Z702,Z702⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6184 u82 82),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R Z7203 u82 82) u88 88),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3816⟩,⟨⟨Z938,(R Z5218 u112 112),Z938,Z938⟩,⟨(R Z2001 u40 40),(R Z6458 u35 35),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z3037 63),(R (R Z7355 u34 34) u40 40),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4194⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4230,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z950,(R Z5224 u90 90),Z950,Z950⟩,⟨Z2009,(R Z6486 u118 118),Z2009,Z2009⟩,⟨(R u127 (R u124 Z3051 124) 127),(R Z7392 u52 52),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R u102 Z277 102),Z4761,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1200,Z5496,Z1200,Z1200⟩,⟨(R Z2236 u108 108),(R Z6884 u82 82),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3257 127),(R (R Z7562 u88 88) u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z478,(R Z4922 u76 76),Z478,Z478⟩,⟨Z1397,(R Z5743 u112 112),Z1397,Z1397⟩,⟨(R u49 Z2515 49),(R Z7054 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3555,(R (R Z7702 u35 35) u52 52),Z3555,Z3555⟩⟩,⟨⟨Z709,(R Z5059 u90 90),Z709,Z709⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6200 u35 35) u82 82),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u63 Z2814 63),(R (R (R Z7208 u40 40) u82 82) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3830⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4418 u90 90),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z984 4),Z5261,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2104,(R Z6554 u34 34),Z2104,Z2104⟩,⟨(R u124 (R Z3121 u108 108) 124),(R (R Z7494 u40 40) u88 88),(R u124 (R Z3121 u108 108) 124),(R u124 (R Z3121 u108 108) 124)⟩⟩,⟨⟨(R u15 Z309 15),Z4802,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1280,(R Z5526 u90 90),Z1280,Z1280⟩,⟨Z2295,(R Z6929 u52 52),Z2295,Z2295⟩,⟨(R u127 (R u124 Z3297 124) 127),Z7587,(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4960 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1452,Z5856,Z1452,Z1452⟩,⟨(R u113 Z2540 113),(R Z7098 u35 35),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3614,(R Z7765 u34 34),Z3614,Z3614⟩⟩,⟨⟨(R u79 Z745 79),(R Z5098 u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6254 u34 34),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2883 u40 40),(R Z7230 u82 82),(R Z2883 u40 40),(R Z2883 u40 40)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4550,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u86 Z1058 86),(R Z5418 u90 90),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2135,(R (R Z6592 u35 35) u52 52),Z2135,Z2135⟩,⟨Z3175,(R (R Z7515 u40 40) u88 88),Z3175,Z3175⟩⟩,⟨⟨(R Z377 u40 40),(R Z4834 u112 112),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨Z1299,(R Z5574 u90 90),Z1299,Z1299⟩,⟨Z2351,(R Z6972 u34 34),Z2351,Z2351⟩,⟨Z3393,(R Z7617 u40 40),Z3393,Z3393⟩⟩,⟨⟨(R u44 (R u4 Z585 4) 44),(R Z4985 u76 76),(R u44 (R u4 Z585 4) 44),(R u44 (R u4 Z585 4) 44)⟩,⟨Z1497,Z6087,Z1497,Z1497⟩,⟨(R u113 Z2632 113),(R (R Z7130 u34 34) u40 40),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3697,(R Z7819 u40 40),Z3697,Z3697⟩⟩,⟨⟨(R u15 Z762 15),(R Z5134 u112 112),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1886,(R Z6354 u88 88),Z1886,Z1886⟩,⟨(R u113 Z2940 113),(R (R Z7256 u34 34) u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z4018⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4736 u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1154,(R Z5450 u112 112),Z1154,Z1154⟩,⟨Z2171,(R (R Z6644 u40 40) u52 52),Z2171,Z2171⟩,⟨(R Z3225 u118 118),(R (R (R Z7537 u35 35) u88 88) u118 118),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4894 u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1364,Z5660,Z1364,Z1364⟩,⟨(R u102 Z2391 102),(R Z7018 u40 40),(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨Z3489,(R (R Z7658 u35 35) u118 118),Z3489,Z3489⟩⟩,⟨⟨Z680,(R (R Z5032 u76 76) u112 112),Z680,Z680⟩,⟨Z1530,(R Z6143 u40 40),Z1530,Z1530⟩,⟨(R u49 Z2719 49),(R Z7171 u52 52),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3759⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5186,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1959 102),(R Z6399 u88 88),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2990,(R (R Z7310 u34 34) u88 88),Z2990,Z2990⟩,(R Z4118 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4313 u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z964,(R Z5232 u90 90),Z964,Z964⟩,⟨Z2022,(R Z6524 u52 52),Z2022,Z2022⟩,⟨(R u127 Z3062 127),(R Z7407 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u86 Z285 86),(R Z4770 u90 90),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R Z1205 u22 22),(R Z5503 u112 112),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2241,(R Z6891 u34 34),Z2241,Z2241⟩,⟨(R u127 Z3261 127),(R (R Z7566 u88 88) u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z484,(R Z4926 u76 76),Z484,Z484⟩,⟨Z1405,Z5818,Z1405,Z1405⟩,⟨(R u113 Z2526 113),(R Z7083 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3575,(R Z7717 u40 40),Z3575,Z3575⟩⟩,⟨⟨Z715,Z5066,Z715,Z715⟩,⟨Z1629,(R Z6212 u82 82),Z1629,Z1629⟩,⟨(R u127 Z2834 127),(R (R Z7214 u82 82) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3845⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4458,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1018 u82 82) u88 88),Z5267,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2109,(R (R Z6560 u34 34) u52 52),Z2109,Z2109⟩,⟨(R u63 Z3127 63),(R Z7500 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4809 u112 112),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1286 u90 90),(R Z5535 u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2328,(R Z6948 u88 88),Z2328,Z2328⟩,⟨Z3324,(R (R Z7594 u34 34) u52 52),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z551 79),(R Z4965 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1469,(R Z5865 u112 112),Z1469,Z1469⟩,⟨(R u49 Z2550 49),Z7107,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3618,(R (R Z7778 u35 35) u40 40),Z3618,Z3618⟩⟩,⟨⟨(R u79 Z749 79),(R Z5103 u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 Z1756 102),Z6272,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R (R Z2907 u88 88) u118 118),(R (R Z7235 u52 52) u82 82),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩,Z3886⟩⟩,⟨⟨⟨(R u36 (R u4 Z160 4) 36),Z4646,(R u36 (R u4 Z160 4) 36),(R u36 (R u4 Z160 4) 36)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R Z5425 u90 90),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨(R u44 Z2140 44),(R Z6603 u40 40),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3195,(R Z7521 u88 88),Z3195,Z3195⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),Z4852,(R (R Z402 u68 68) u88 88),(R (R Z402 u68 68) u88 88)⟩,⟨Z1303,(R Z5580 u90 90),Z1303,Z1303⟩,⟨Z2358,Z6981,Z2358,Z2358⟩,⟨Z3417,(R Z7632 u118 118),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z634 15),(R Z4995 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1503,Z6099,Z1503,Z1503⟩,⟨(R u113 Z2636 113),(R Z7136 u34 34),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3726,(R (R Z7827 u40 40) u52 52),Z3726,Z3726⟩⟩,⟨⟨(R u15 Z766 15),Z5141,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1896 u38 38),(R (R Z6368 u35 35) u88 88),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2952 113),(R (R Z7265 u40 40) u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R Z4034 u112 112)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4740 u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1176 u88 88),Z5458,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2181,(R Z6664 u52 52),Z2181,Z2181⟩,⟨(R Z3229 u118 118),(R (R Z7543 u52 52) u88 88),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u65 Z449 65),Z4902,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1376,(R Z5694 u112 112),Z1376,Z1376⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7031 u52 52),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3496,(R Z7669 u40 40),Z3496,Z3496⟩⟩,⟨⟨Z689,(R Z5039 u76 76),Z689,Z689⟩,⟨(R u86 Z1540 86),(R Z6163 u118 118),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u113 Z2744 113),(R (R Z7178 u34 34) u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3764⟩,⟨⟨(R Z886 u22 22),(R Z5208 u90 90),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨(R u102 Z1968 102),(R Z6416 u35 35),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2997,(R (R Z7318 u88 88) u118 118),Z2997,Z2997⟩,Z4142⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4357,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z969,Z5240,Z969,Z969⟩,⟨Z2028,(R Z6537 u34 34),Z2028,Z2028⟩,⟨(R u124 Z3106 124),(R (R Z7446 u34 34) u40 40),(R u124 Z3106 124),(R u124 Z3106 124)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z4777,(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨Z1241,(R Z5510 u90 90),Z1241,Z1241⟩,⟨(R u44 (R u36 Z2247 36) 44),Z6900,(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨(R u63 Z3268 63),(R Z7571 u40 40),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4933 u76 76) u112 112),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R Z1418 u60 60),Z5840,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u113 Z2530 113),(R (R Z7088 u40 40) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3585,(R (R Z7740 u34 34) u35 35),Z3585,Z3585⟩⟩,⟨⟨Z719,Z5070,Z719,Z719⟩,⟨Z1645,(R (R Z6224 u52 52) u82 82),Z1645,Z1645⟩,⟨(R u127 Z2846 127),(R (R Z7218 u35 35) u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3854⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z4494,(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨Z1037,Z5297,Z1037,Z1037⟩,⟨Z2115,(R Z6567 u34 34),Z2115,Z2115⟩,⟨(R u127 Z3152 127),(R Z7504 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4815 u90 90),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1291,(R Z5539 u90 90),Z1291,Z1291⟩,⟨Z2340,(R (R Z6957 u88 88) u118 118),Z2340,Z2340⟩,⟨Z3357,(R (R Z7602 u35 35) u52 52),Z3357,Z3357⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4972 u76 76) u90 90),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1479,(R Z6046 u88 88),Z1479,Z1479⟩,⟨(R (R Z2593 u82 82) u118 118),Z7114,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3665,(R (R (R Z7794 u35 35) u52 52) u118 118),Z3665,Z3665⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5111 u90 90) u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1809,(R Z6288 u118 118),Z1809,Z1809⟩,⟨(R (R Z2911 u88 88) u118 118),(R (R Z7241 u40 40) u82 82),(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩,(R Z3959 u112 112)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4694 u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R Z5430 u90 90),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118)⟩,⟨(R u44 Z2148 44),(R Z6619 u52 52),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z3201,(R (R Z7525 u34 34) u88 88),Z3201,Z3201⟩⟩,⟨⟨Z406,Z4858,Z406,Z406⟩,⟨Z1307,Z5601,Z1307,Z1307⟩,⟨Z2367,(R (R Z6999 u34 34) u118 118),Z2367,Z2367⟩,⟨Z3456,Z7642,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z648 79),(R Z5004 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1510,(R Z6114 u88 88),Z1510,Z1510⟩,⟨(R u124 Z2684 124),Z7151,(R u124 Z2684 124),(R u124 Z2684 124)⟩,⟨Z3742,(R (R Z7831 u40 40) u52 52),Z3742,Z3742⟩⟩,⟨⟨(R u79 Z787 79),Z5147,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1905 102),(R (R Z6376 u40 40) u88 88),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2958 113),(R (R (R Z7276 u40 40) u82 82) u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z4062 u76 76)⟩⟩,⟨⟨⟨Z249,(R (R Z4747 u76 76) u112 112),Z249,Z249⟩,⟨Z1181,Z5463,Z1181,Z1181⟩,⟨(R Z2185 u108 108),(R Z6692 u52 52),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u127 Z3249 127),(R (R Z7548 u40 40) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z459,(R Z4908 u76 76),Z459,Z459⟩,⟨Z1388,Z5706,Z1388,Z1388⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7040 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3519,(R (R Z7685 u52 52) u118 118),Z3519,Z3519⟩⟩,⟨⟨Z694,(R Z5044 u76 76),Z694,Z694⟩,⟨Z1553,(R Z6172 u82 82),Z1553,Z1553⟩,⟨(R Z2774 u38 38),(R (R Z7186 u82 82) u118 118),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3810⟩,⟨⟨Z917,Z5214,Z917,Z917⟩,⟨(R (R u102 Z1975 102) u118 118),Z6448,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨Z3008,Z7342,Z3008,Z3008⟩,(R Z4174 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4378 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z976 4),Z5251,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u102 Z2072 102),(R (R Z6543 u34 34) u40 40),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u124 Z3115 124),(R (R Z7472 u40 40) u118 118),(R u124 Z3115 124),(R u124 Z3115 124)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z4781,(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1260,(R Z5518 u90 90),Z1260,Z1260⟩,⟨(R u44 Z2255 44),(R (R Z6907 u34 34) u82 82),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u127 (R u124 Z3291 124) 127),(R Z7578 u34 34),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4954 u76 76),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u124 Z1429 124),Z5846,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u113 Z2534 113),(R Z7094 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3595,(R (R (R Z7752 u34 34) u40 40) u118 118),Z3595,Z3595⟩⟩,⟨⟨(R u15 Z741 15),Z5091,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1657 u88 88),(R Z6238 u88 88),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u127 Z2852 127),(R Z7226 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4522,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u86 Z1051 86),Z5306,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2130,(R (R Z6576 u35 35) u40 40),Z2130,Z2130⟩,⟨(R u127 Z3163 127),(R (R Z7509 u52 52) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z353,(R Z4823 u90 90),Z353,Z353⟩,⟨Z1295,(R (R Z5568 u90 90) u112 112),Z1295,Z1295⟩,⟨Z2345,(R Z6964 u40 40),Z2345,Z2345⟩,⟨Z3376,(R Z7612 u40 40),Z3376,Z3376⟩⟩,⟨⟨(R u44 (R u4 Z580 4) 44),(R (R Z4976 u76 76) u90 90),(R u44 (R u4 Z580 4) 44),(R u44 (R u4 Z580 4) 44)⟩,⟨Z1493,(R Z6063 u34 34),Z1493,Z1493⟩,⟨(R u113 Z2621 113),(R Z7121 u40 40),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3682,(R Z7802 u40 40),Z3682,Z3682⟩⟩,⟨⟨Z758,Z5120,Z758,Z758⟩,⟨(R Z1814 u100 100),(R Z6316 u35 35),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2926 49),(R (R (R Z7248 u34 34) u35 35) u82 82),(R u49 Z2926 49),(R u49 Z2926 49)⟩,(R Z3994 u90 90)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4718 u112 112),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1136,Z5443,Z1136,Z1136⟩,⟨Z2167,(R Z6631 u40 40),Z2167,Z2167⟩,⟨Z3216,(R (R Z7530 u34 34) u88 88),Z3216,Z3216⟩⟩,⟨⟨(R u1 Z415 1),Z4886,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1343,(R Z5639 u112 112),Z1343,Z1343⟩,⟨Z2380,(R (R Z7006 u35 35) u52 52),Z2380,Z2380⟩,⟨Z3464,(R Z7646 u34 34),Z3464,Z3464⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5008 u76 76) u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1519,(R Z6130 u34 34),Z1519,Z1519⟩,⟨(R Z2696 u100 100),(R Z7157 u40 40),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3747,(R (R Z7849 u52 52) u118 118),Z3747,Z3747⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5175,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1952 102),(R (R Z6392 u52 52) u88 88),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R Z2986 u60 60),(R (R (R Z7290 u52 52) u82 82) u118 118),(R Z2986 u60 60),(R Z2986 u60 60)⟩,(R Z4098 u76 76)⟩⟩,⟨⟨⟨(R (R Z271 u22 22) u38 38),Z4753,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1190,(R Z5490 u112 112),Z1190,Z1190⟩,⟨Z2189,(R (R Z6704 u52 52) u118 118),Z2189,Z2189⟩,⟨(R u127 Z3253 127),(R Z7553 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z471,(R Z4916 u76 76),Z471,Z471⟩,⟨Z1393,Z5735,Z1393,Z1393⟩,⟨(R u49 Z2509 49),(R (R Z7044 u35 35) u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3542,(R (R Z7690 u34 34) u40 40),Z3542,Z3542⟩⟩,⟨⟨Z703,(R (R Z5051 u76 76) u112 112),Z703,Z703⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6186 u82 82),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z7204 u82 82) u88 88),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3817⟩,⟨⟨Z939,Z5219,Z939,Z939⟩,⟨(R (R Z2002 u35 35) u40 40),(R Z6460 u35 35),(R (R Z2002 u35 35) u40 40),(R (R Z2002 u35 35) u40 40)⟩,⟨(R Z3042 u60 60),(R Z7361 u34 34),(R Z3042 u60 60),(R Z3042 u60 60)⟩,(R Z4198 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28840 ok28840)
