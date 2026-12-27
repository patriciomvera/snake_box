import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def s31582 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342701) (lf 57349) (lf 57349)) (node (lf 96218610196615) (lf 7896161305839299887120) (lf 96218610196615) (lf 96218610196615)) (node (lf 113813078204559) (lf 13825343566) (lf 113813078204559) (lf 113813078204559)) (node (lf 16443662515) (lf 114358336749576) (lf 16443662515) (lf 16443662515))) (node (node (lf 11342520453) (lf 119859854393368) (lf 11342520453) (lf 11342520453)) (node (lf 26941189349391) (lf 119852807749656) (lf 26941189349391) (lf 26941189349391)) (node (lf 1098999269653364884) (lf 1117015860944044096) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9298289549712696230074) (lf 891802890870849572) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 936836693155233932) (lf 107214598045750) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 9076653868811560468630) (lf 981901273039798300) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139103322218715) (lf 12818939916) (lf 139103322218715) (lf 139103322218715)) (node (lf 8658067521) (lf 1062952873400696880) (lf 8658067521) (lf 8658067521))) (node (node (lf 85835946946058649289785356) (lf 136352529055856) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 96718788228421268288241696) (lf 1008898683024703528) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1958119) (lf 13959299135) (lf 1958119) (lf 1958119)) (node (lf 3244337) (lf 115462680232016) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597575) (lf 3539321) (lf 1597575) (lf 1597575)) (node (lf 26940786663433) (lf 4295196696) (lf 26940786663433) (lf 26940786663433)) (node (lf 6510223377) (lf 138553095848026) (lf 6510223377) (lf 6510223377)) (node (lf 139104933028069) (lf 990868890009862156) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 13624369291) (lf 116561319460892) (lf 13624369291) (lf 13624369291)) (node (lf 35737416622121) (lf 1135023662652096536) (lf 35737416622121) (lf 35737416622121)) (node (lf 8120885333) (lf 8265123242996786741326) (lf 8120885333) (lf 8120885333)) (node (lf 139105067245757) (lf 129753378816036) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1220629) (lf 1116999922454822970) (lf 1220629) (lf 1220629)) (node (lf 136351858475176) (lf 6862972514117985091624) (lf 136351858475176) (lf 136351858475176)) (node (lf 1827023) (lf 12819136548) (lf 1827023) (lf 1827023)) (node (lf 3293443) (lf 108863597101106) (lf 3293443) (lf 3293443))) (node (node (lf 1564833) (lf 954842291477118992) (lf 1564833) (lf 1564833)) (node (lf 15503843527) (lf 954858784151830574) (lf 15503843527) (lf 15503843527)) (node (lf 1925227) (lf 16376389748) (lf 1925227) (lf 1925227)) (lf 3440961))) (node (node (node (lf 11074084997) (lf 107212047613968) (lf 11074084997) (lf 11074084997)) (node (lf 12416524425) (lf 1134999473395925016) (lf 12416524425) (lf 12416524425)) (node (lf 120410953392339) (lf 927843783054721082) (lf 120410953392339) (lf 120410953392339)) (node (lf 16712130791) (lf 6789140490831622602772) (lf 16712130791) (lf 16712130791))) (node (node (lf 5301723143) (lf 95668450885678) (lf 5301723143) (lf 5301723143)) (node (lf 11289920813158002606098) (lf 1134999473395925020) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 104576584825608357357961242) (lf 9150593983432754987092) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445872513900345000124) (lf 114360350015526) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 5838921751) (lf 113260637323342) (lf 5838921751) (lf 5838921751)) (node (lf 138001394393267) (lf 7822239234749645635624) (lf 138001394393267) (lf 138001394393267)) (node (lf 942183) (lf 105015977410608) (lf 942183) (lf 942183)) (node (lf 3326229) (lf 129754720993336) (lf 3326229) (lf 3326229))) (node (node (lf 2214797329) (lf 7895990169053459496976) (lf 2214797329) (lf 2214797329)) (node (lf 120410416439435) (lf 9150548926545760272430) (lf 120410416439435) (lf 120410416439435)) (node (lf 16980484331) (lf 6936642379230459625480) (lf 16980484331) (lf 16980484331)) (lf 3359055))) (node (node (node (lf 11208417415) (lf 107212048302096) (lf 11208417415) (lf 11208417415)) (node (lf 11476967565) (lf 15033171992) (lf 11476967565) (lf 11476967565)) (node (lf 6241820755) (lf 981897974504865856) (lf 6241820755) (lf 6241820755)) (node (lf 141303956283577) (lf 114359142055956) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 44533509398541) (lf 1597504) (lf 44533509398541) (lf 44533509398541)) (node (lf 93696104730989123407855638) (lf 100059853537308) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332555816989) (lf 1117015860944175200) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105583) (lf 120957688315946) (lf 2105583) (lf 2105583))) (node (node (lf 3959660571) (lf 117660831318102) (lf 3959660571) (lf 3959660571)) (node (lf 1423205656265465914) (lf 927833889731887144) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1990851) (lf 12348809272) (lf 1990851) (lf 1990851)) (node (lf 3260709) (lf 7748524327043827548220) (lf 3260709) (lf 3260709))) (node (node (lf 1351717) (lf 837748699823554576) (lf 1351717) (lf 1351717)) (node (lf 7315529741) (lf 123157785346106) (lf 7315529741) (lf 7315529741)) (node (lf 62129722499121) (lf 846751500763267080) (lf 62129722499121) (lf 62129722499121)) (lf 3391835)))) (node (node (node (node (lf 90119) (lf 3482023) (lf 90119) (lf 90119)) (node (lf 100617059360903) (lf 8265105194513416765456) (lf 100617059360903) (lf 100617059360903)) (node (lf 8191291231262545068174) (lf 119860995244116) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16846315699) (lf 6051198665889813790732) (lf 16846315699) (lf 16846315699))) (node (node (lf 2885787659) (lf 13087146008) (lf 2885787659) (lf 2885787659)) (node (lf 61026049810471) (lf 138546787123224) (lf 61026049810471) (lf 61026049810471)) (node (lf 1761367) (lf 1135043453861691456) (lf 1761367) (lf 1761367)) (node (lf 68727329366109) (lf 97867541135396) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3422724115) (lf 1008913531129298998) (lf 3422724115) (lf 3422724115)) (node (lf 66524816023607) (lf 1135023662652096540) (lf 66524816023607) (lf 66524816023607)) (node (lf 1135030266232520916) (lf 1062954524816015372) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 8657969249) (lf 14764703792) (lf 8657969249) (lf 8657969249))) (node (node (lf 85837127663780156267462668) (lf 783705503086870544) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 581699) (lf 1134999473396514856) (lf 581699) (lf 581699)) (node (lf 16040911047) (lf 14093533247) (lf 16040911047) (lf 16040911047)) (node (lf 3309875) (lf 120960372670546) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1335443) (lf 3391869) (lf 1335443) (lf 1335443)) (node (lf 31338833158153) (lf 138546786828312) (lf 31338833158153) (lf 31338833158153)) (node (lf 15101206735) (lf 16643981424) (lf 15101206735) (lf 15101206735)) (node (lf 9298276040563618513108) (lf 7674692288364302270476) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 15944059559947) (lf 123158389325852) (lf 15944059559947) (lf 15944059559947)) (node (lf 62126769446959) (lf 1117010363385823256) (lf 62126769446959) (lf 62126769446959)) (node (lf 8120885273) (lf 1008919573745631310) (lf 8120885273) (lf 8120885273)) (node (lf 141304224719085) (lf 846767993437683750) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10182981044251920580612) (lf 123156241842240) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16644513960) (lf 783718701655769128) (lf 16644513960) (lf 16644513960)) (node (lf 123709890896033) (lf 105014500917286) (lf 123709890896033) (lf 123709890896033)) (node (lf 3260681) (lf 120958225186866) (lf 3260681) (lf 3260681))) (node (node (lf 1564827) (lf 756683906530738192) (lf 1564827) (lf 1564827)) (node (lf 127008023109831) (lf 1116988373153087534) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846266603) (lf 990906273606893648) (lf 16846266603) (lf 16846266603)) (lf 3547567))) (node (node (node (lf 738671712145571973) (lf 13087408144) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 10994736874783047434250) (lf 954858784151683096) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 120410819158163) (lf 102262098100282) (lf 120410819158163) (lf 120410819158163)) (node (lf 16577880247) (lf 846758097833033748) (lf 16577880247) (lf 16577880247))) (node (node (lf 11745239183) (lf 954870335063883822) (lf 11745239183) (lf 11745239183)) (node (lf 133602945163411) (lf 954858784151683100) (lf 133602945163411) (lf 133602945163411)) (node (lf 121510733439131) (lf 8265123247394833252438) (lf 121510733439131) (lf 121510733439131)) (node (lf 1056891) (lf 134151559610406) (lf 1056891) (lf 1056891))) (node (node (lf 14429642887) (lf 1135020368882270286) (lf 14429642887) (lf 14429642887)) (node (lf 138001260109995) (lf 837761893963087912) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892581) (lf 111057050353712) (lf 1892581) (lf 1892581)) (node (lf 3473693) (lf 8707800052675719594040) (lf 3473693) (lf 3473693))) (node (node (lf 6509830161) (lf 100065222246416) (lf 6509830161) (lf 6509830161)) (node (lf 981897982089117834) (lf 1116988373153480750) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7584211047) (lf 738665108900970504) (lf 7584211047) (lf 7584211047)) (lf 3539279))) (node (node (node (lf 1122313) (lf 107214061027352) (lf 1122313) (lf 1122313)) (node (lf 15906201741) (lf 100059853537304) (lf 15906201741) (lf 15906201741)) (node (lf 51132995624981) (lf 1135020364117164096) (lf 51132995624981) (lf 51132995624981)) (node (lf 8389615707) (lf 134150351650836) (lf 8389615707) (lf 8389615707))) (node (node (lf 82209907429028706310520840) (lf 14362894422) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 101717107957911) (lf 123151745286172) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725718605853) (lf 74773166424072) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056431) (lf 11945787440) (lf 2056431) (lf 2056431))) (node (node (lf 14698111123) (lf 1008926174237950042) (lf 14698111123) (lf 14698111123)) (node (lf 16912982202) (lf 8043735271623384268840) (lf 16912982202) (lf 16912982202)) (node (lf 7852630117) (lf 1098983324787834936) (lf 7852630117) (lf 7852630117)) (node (lf 3211559) (lf 8707800054874742849596) (lf 3211559) (lf 3211559))) (node (node (lf 1315106069256880132) (lf 981863889644290064) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1695823) (lf 13825065024) (lf 1695823) (lf 1695823)) (node (lf 111225898279995991998988336) (lf 6789203534629336137736) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3318163)))) (node (node (node (node (lf 1106053) (lf 3277173) (lf 1106053) (lf 1106053)) (node (lf 8486285992611741450374) (lf 8265123208911926280208) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1712209) (lf 138552693194836) (lf 1712209) (lf 1712209)) (node (lf 68727597867093) (lf 8117234002149041668108) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5033517067) (lf 92369915805724) (lf 5033517067) (lf 5033517067)) (node (lf 131403384971431) (lf 1008919572671741976) (lf 131403384971431) (lf 131403384971431)) (node (lf 5839052823) (lf 954876378217087054) (lf 5839052823) (lf 5839052823)) (node (lf 114852675792889672658419804) (lf 8707691955289546227748) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10403094675) (lf 1135014320695902262) (lf 10403094675) (lf 10403094675)) (node (lf 35737953443865) (lf 1008926169741606940) (lf 35737953443865) (lf 35737953443865)) (node (lf 1826911) (lf 9932890132) (lf 1826911) (lf 1826911)) (node (lf 17249050849) (lf 1062963868517138480) (lf 17249050849) (lf 17249050849))) (node (node (lf 778273) (lf 963849490866044944) (lf 778273) (lf 778273)) (node (lf 1663171) (lf 116559910174766) (lf 1663171) (lf 1663171)) (node (lf 2040039) (lf 14765514844) (lf 2040039) (lf 2040039)) (node (lf 3506487) (lf 134155183489116) (lf 3506487) (lf 3506487)))) (node (node (node (lf 872488965) (lf 3359103) (lf 872488965) (lf 872488965)) (node (lf 101716168335525) (lf 92363272028184) (lf 101716168335525) (lf 101716168335525)) (node (lf 123159329751184) (lf 954863182198341686) (lf 123159329751184) (lf 123159329751184)) (node (lf 1135041812513980628) (lf 115458116829196) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 9731940485) (lf 138551552344092) (lf 9731940485) (lf 9731940485)) (node (lf 62125695639569) (lf 136347495825432) (lf 62125695639569) (lf 62125695639569)) (node (lf 8120967193) (lf 9298276019115222040654) (lf 8120967193) (lf 8120967193)) (node (lf 141304224653501) (lf 6936777503711955402790) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 116558232961156) (lf 136352529055808) (lf 116558232961156) (lf 116558232961156)) (node (lf 67624059232307) (lf 113260972589096) (lf 67624059232307) (lf 67624059232307)) (node (lf 1013431976714698912) (lf 14966636582) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3375377) (lf 7674692312553558081592) (lf 3375377) (lf 3375377))) (node (node (lf 1564815) (lf 8043537100045640073232) (lf 1564815) (lf 1564815)) (node (lf 14027382921) (lf 9298086850338686091310) (lf 14027382921) (lf 14027382921)) (node (lf 16040943787) (lf 5460866824533992112136) (lf 16040943787) (lf 16040943787)) (lf 3260743))) (node (node (node (lf 4764803079) (lf 927848735286345744) (lf 4764803079) (lf 4764803079)) (node (lf 15772016811) (lf 1116988373152940056) (lf 15772016811) (lf 15772016811)) (node (lf 133605092909203) (lf 8265096210403906191418) (lf 133605092909203) (lf 133605092909203)) (node (lf 9150697582724241866934) (lf 97866467393556) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 11745222791) (lf 1008913530592428078) (lf 11745222791) (lf 11745222791)) (node (lf 1089971177395601554) (lf 13825064988) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 120410684874907) (lf 9150593984532266614870) (lf 120410684874907) (lf 120410684874907)) (node (lf 1007727) (lf 6936777505910978658346) (lf 1007727) (lf 1007727))) (node (node (lf 31337759301641) (lf 1008922877850550356) (lf 31337759301641) (lf 31337759301641)) (node (lf 9224227824150620029082) (lf 981877083783823400) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1876131) (lf 129755190755376) (lf 1876131) (lf 1876131)) (node (lf 3408159) (lf 111063291478076) (lf 3408159) (lf 3408159))) (node (node (lf 303139) (lf 116557896908816) (lf 303139) (lf 303139)) (node (lf 6241787979) (lf 117659958689846) (lf 6241787979) (lf 6241787979)) (node (lf 16040943823) (lf 7674584199774221926408) (lf 16040943823) (lf 16040943823)) (lf 3277139))) (node (node (node (lf 9740061028098481635332) (lf 107214866432024) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 15906349197) (lf 981884780365135896) (lf 15906349197) (lf 15906349197)) (node (lf 7852433429) (lf 116555749425216) (lf 7852433429) (lf 7852433429)) (node (lf 16980599019) (lf 91270471270436) (lf 16980599019) (lf 16980599019))) (node (node (lf 79724190736521) (lf 15033720928) (lf 79724190736521) (lf 79724190736521)) (node (lf 135802102669463) (lf 954876376337989660) (lf 135802102669463) (lf 135802102669463)) (node (lf 8389402717) (lf 14966390792) (lf 8389402717) (lf 8389402717)) (node (lf 2023615) (lf 909828284765110320) (lf 2023615) (lf 2023615))) (node (node (lf 981886983751221386) (lf 1117012567442522202) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 516151) (lf 9298113868637915480104) (lf 516151) (lf 516151)) (node (lf 2007269) (lf 1062954528037240892) (lf 2007269) (lf 2007269)) (node (lf 3162411) (lf 114362497499206) (lf 3162411) (lf 3162411))) (node (node (lf 1368103) (lf 1134986279256588304) (lf 1368103) (lf 1368103)) (node (lf 100949364644900102929465414) (lf 15033172032) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7852679251) (lf 101164197019656) (lf 7852679251) (lf 7852679251)) (lf 3473761)))) (node (node (node (node (lf 1597573) (lf 3424633) (lf 1597573) (lf 1597573)) (node (lf 26940786663461) (lf 1116971880479064080) (lf 26940786663461) (lf 26940786663461)) (node (lf 62128917192783) (lf 138552827412566) (lf 62128917192783) (lf 62128917192783)) (node (lf 13724936103172250566740) (lf 828739301008605196) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 13624254603) (lf 102265520603164) (lf 13624254603) (lf 13624254603)) (node (lf 1071961176664260774) (lf 963886874261880856) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1108007568553951382) (lf 8265105228598277226574) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 114852565098911132447113276) (lf 111061680865316) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14161207443) (lf 963877535123947578) (lf 14161207443) (lf 14161207443)) (node (lf 11511056563710617518104) (lf 136347495825436) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 778319) (lf 90166329212964) (lf 778319) (lf 778319)) (node (lf 3187075) (lf 1099008059235991600) (lf 3187075) (lf 3187075))) (node (node (lf 86441664369572614215221262) (lf 9663905808) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12027736546106338197510) (lf 136351119769646) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16711983273) (lf 15838576735) (lf 16711983273) (lf 16711983273)) (node (lf 3277117) (lf 8707809069770579001418) (lf 3277117) (lf 3277117)))) (node (node (node (lf 2483134469) (lf 3473791) (lf 2483134469) (lf 2483134469)) (node (lf 12416524455) (lf 981877083783626776) (lf 12416524455) (lf 12416524455)) (node (lf 102158438020456222141603906) (lf 8043708257722201391158) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8121147447) (lf 7453376395475658784780) (lf 8121147447) (lf 8121147447))) (node (node (lf 1140973575) (lf 1008898686447255592) (lf 1140973575) (lf 1140973575)) (node (lf 1466419) (lf 963862685005709340) (lf 1466419) (lf 1466419)) (node (lf 1794139) (lf 9150548947436481200212) (lf 1794139) (lf 1794139)) (node (lf 139104664395965) (lf 8707691956389057855526) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 14228299908) (lf 963883583041880142) (lf 14228299908) (lf 14228299908)) (node (lf 94905178124558541550665754) (lf 11275206696) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 843877) (lf 936842187357421610) (lf 843877) (lf 843877)) (node (lf 3178773) (lf 111063023042616) (lf 3178773) (lf 3178773))) (node (node (lf 2214830105) (lf 9297915697060171284496) (lf 2214830105) (lf 2214830105)) (node (lf 1663051) (lf 9150539919346505515054) (lf 1663051) (lf 1663051)) (node (lf 9224444023324234301610) (lf 6936606350433440595976) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3244363))) (node (node (node (lf 11208302727) (lf 981891930814890000) (lf 11208302727) (lf 11208302727)) (node (lf 102816082649227) (lf 13825064984) (lf 102816082649227) (lf 102816082649227)) (node (lf 8929188018558074372242) (lf 963872582355566650) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13872528070710259515448) (lf 103364025614356) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1187857) (lf 1135014320159031342) (lf 1187857) (lf 1187857)) (node (lf 31339772796967) (lf 15033171996) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956933029609626) (lf 9298276023513268551766) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 909407) (lf 103365502009386) (lf 909407) (lf 909407))) (node (node (lf 31338296188937) (lf 981902379597906006) (lf 31338296188937) (lf 31338296188937)) (node (lf 35738222026781) (lf 1134999473396121640) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892515) (lf 14966734898) (lf 1892515) (lf 1892515)) (node (lf 3522847) (lf 129754989428796) (lf 3522847) (lf 3522847))) (node (node (lf 1351843) (lf 9664593936) (lf 1351843) (lf 1351843)) (node (lf 6241738765) (lf 136351656640566) (lf 6241738765) (lf 6241738765)) (node (lf 16040714415) (lf 91268592222216) (lf 16040714415) (lf 16040714415)) (lf 3211609))) (node (node (node (lf 9731907719) (lf 113262784528408) (lf 9731907719) (lf 9731907719)) (node (lf 129754989936780) (lf 1135009369000722456) (lf 129754989936780) (lf 129754989936780)) (node (lf 134704470319253) (lf 1008923970718318656) (lf 134704470319253) (lf 134704470319253)) (node (lf 16846315707) (lf 801730896981262372) (lf 16846315707) (lf 16846315707))) (node (node (lf 114909770817677) (lf 16644333688) (lf 114909770817677) (lf 114909770817677)) (node (lf 7010591510958326464662) (lf 113257214492700) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6241820701) (lf 860280996711710732) (lf 6241820701) (lf 6241820701)) (node (lf 2105473) (lf 1098979471933243440) (lf 2105473) (lf 2105473))) (node (node (lf 33537050976269) (lf 1117015863829921888) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564847) (lf 9298122875837170237480) (lf 1564847) (lf 1564847)) (node (lf 16443547813) (lf 14966898758) (lf 16443547813) (lf 16443547813)) (node (lf 3326251) (lf 115462277578826) (lf 3326251) (lf 3326251))) (node (node (lf 88858040197222780681601030) (lf 8265069165716397735952) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 131405666967755) (lf 116562057658446) (lf 131405666967755) (lf 131405666967755)) (node (lf 7718199347) (lf 103363220307976) (lf 7718199347) (lf 7718199347)) (lf 3162467))))) (node (node (node (node (node (lf 90117) (lf 3285391) (lf 90117) (lf 90117)) (node (lf 127005338443943) (lf 954842293356625936) (lf 127005338443943) (lf 127005338443943)) (node (lf 131405532717199) (lf 136353267253326) (lf 131405532717199) (lf 131405532717199)) (node (lf 16577880275) (lf 120955406614536) (lf 16577880275) (lf 16577880275))) (node (node (lf 11342585993) (lf 123156241842200) (lf 11342585993) (lf 11342585993)) (node (lf 26941189316623) (lf 123151745286168) (lf 26941189316623) (lf 26941189316623)) (node (lf 134154714497172) (lf 1135030259721961536) (lf 134154714497172) (lf 134154714497172)) (node (lf 2072701) (lf 936838887815643172) (lf 2072701) (lf 2072701))) (node (node (lf 936836693155233928) (lf 927841589735833654) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1515577) (lf 1008922871206674460) (lf 1515577) (lf 1515577)) (node (lf 139103053766869) (lf 9396019212) (lf 139103053766869) (lf 139103053766869)) (node (lf 8658034801) (lf 1098981670956531760) (lf 8658034801) (lf 8658034801))) (node (node (lf 85837127537679366701088780) (lf 1135043458626453624) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 96718788228421268288176160) (lf 9150593959243499175976) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 2023655) (lf 13960208464) (lf 2023655) (lf 2023655)) (node (lf 3162419) (lf 120960238452816) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1204363) (lf 3187075) (lf 1204363) (lf 1204363)) (node (lf 31338833174537) (lf 116553869918232) (lf 31338833174537) (lf 31338833174537)) (node (lf 7583965201) (lf 15033303136) (lf 7583965201) (lf 7583965201)) (node (lf 139104933028053) (lf 101164465455116) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 13624500363) (lf 117660831105052) (lf 13624500363) (lf 13624500363)) (node (lf 26941189333009) (lf 981902372551442456) (lf 26941189333009) (lf 26941189333009)) (node (lf 5839167513) (lf 981897975981359182) (lf 5839167513) (lf 5839167513)) (node (lf 139105067180253) (lf 134151425392676) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 46731190542357) (lf 1135014320964337722) (lf 46731190542357) (lf 46731190542357)) (node (lf 16644513974) (lf 783718698434543656) (lf 16644513974) (lf 16644513974)) (node (lf 1843297) (lf 11006631972) (lf 1843297) (lf 1843297)) (node (lf 3326211) (lf 111062620389426) (lf 3326211) (lf 3326211))) (node (node (lf 1826977) (lf 963849490866077712) (lf 1826977) (lf 1826977)) (node (lf 13893165191) (lf 963865983540789294) (lf 13893165191) (lf 13893165191)) (node (lf 7315742763) (lf 936857586962661446) (lf 7315742763) (lf 7315742763)) (lf 3473729))) (node (node (node (lf 10000375941) (lf 878297594512916496) (lf 10000375941) (lf 10000375941)) (node (lf 828755251310133384) (lf 11677319192) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 133605092925651) (lf 954865381221597242) (lf 133605092925651) (lf 133605092925651)) (node (lf 16712130775) (lf 90169885884436) (lf 16712130775) (lf 16712130775))) (node (node (lf 5301985295) (lf 95662008434734) (lf 5301985295) (lf 5301985295)) (node (lf 11289920815357025861650) (lf 11677319196) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 104576584825608357357895706) (lf 9298167936022699835476) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445872513899808129212) (lf 115459861659686) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 12282159251) (lf 113262784806990) (lf 12282159251) (lf 12282159251)) (node (lf 138001394393259) (lf 819747498674798632) (lf 138001394393259) (lf 138001394393259)) (node (lf 942187) (lf 1564720) (lf 942187) (lf 942187)) (node (lf 3424537) (lf 134152767569976) (lf 3424537) (lf 3424537))) (node (node (lf 4362346521) (lf 8264925050528321617936) (lf 4362346521) (lf 4362346521)) (node (lf 129206509461643) (lf 8265123225404600696878) (lf 129206509461643) (lf 129206509461643)) (node (lf 16980484325) (lf 81372987424776) (lf 16980484325) (lf 16980484325)) (lf 3408207))) (node (node (node (lf 13355901063) (lf 1116999919636250640) (lf 13355901063) (lf 13355901063)) (node (lf 15906201765) (lf 917528) (lf 15906201765) (lf 15906201765)) (node (lf 7852433491) (lf 1008919572671742016) (lf 7852433491) (lf 7852433491)) (node (lf 16712114361) (lf 115458653700116) (lf 16712114361) (lf 16712114361))) (node (node (lf 26940249612297) (lf 13826023502) (lf 26940249612297) (lf 26940249612297)) (node (lf 93696104730989123407757334) (lf 954865381221548060) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6241869909) (lf 1135043453861691504) (lf 6241869909) (lf 6241869909)) (node (lf 2105567) (lf 8117504234619358806058) (lf 2105567) (lf 2105567))) (node (node (lf 6107144219) (lf 1117010366271782998) (lf 6107144219) (lf 6107144219)) (node (lf 1423205656064114716) (lf 9150512894450206359592) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 1990819) (lf 14966784056) (lf 1990819) (lf 1990819)) (node (lf 3309861) (lf 7748542341442337062972) (lf 3309861) (lf 3309861))) (node (node (lf 1315073083908046852) (lf 7822257235954015617040) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 7315628045) (lf 12483166266) (lf 7315628045) (lf 7315628045)) (node (lf 13577380161132323242064) (lf 9127198728) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3473755)))) (node (node (node (node (lf 155655) (lf 3506545) (lf 155655) (lf 155655)) (node (lf 127005875364007) (lf 963849492611383312) (lf 127005875364007) (lf 127005875364007)) (node (lf 8781650092566125297806) (lf 123159530176596) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16309182643) (lf 666609713886167052) (lf 16309182643) (lf 16309182643))) (node (node (lf 5033271307) (lf 136350381572120) (lf 5033271307) (lf 5033271307)) (node (lf 91277957943850287122169870) (lf 954876376337989656) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5839151175) (lf 7896161339924160348238) (lf 5839151175) (lf 5839151175)) (node (lf 68727329366077) (lf 6936804524210208047140) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 5570207763) (lf 100066497790006) (lf 5570207763) (lf 5570207763)) (node (lf 31339772715033) (lf 981902372551442460) (lf 31339772715033) (lf 31339772715033)) (node (lf 138553499295962) (lf 1098983321835044876) (lf 138553499295962) (lf 138553499295962)) (node (lf 8657969217) (lf 15838576688) (lf 8657969217) (lf 8657969217))) (node (node (lf 85837127663781805736230924) (lf 9663873040) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 614467) (lf 100067235512366) (lf 614467) (lf 614467)) (node (lf 16040911015) (lf 14094426194) (lf 16040911015) (lf 16040911015)) (node (lf 3326259) (lf 129756465823826) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1597587) (lf 3416479) (lf 1597587) (lf 1597587)) (node (lf 31339370061833) (lf 783718697226534936) (lf 31339370061833) (lf 31339370061833)) (node (lf 14027448465) (lf 16912449648) (lf 14027448465) (lf 14027448465)) (node (lf 1135043461982863588) (lf 108861046964236) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1946296333) (lf 10939662364) (lf 1946296333) (lf 1946296333)) (node (lf 62125695688721) (lf 1008926169741606936) (lf 62125695688721) (lf 62125695688721)) (node (lf 8120967253) (lf 9150593980134220103758) (lf 8120967253) (lf 8120967253)) (node (lf 141304224719069) (lf 11140464678) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10182981046450943836164) (lf 10939662400) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1531963) (lf 100066832859176) (lf 1531963) (lf 1531963)) (node (lf 141302345474209) (lf 860288695038050342) (lf 141302345474209) (lf 141302345474209)) (node (lf 3293449) (lf 134152364916786) (lf 3293449) (lf 3293449))) (node (node (lf 1826971) (lf 7600815242275805528080) (lf 1826971) (lf 1826971)) (node (lf 118211393151111) (lf 7822347324439237607470) (lf 118211393151111) (lf 118211393151111)) (node (lf 15906726091) (lf 1062963868517261392) (lf 15906726091) (lf 15906726091)) (lf 3162439))) (node (node (node (lf 1105927) (lf 878301992559493136) (lf 1105927) (lf 1105927)) (node (lf 10994736881380117200906) (lf 963865983540641816) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 133604958691475) (lf 1116994970222854202) (lf 133604958691475) (lf 133604958691475)) (node (lf 16577781975) (lf 9932505108) (lf 16577781975) (lf 16577781975))) (node (node (lf 13892722831) (lf 963877534318641198) (lf 13892722831) (lf 13892722831)) (node (lf 133603213598867) (lf 12214255644) (lf 133603213598867) (lf 133603213598867)) (node (lf 138003542139083) (lf 981902374027870294) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056879) (lf 846770192460939306) (lf 1056879) (lf 1056879))) (node (node (lf 14429905047) (lf 963886881576763476) (lf 14429905047) (lf 14429905047)) (node (lf 138001260109979) (lf 8264979106917989695528) (lf 138001260109979) (lf 138001260109979)) (node (lf 1925349) (lf 114362027737136) (lf 1925349) (lf 1925349)) (node (lf 3490077) (lf 9002947957855609290808) (lf 3490077) (lf 3490077))) (node (node (lf 6510092321) (lf 102264245534736) (lf 6510092321) (lf 6510092321)) (node (lf 1053955576127045770) (lf 102266795671606) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7584211023) (lf 6789140484234552836104) (lf 7584211023) (lf 7584211023)) (lf 3211601))) (node (node (node (lf 22541666230281) (lf 1335320) (lf 22541666230281) (lf 22541666230281)) (node (lf 12684927117) (lf 927841584031383576) (lf 12684927117) (lf 12684927117)) (node (lf 64327135158293) (lf 963886874261880896) (lf 64327135158293) (lf 64327135158293)) (node (lf 8389615675) (lf 7748569341049868779540) (lf 8389615675) (lf 8389615675))) (node (node (lf 82209907429036952849072140) (lf 14631067738) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 135802102669491) (lf 7516717084) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510321749) (lf 1004403881100640264) (lf 6510321749) (lf 6510321749)) (node (lf 2056383) (lf 936846584397054000) (lf 2056383) (lf 2056383))) (node (node (lf 12550627467) (lf 1008926176385433690) (lf 12550627467) (lf 12550627467)) (node (lf 1564735) (lf 8265096200508301541416) (lf 1564735) (lf 1564735)) (node (lf 7315693605) (lf 12819333180) (lf 7315693605) (lf 7315693605)) (node (lf 3227943) (lf 9002947960054632546364) (lf 3227943) (lf 3227943))) (node (node (lf 11342749829) (lf 1008885487811166224) (lf 11342749829) (lf 11342749829)) (node (lf 44535523139655) (lf 14227767360) (lf 44535523139655) (lf 44535523139655)) (node (lf 13577380161132323012656) (lf 97865662087176) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 3375457)))) (node (node (node (node (lf 1138821) (lf 3342709) (lf 1138821) (lf 1138821)) (node (lf 8486322021408760414342) (lf 1008885488885170192) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 6510223439) (lf 119861129461846) (lf 6510223439) (lf 6510223439)) (node (lf 13724936103172250681444) (lf 90169349013516) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 9597722763) (lf 1335324) (lf 9597722763) (lf 9597722763)) (node (lf 131403384971407) (lf 113257214492696) (lf 131403384971407) (lf 131403384971407)) (node (lf 135804116164807) (lf 9150539936938691559502) (lf 135804116164807) (lf 135804116164807)) (node (lf 114852675792889672658419772) (lf 103365099356196) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12013707411) (lf 102265520652346) (lf 12013707411) (lf 12013707411)) (node (lf 66524816023593) (lf 1135026961187029020) (lf 66524816023593) (lf 66524816023593)) (node (lf 794719) (lf 14966489108) (lf 794719) (lf 794719)) (node (lf 17249018081) (lf 1098992666072973360) (lf 17249018081) (lf 17249018081))) (node (node (lf 221199) (lf 1008885487810838544) (lf 221199) (lf 221199)) (node (lf 1728707) (lf 119858445107246) (lf 1728707) (lf 1728707)) (node (lf 16711999657) (lf 14764728412) (lf 16711999657) (lf 16711999657)) (node (lf 3277113) (lf 134156257230956) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1409359877) (lf 3383707) (lf 1409359877) (lf 1409359877)) (node (lf 92919941079177) (lf 927833887449874456) (lf 92919941079177) (lf 92919941079177)) (node (lf 1728595) (lf 981884780365217846) (lf 1728595) (lf 1728595)) (node (lf 1135043461982748884) (lf 120955675049996) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 79174300680324) (lf 783718705078321192) (lf 79174300680324) (lf 79174300680324)) (node (lf 62126769446929) (lf 11274616860) (lf 62126769446929) (lf 62126769446929)) (node (lf 1549304248956272724) (lf 8043744303011894837332) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 141304224522429) (lf 97867675353126) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 14228299922) (lf 954876381639639118) (lf 14228299922) (lf 14228299922)) (node (lf 32439015923739) (lf 116559507521576) (lf 32439015923739) (lf 32439015923739)) (node (lf 1153045214564941984) (lf 93464864096298) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3457297) (lf 8117414170323392626744) (lf 3457297) (lf 3457297))) (node (node (lf 1826959) (lf 8264898028930557345808) (lf 1826959) (lf 1826959)) (node (lf 1630345) (lf 7896161322331974303790) (lf 1630345) (lf 1630345)) (node (lf 16846250187) (lf 6051162634893771505672) (lf 16846250187) (lf 16846250187)) (lf 3293511))) (node (node (node (lf 4765048839) (lf 954852740864573456) (lf 4765048839) (lf 4765048839)) (node (lf 12550758539) (lf 12214255640) (lf 12550758539) (lf 12550758539)) (node (lf 133605361344659) (lf 954865383100809274) (lf 133605361344659) (lf 133605361344659)) (node (lf 2039929) (lf 6936804515414115024916) (lf 2039929) (lf 2039929))) (node (node (lf 13892706439) (lf 107214061568046) (lf 13892706439) (lf 13892706439)) (node (lf 1089973376418857106) (lf 14227767324) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 9224371956933029675210) (lf 9298167937122211463254) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1007711) (lf 97867943788586) (lf 1007711) (lf 1007711))) (node (node (lf 31337759285257) (lf 116561319690324) (lf 31337759285257) (lf 31337759285257)) (node (lf 9224227824150619963546) (lf 1008898681950699560) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925351) (lf 134153237332016) (lf 1925351) (lf 1925351)) (node (lf 3440927) (lf 114361826410556) (lf 3440927) (lf 3440927))) (node (node (lf 319523) (lf 117657408552976) (lf 319523) (lf 319523)) (node (lf 7315529803) (lf 119858981978166) (lf 7315529803) (lf 7315529803)) (node (lf 16040943791) (lf 8117306057544056471560) (lf 16040943791) (lf 16040943791)) (lf 3293523))) (node (node (node (lf 9740061028098951421958) (lf 10939269144) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 103365502861452) (lf 1008906378532012056) (lf 103365502861452) (lf 103365502861452)) (node (lf 64327672045589) (lf 1117009263874179136) (lf 64327672045589) (lf 64327672045589)) (node (lf 16980599003) (lf 7674593222366639472676) (lf 16980599003) (lf 16980599003))) (node (node (lf 114908697059469) (lf 15033172035) (lf 114908697059469) (lf 114908697059469)) (node (lf 100617327796375) (lf 963883575726948380) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510321693) (lf 936823495659749384) (lf 6510321693) (lf 6510321693)) (node (lf 1958111) (lf 936849882931986480) (lf 1958111) (lf 1958111))) (node (node (lf 33537051025421) (lf 1135026965952036954) (lf 33537051025421) (lf 33537051025421)) (node (lf 516143) (lf 8043744278822639026216) (lf 516143) (lf 516143)) (node (lf 1876133) (lf 1098983325056270396) (lf 1876133) (lf 1876133)) (node (lf 3195179) (lf 115462009143366) (lf 3195179) (lf 3195179))) (node (node (lf 30239724216359) (lf 7822347307946563190800) (lf 30239724216359) (lf 30239724216359)) (node (lf 100949364644900102929465358) (lf 917568) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7852679219) (lf 7674674271766769500168) (lf 7852679219) (lf 7852679219)) (lf 3490145)))) (node (node (node (node (lf 1138823) (lf 3449251) (lf 1138823) (lf 1138823)) (node (lf 31338833174565) (lf 92361661317144) (lf 31338833174565) (lf 31338833174565)) (node (lf 53331750412305) (lf 123159932829786) (lf 53331750412305) (lf 53331750412305)) (node (lf 139104933028083) (lf 846753699786522636) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 11476787339) (lf 10939269148) (lf 11476787339) (lf 11476787339)) (node (lf 1071961176664260750) (lf 1008922871206674456) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1108007568553853078) (lf 963883577471844430) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 114852675792886373586534460) (lf 114360215797796) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12013756563) (lf 1008908582051905594) (lf 12013756563) (lf 12013756563)) (node (lf 11511308769138242289688) (lf 1135043453861691420) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 1843423) (lf 860285396368900132) (lf 1843423) (lf 1843423)) (node (lf 3219847) (lf 101167015591986) (lf 3219847) (lf 3219847))) (node (node (lf 1319067) (lf 837748699420655632) (lf 1319067) (lf 1319067)) (node (lf 12027736550504384708614) (lf 138550143057966) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1876137) (lf 15839518828) (lf 1876137) (lf 1876137)) (node (lf 3350935) (lf 8117513262709334491216) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483200005) (lf 3506559) (lf 2483200005) (lf 2483200005)) (node (lf 11342766217) (lf 1008898681950502936) (lf 11342766217) (lf 11342766217)) (node (lf 102157552558725185994768402) (lf 9150512902146787754038) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7986798647) (lf 7748542315054057996300) (lf 7986798647) (lf 7986798647))) (node (node (lf 3154255887) (lf 92369916395560) (lf 3154255887) (lf 3154255887)) (node (lf 32439284424723) (lf 981877083783626780) (lf 32439284424723) (lf 32439284424723)) (node (lf 67626206978123) (lf 9298122900026426048596) (lf 67626206978123) (lf 67626206978123)) (node (lf 139104127525053) (lf 103365233573926) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1237015) (lf 981897979403911246) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550600218) (lf 136350717116456) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 876645) (lf 1062954526829281322) (lf 876645) (lf 876645)) (node (lf 3195157) (lf 114361557975096) (lf 3195157) (lf 3195157))) (node (node (lf 2214830097) (lf 95667175669776) (lf 2214830097) (lf 2214830097)) (node (lf 6107553867) (lf 9298113871936450363438) (lf 6107553867) (lf 6107553867)) (node (lf 1941613) (lf 76974940848136) (lf 1941613) (lf 1941613)) (lf 3342667))) (node (node (node (lf 13355786375) (lf 1008895936393117712) (lf 13355786375) (lf 13355786375)) (node (lf 129204361715851) (lf 14227767320) (lf 129204361715851) (lf 129204361715851)) (node (lf 8929206032956583854226) (lf 1116994970223247418) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16712130805) (lf 7674692292762348781588) (lf 16712130805) (lf 16712130805))) (node (node (lf 26939175854089) (lf 12215148598) (lf 26939175854089) (lf 26939175854089)) (node (lf 30239992635415) (lf 917532) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224371956382669815962) (lf 1008926170815397978) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 115457138689183988937637950) (lf 108863060230186) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 3825410057) (lf 1008923975214694486) (lf 3825410057) (lf 3825410057)) (node (lf 68723839311931) (lf 7822347321140702724136) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990891) (lf 936853737799548978) (lf 1990891) (lf 1990891)) (node (lf 3178789) (lf 134153036005436) (lf 3178789) (lf 3178789))) (node (node (lf 1368227) (lf 136349106503696) (lf 1368227) (lf 1368227)) (node (lf 7315480589) (lf 138550679928886) (lf 7315480589) (lf 7315480589)) (node (lf 1076488969238724782) (lf 7674593206973476683784) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 3277145))) (node (node (node (lf 11342520455) (lf 116561319460888) (lf 11342520455) (lf 11342520455)) (node (lf 129754989887628) (lf 113254932676632) (lf 129754989887628) (lf 129754989887628)) (node (lf 134705007206549) (lf 117655261069376) (lf 134705007206549) (lf 134705007206549)) (node (lf 16846250203) (lf 828752495148138532) (lf 16846250203) (lf 16846250203))) (node (node (lf 720655664502898824) (lf 16644595832) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 9076653869361651925158) (lf 1117005965339246620) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725718556701) (lf 105012756086796) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658067577) (lf 12616958000) (lf 8658067577) (lf 8658067577))) (node (node (lf 51129237020685) (lf 1117015865977405536) (lf 51129237020685) (lf 51129237020685)) (node (lf 35738222010417) (lf 8265123222106065813544) (lf 35738222010417) (lf 35738222010417)) (node (lf 7449927719) (lf 13557555274) (lf 7449927719) (lf 7449927719)) (node (lf 3359023) (lf 120959835799626) (lf 3359023) (lf 3359023))) (node (node (lf 88859811120685952419553314) (lf 927820695592353808) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 114912858300559) (lf 117661569302606) (lf 114912858300559) (lf 114912858300559)) (node (lf 16577896691) (lf 7674692286165279014920) (lf 16577896691) (lf 16577896691)) (lf 3342691))))) (node (node (node (node (node (lf 155653) (lf 3375473) (lf 155653) (lf 155653)) (node (lf 100616656707719) (lf 9150539902853831098384) (lf 100616656707719) (lf 100616656707719)) (node (lf 131405532684431) (lf 138552290541646) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577880243) (lf 129751499767816) (lf 16577880243) (lf 16577880243))) (node (node (lf 756683911430455428) (lf 123158389325848) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 61026184060967) (lf 7516717080) (lf 61026184060967) (lf 61026184060967)) (node (lf 1098999269653364884) (lf 136347495825472) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 68727732084797) (lf 945846087204601892) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 936836693155217544) (lf 954870335600754742) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 35737953558569) (lf 116555749425180) (lf 35737953558569) (lf 35737953558569)) (node (lf 139103322218709) (lf 14966423564) (lf 139103322218709) (lf 139103322218709)) (node (lf 8658034785) (lf 13556596784) (lf 8658034785) (lf 8658034785))) (node (node (lf 85837127663781805736280084) (lf 79166716444688) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 96718788228421268019740704) (lf 9298167911833444024360) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1892551) (lf 13959422032) (lf 1892551) (lf 1892551)) (node (lf 3195187) (lf 129756331606096) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1335435) (lf 3219847) (lf 1335435) (lf 1335435)) (node (lf 31339370061861) (lf 117653515763736) (lf 31339370061861) (lf 31339370061861)) (node (lf 62128917192721) (lf 136354475212896) (lf 62128917192721) (lf 62128917192721)) (node (lf 136905641205973) (lf 7674674273965792755724) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 7453250302387237781643) (lf 119859854393372) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 62125695688745) (lf 1008923970718318616) (lf 62125695688745) (lf 62125695688745)) (node (lf 8120967255) (lf 9150566958536455831630) (lf 8120967255) (lf 8120967255)) (node (lf 139105067180221) (lf 765703199339659302) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 83418980732527781374738436) (lf 113260637044800) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 136351858475176) (lf 7822203205952626606120) (lf 136351858475176) (lf 136351858475176)) (node (lf 106390194929471084095471648) (lf 14966620196) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3178761) (lf 114361155321906) (lf 3178761) (lf 3178761))) (node (node (lf 1269911) (lf 6420223621556246741008) (lf 1269911) (lf 1269911)) (node (lf 15503909063) (lf 1008901980485582894) (lf 15503909063) (lf 15503909063)) (node (lf 7181262891) (lf 936859779543466058) (lf 7181262891) (lf 7181262891)) (lf 3506497))) (node (node (node (lf 11074117765) (lf 9663963152) (lf 11074117765) (lf 11074117765)) (node (lf 1400875) (lf 95661806960664) (lf 1400875) (lf 1400875)) (node (lf 118211795902611) (lf 981886979388473402) (lf 118211795902611) (lf 118211795902611)) (node (lf 16712130743) (lf 91269397528596) (lf 16712130743) (lf 16712130743))) (node (node (lf 9731956875) (lf 107214061174830) (lf 9731956875) (lf 9731956875)) (node (lf 102816619585683) (lf 837765192095219740) (lf 102816619585683) (lf 102816619585683)) (node (lf 121510733439179) (lf 1117009263874408532) (lf 121510733439179) (lf 121510733439179)) (node (lf 9335178535360133824700) (lf 120957419880486) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14429642899) (lf 1117005970372755534) (lf 14429642899) (lf 14429642899)) (node (lf 138001394393243) (lf 9150404808059149271080) (lf 138001394393243) (lf 138001394393243)) (node (lf 942115) (lf 778288) (lf 942115) (lf 942115)) (node (lf 3375389) (lf 7674755362948341383224) (lf 3375389) (lf 3375389))) (node (node (lf 6509830169) (lf 783705507516235792) (lf 6509830169) (lf 6509830169)) (node (lf 129207314768011) (lf 1008901981559586862) (lf 129207314768011) (lf 129207314768011)) (node (lf 138554371817700) (lf 8117233999950018412552) (lf 138554371817700) (lf 138554371817700)) (lf 3457359))) (node (node (node (lf 13356032135) (lf 1135014318145765392) (lf 13356032135) (lf 13356032135)) (node (lf 12684976269) (lf 16643981336) (lf 12684976269) (lf 12684976269)) (node (lf 5704933397) (lf 113257214492736) (lf 5704933397) (lf 5704933397)) (node (lf 17249018041) (lf 120956211920916) (lf 17249018041) (lf 17249018041))) (node (node (lf 44533509398537) (lf 14228414548) (lf 44533509398537) (lf 44533509398537)) (node (lf 93696104730988573316399126) (lf 113254932676636) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8389369947) (lf 1564767) (lf 8389369947) (lf 8389369947)) (node (lf 2105535) (lf 828760191729549360) (lf 2105535) (lf 2105535))) (node (node (lf 6107389979) (lf 1117010368419266646) (lf 6107389979) (lf 6107389979)) (node (lf 1423205656265465884) (lf 9298086847040151207976) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 8929278100447367282850) (lf 1062954527768805432) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326245) (lf 8117477222917199183932) (lf 3326245) (lf 3326245))) (node (node (lf 1315106069458231330) (lf 954842291477413904) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 1495245659191197708) (lf 136351925076026) (lf 1495245659191197708) (lf 1495245659191197708)) (node (lf 13577380161132323242032) (lf 936823494652854280) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 3490139)))) (node (node (node (node (lf 155659) (lf 3539313) (lf 155659) (lf 155659)) (node (lf 6715398561535624495238) (lf 9150548910053085855760) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8781650092566125265038) (lf 14227996756) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9224480056519836713138) (lf 81373255860236) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 2885804043) (lf 136352529055768) (lf 2885804043) (lf 2885804043)) (node (lf 91277957943850287122137102) (lf 963883575726948376) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5839151127) (lf 8043735292514105196622) (lf 5839151127) (lf 5839151127)) (node (lf 68727329235005) (lf 101166076067876) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 5570453523) (lf 107214598438966) (lf 5570453523) (lf 5570453523)) (node (lf 66524279136297) (lf 1008923970718318620) (lf 66524279136297) (lf 66524279136297)) (node (lf 138553297944788) (lf 1004403881905946644) (lf 138553297944788) (lf 138553297944788)) (node (lf 8657838145) (lf 16375513136) (lf 8657838145) (lf 8657838145))) (node (node (lf 270363) (lf 79169132363792) (lf 270363) (lf 270363)) (node (lf 680003) (lf 102266258800686) (lf 680003) (lf 680003)) (node (lf 16577781927) (lf 14093639762) (lf 16577781927) (lf 16577781927)) (node (lf 3359031) (lf 134154512400466) (lf 3359031) (lf 3359031)))) (node (node (node (lf 7158066364012550996100) (lf 3506557) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10920724719606218145800) (lf 11274616856) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 123709085573265) (lf 138555109113976) (lf 123709085573265) (lf 123709085573265)) (node (lf 1135043461982863572) (lf 111060070252556) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 9887580933094851559428) (lf 13087146012) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 35737416572945) (lf 123152819290136) (lf 35737416572945) (lf 35737416572945)) (node (lf 6510256153) (lf 1117005965339525198) (lf 6510256153) (lf 6510256153)) (node (lf 141304224719037) (lf 936839987327270950) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10182981046451145187332) (lf 13087146048) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 33539064487979) (lf 102265856147496) (lf 33539064487979) (lf 33539064487979)) (node (lf 141302345375905) (lf 828753597277077542) (lf 141302345375905) (lf 141302345375905)) (node (lf 3326217) (lf 8117504239017405317170) (lf 3326217) (lf 3326217))) (node (node (lf 1237135) (lf 7822176171160722800656) (lf 1237135) (lf 1237135)) (node (lf 8486466157489704943750) (lf 927837188266770478) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906726059) (lf 1062964968028889170) (lf 15906726059) (lf 15906726059)) (lf 3211591))) (node (node (node (lf 1543577607) (lf 107212047908880) (lf 1543577607) (lf 1543577607)) (node (lf 12550791339) (lf 1008901980485435416) (lf 12550791339) (lf 12550791339)) (node (lf 133605361377491) (lf 7896134307331279798330) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577781943) (lf 936830091722620948) (lf 16577781943) (lf 16577781943))) (node (node (lf 11745222795) (lf 981891932828155950) (lf 11745222795) (lf 11745222795)) (node (lf 837769598262853778) (lf 12482723868) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 121510733373595) (lf 9298140915524447191126) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056863) (lf 11408900138) (lf 1056863) (lf 1056863))) (node (node (lf 963870385950048390) (lf 981901280086278228) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 7010609527555859234970) (lf 954855485616947240) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990885) (lf 114355585286192) (lf 1990885) (lf 1990885)) (node (lf 3522845) (lf 8707854095871248138296) (lf 3522845) (lf 3522845))) (node (node (lf 15100813457) (lf 9664200720) (lf 15100813457) (lf 15100813457)) (node (lf 1053962173196812426) (lf 12214337590) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7584210991) (lf 6936714436824497684488) (lf 7584210991) (lf 7584210991)) (lf 3162451))) (node (node (node (lf 9739988966106397196292) (lf 1597464) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15906349221) (lf 954863182198259736) (lf 15906349221) (lf 15906349221)) (node (lf 7852499029) (lf 981901273039798336) (lf 7852499029) (lf 7852499029)) (node (lf 8255135803) (lf 747687701318516772) (lf 8255135803) (lf 8255135803))) (node (node (lf 82209907429036952849072136) (lf 14631329882) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 101717107859607) (lf 136347495432220) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725987057749) (lf 12818907144) (lf 68725987057749) (lf 68725987057749)) (node (lf 2023663) (lf 846777889042399280) (lf 2023663) (lf 2023663))) (node (node (lf 14698111115) (lf 119857707090010) (lf 14698111115) (lf 14698111115)) (node (lf 532543) (lf 954855487496159272) (lf 532543) (lf 532543)) (node (lf 7852564517) (lf 12617244732) (lf 7852564517) (lf 7852564517)) (node (lf 3309863) (lf 8707854098070271393852) (lf 3309863) (lf 3309863))) (node (node (lf 15369314469) (lf 79172353916944) (lf 15369314469) (lf 15369314469)) (node (lf 61028197556295) (lf 14362001472) (lf 61028197556295) (lf 61028197556295)) (node (lf 13577380161132188794928) (lf 8707664918298619166728) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 3408225)))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 1204357) (lf 1204357)) (node (lf 8486322024707295297670) (lf 9150593946049359642640) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7583965263) (lf 123159664394326) (lf 7583965263) (lf 7583965263)) (node (lf 13724918087124272316500) (lf 91268860657676) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10403029131) (lf 100066497314844) (lf 10403029131) (lf 10403029131)) (node (lf 131403384938639) (lf 1117005965339246616) (lf 131403384938639) (lf 131403384938639)) (node (lf 1108007568553951430) (lf 9298113889528636407886) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 114852675792889672658288700) (lf 7674692301558441803812) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14161191059) (lf 927843788759089210) (lf 14161191059) (lf 14161191059)) (node (lf 66524816023577) (lf 123152819290140) (lf 66524816023577) (lf 66524816023577)) (node (lf 778331) (lf 860280998322323492) (lf 778331) (lf 778331)) (node (lf 141304157634784) (lf 1062970465587003440) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 778267) (lf 79172353589264) (lf 778267) (lf 778267)) (node (lf 1630279) (lf 123156980039726) (lf 1630279) (lf 1630279)) (node (lf 1892521) (lf 14967079004) (lf 1892521) (lf 1892521)) (node (lf 3359035) (lf 8707773038774536716358) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2483101701) (lf 3408255) (lf 2483101701) (lf 2483101701)) (node (lf 11342766245) (lf 954855485616750616) (lf 11342766245) (lf 11342766245)) (node (lf 50033618231379) (lf 1116992771199598646) (lf 50033618231379) (lf 50033618231379)) (node (lf 2023543) (lf 129751768203276) (lf 2023543) (lf 2023543))) (node (node (lf 1171471) (lf 11275624488) (lf 1171471) (lf 1171471)) (node (lf 11215908654132681310224) (lf 92363272028188) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1549291054145634328) (lf 8265105231896812109908) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 139104664527069) (lf 6936804525309719674918) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 116558232961156) (lf 954876383787122766) (lf 116558232961156) (lf 116558232961156)) (node (lf 67623924949035) (lf 117659019165736) (lf 67623924949035) (lf 67623924949035)) (node (lf 9445746397716005126304) (lf 12819185706) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3490065) (lf 8707709980683172020280) (lf 3490065) (lf 3490065))) (node (node (lf 8191210140627507527822) (lf 756683909751963664) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1712265) (lf 8265096203806836424750) (lf 1712265) (lf 1712265)) (node (lf 16846250155) (lf 6567671468958578475016) (lf 16846250155) (lf 16846250155)) (lf 3342663))) (node (node (node (lf 9597689991) (lf 954870333050617872) (lf 9597689991) (lf 9597689991)) (node (lf 15772115115) (lf 12482723864) (lf 15772115115) (lf 15772115115)) (node (lf 8929206034056162730178) (lf 9150539925943575281722) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 8121131065) (lf 101165002326036) (lf 8121131065) (lf 8121131065))) (node (node (lf 13892968591) (lf 1116988376039227438) (lf 13892968591) (lf 13892968591)) (node (lf 8929061901273685835922) (lf 14362001436) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8191345281055680184474) (lf 1117010363386036310) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 974959) (lf 6936804527508742930474) (lf 974959) (lf 974959))) (node (node (lf 1677893641) (lf 1117009268907638868) (lf 1677893641) (lf 1677893641)) (node (lf 9224227823600260169882) (lf 92366493450280) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990887) (lf 12819251250) (lf 1990887) (lf 1990887)) (node (lf 3473695) (lf 115461338054716) (lf 3473695) (lf 3473695))) (node (node (lf 352291) (lf 119856431841296) (lf 352291) (lf 352291)) (node (lf 5436432397) (lf 123157516910646) (lf 5436432397) (lf 5436432397)) (node (lf 16040911055) (lf 747672308155727880) (lf 16040911055) (lf 16040911055)) (lf 3342675))) (node (node (node (lf 9740061028098951421956) (lf 13086752792) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 129754989936804) (lf 1116992771199516696) (lf 129754989936804) (lf 129754989936804)) (node (lf 134705007206611) (lf 1135023662652096576) (lf 134705007206611) (lf 134705007206611)) (node (lf 16980598971) (lf 8117315080136474017828) (lf 16980598971) (lf 16980598971))) (node (node (lf 88520417976457) (lf 15033983072) (lf 88520417976457) (lf 88520417976457)) (node (lf 135801968418983) (lf 981897974504865820) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725987057693) (lf 666609717040283660) (lf 68725987057693) (lf 68725987057693)) (node (lf 1958079) (lf 945857082320945200) (lf 1958079) (lf 1958079))) (node (node (lf 51131384569883) (lf 123156241973344) (lf 51131384569883) (lf 51131384569883)) (node (lf 1564859) (lf 8265105207707556298792) (lf 1564859) (lf 1564859)) (node (lf 16443613413) (lf 13289119814) (lf 16443613413) (lf 16443613413)) (node (lf 3244331) (lf 129755660517446) (lf 3244331) (lf 3244331))) (node (node (lf 30239724199943) (lf 7896134284241535614992) (lf 30239724199943) (lf 30239724199943)) (node (lf 100949364644900102929432590) (lf 16643981376) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7986896947) (lf 7748461248061741924360) (lf 7986896947) (lf 7986896947)) (lf 3514795)))) (node (node (node (node (lf 1204359) (lf 3473785) (lf 1204359) (lf 1204359)) (node (lf 22542605918217) (lf 229400) (lf 22542605918217) (lf 22542605918217)) (node (lf 62127843434513) (lf 14630649946) (lf 62127843434513) (lf 62127843434513)) (node (lf 136905641320661) (lf 9395634188) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 13624270987) (lf 113260637044764) (lf 13624270987) (lf 13624270987)) (node (lf 1071961176664227982) (lf 116555749425176) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9076798001593970114710) (lf 9150548944137946316878) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139105067245805) (lf 115459727441956) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14161240211) (lf 1008913531397734458) (lf 14161240211) (lf 14161240211)) (node (lf 136901614297257) (lf 95668786282536) (lf 136901614297257) (lf 136901614297257)) (node (lf 1827035) (lf 860288694903832612) (lf 1827035) (lf 1827035)) (node (lf 3260675) (lf 7674674294856513683506) (lf 3260675) (lf 3260675))) (node (node (lf 1319063) (lf 79169132396560) (lf 1319063) (lf 1319063)) (node (lf 98531217821735768159698950) (lf 6863008546213539004462) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2039977) (lf 16376127604) (lf 2039977) (lf 2039977)) (node (lf 3375425) (lf 8707854109065387671632) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9463472261) (lf 3539327) (lf 9463472261) (lf 9463472261)) (node (lf 12416524453) (lf 92366493253656) (lf 12416524453) (lf 12416524453)) (node (lf 102158438002440724053245970) (lf 8265096208204882935862) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7986667575) (lf 8707773006888699510796) (lf 7986667575) (lf 7986667575))) (node (node (lf 5301739535) (lf 11678277678) (lf 5301739535) (lf 5301739535)) (node (lf 63225878470707) (lf 1008898681950502940) (lf 63225878470707) (lf 63225878470707)) (node (lf 51133398212635) (lf 8265123246295321624660) (lf 51133398212635) (lf 51133398212635)) (node (lf 9445872513900345131228) (lf 7674692302657953431590) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 3691192343) (lf 1008919577168183374) (lf 3691192343) (lf 3691192343)) (node (lf 103916399648939) (lf 138549740404776) (lf 103916399648939) (lf 103916399648939)) (node (lf 942181) (lf 1098983323848310826) (lf 942181) (lf 942181)) (node (lf 3277077) (lf 115461069619256) (lf 3277077) (lf 3277077))) (node (node (lf 4362346525) (lf 783705504295010320) (lf 4362346525) (lf 4362346525)) (node (lf 99740291233317385788735498) (lf 8265105211006091182126) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8389533805) (lf 6051198663690790535176) (lf 8389533805) (lf 8389533805)) (lf 3391821))) (node (node (node (lf 11208351879) (lf 1008913528579162128) (lf 11208351879) (lf 11208351879)) (node (lf 8633913991695749628042) (lf 14362001432) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8929206034056095482002) (lf 954876376337989696) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130745) (lf 108861583835156) (lf 16712130745) (lf 16712130745))) (node (node (lf 26939175837705) (lf 12483584058) (lf 26939175837705) (lf 26939175837705)) (node (lf 65424633258023) (lf 16643981340) (lf 65424633258023) (lf 65424633258023)) (node (lf 1810525) (lf 9150593986731289870426) (lf 1810525) (lf 1810525)) (node (lf 2105595) (lf 111062083518506) (lf 2105595) (lf 2105595))) (node (node (lf 84626873552489231146975240) (lf 1008923977362178134) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 68723570860061) (lf 8043708250025619996712) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925315) (lf 936846585403932722) (lf 1925315) (lf 1925315)) (node (lf 3195173) (lf 7453376421863937851452) (lf 3195173) (lf 3195173))) (node (node (lf 1400995) (lf 138548129792016) (lf 1400995) (lf 1400995)) (node (lf 7315628113) (lf 12482773050) (lf 7315628113) (lf 7315628113)) (node (lf 62129856946225) (lf 8117315064743311228936) (lf 62129856946225) (lf 62129856946225)) (lf 3293529))) (node (node (node (lf 92918464454789) (lf 117658683621400) (lf 92918464454789) (lf 92918464454789)) (node (lf 1433647) (lf 116553870213144) (lf 1433647) (lf 1433647)) (node (lf 134155184283858) (lf 1117010363385823296) (lf 134155184283858) (lf 134155184283858)) (node (lf 16846250171) (lf 846766893926055972) (lf 16846250171) (lf 16846250171))) (node (node (lf 7674566190327676371080) (lf 16913031292) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 9076653869361651925142) (lf 1135020364117164060) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8389369885) (lf 860288693293219852) (lf 8389369885) (lf 8389369885)) (node (lf 8658067569) (lf 936852081955274800) (lf 8658067569) (lf 8658067569))) (node (node (lf 51131384569877) (lf 1135030264486920288) (lf 51131384569877) (lf 51131384569877)) (node (lf 96716463925156082222497824) (lf 981877085260431400) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7986798631) (lf 13556768842) (lf 7986798631) (lf 7986798631)) (node (lf 3506479) (lf 129755928952906) (lf 3506479) (lf 3506479))) (node (node (lf 88859811084653856798556166) (lf 9150512881256066826256) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 131405666967751) (lf 119860592590926) (lf 131405666967751) (lf 131405666967751)) (node (lf 16846332147) (lf 8117414143935113560072) (lf 16846332147) (lf 16846332147)) (lf 3178861))))) (node (node (node (node (node (lf 286725) (lf 3457393) (lf 286725) (lf 286725)) (node (lf 127005875314855) (lf 8043744265628499492880) (lf 127005875314855) (lf 127005875314855)) (node (lf 8781650092566125297862) (lf 117661971955796) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16846315731) (lf 134149546344456) (lf 16846315731) (lf 16846315731))) (node (node (lf 1138699) (lf 10939662360) (lf 1138699) (lf 1138699)) (node (lf 25841409253391) (lf 136347495432216) (lf 25841409253391) (lf 25841409253391)) (node (lf 134155184283796) (lf 138546787516480) (lf 134155184283796) (lf 134155184283796)) (node (lf 70926889558125) (lf 990882084149395492) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1204243) (lf 1008906383028650038) (lf 1204243) (lf 1204243)) (node (lf 35737953558553) (lf 1117009263874179100) (lf 35737953558553) (lf 35737953558553)) (node (lf 123160135155924) (lf 909804095509356556) (lf 123160135155924) (lf 123160135155924)) (node (lf 8658034753) (lf 13959299120) (lf 8658034753) (lf 8658034753))) (node (node (lf 85837127663781805736280076) (lf 756683904919994384) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1597507) (lf 1116985074618597416) (lf 1597507) (lf 1597507)) (node (lf 1892519) (lf 14966980688) (lf 1892519) (lf 1892519)) (node (lf 3227955) (lf 134154378182736) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1597579) (lf 3375485) (lf 1597579) (lf 1597579)) (node (lf 26940786647049) (lf 123151744991256) (lf 26940786647049) (lf 26940786647049)) (node (lf 12396716473473078771728) (lf 138553498501216) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 139104664461525) (lf 103363488743436) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1155085) (lf 123156241842204) (lf 1155085) (lf 1155085)) (node (lf 35737416622097) (lf 117655261069336) (lf 35737416622097) (lf 35737416622097)) (node (lf 6510272537) (lf 9298140911126400680014) (lf 6510272537) (lf 6510272537)) (node (lf 139105067049149) (lf 828753594659766310) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10182981046451145187346) (lf 117658683621440) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 136351858475176) (lf 8264925063722461151272) (lf 136351858475176) (lf 136351858475176)) (node (lf 141302345474257) (lf 936838888822538276) (lf 141302345474257) (lf 141302345474257)) (node (lf 3211529) (lf 115460666966066) (lf 3211529) (lf 3211529))) (node (node (lf 1269903) (lf 92368640737296) (lf 1269903) (lf 1269903)) (node (lf 14430036103) (lf 95665028333614) (lf 14430036103) (lf 14430036103)) (node (lf 16040960235) (lf 945870283775557712) (lf 16040960235) (lf 16040960235)) (lf 3522881))) (node (node (node (lf 11074183301) (lf 10939924496) (lf 11074183301) (lf 11074183301)) (node (lf 10994736881380318601250) (lf 927837185984806936) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 133605361361107) (lf 1008908577555349562) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577880279) (lf 828743699055116308) (lf 16577880279) (lf 16577880279))) (node (node (lf 9731956871) (lf 927848737299611694) (lf 9731956871) (lf 9731956871)) (node (lf 133603213631667) (lf 927837185984806940) (lf 133603213631667) (lf 133603213631667)) (node (lf 138003542139091) (lf 1135023662652325972) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445872510601273245884) (lf 129753513033766) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 12282159239) (lf 1135020366734786638) (lf 12282159239) (lf 12282159239)) (node (lf 102816351084699) (lf 9297978760649094119464) (lf 102816351084699) (lf 102816351084699)) (node (lf 106994141370981130044981282) (lf 1826864) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391773) (lf 8117504242315940200504) (lf 3391773) (lf 3391773))) (node (node (lf 4362346513) (lf 9150368766067990708240) (lf 4362346513) (lf 4362346513)) (node (lf 1053962173398212802) (lf 9150593962542034059310) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1957999) (lf 6125057697579801018376) (lf 1957999) (lf 1957999)) (lf 3490127))) (node (node (node (lf 7305658333200028598407) (lf 13086457880) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15906349227) (lf 16912449560) (lf 15906349227) (lf 15906349227)) (node (lf 64327672045651) (lf 1117005965339246656) (lf 64327672045651) (lf 64327672045651)) (node (lf 1153058410315284664) (lf 129752305074196) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 82209907356971112272592904) (lf 14228676692) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 101717107957927) (lf 116553870213148) (lf 101717107957927) (lf 101717107957927)) (node (lf 6241869853) (lf 1004384089891045384) (lf 6241869853) (lf 6241869853)) (node (lf 2056439) (lf 846774590507466800) (lf 2056439) (lf 2056439))) (node (node (lf 12550627475) (lf 1135024766928781398) (lf 12550627475) (lf 12550627475)) (node (lf 16980091067) (lf 7896161319033439420456) (lf 16980091067) (lf 16980091067)) (node (lf 1876069) (lf 1062950674377728056) (lf 1876069) (lf 1876069)) (node (lf 3162407) (lf 8117504244514963456060) (lf 3162407) (lf 3162407))) (node (node (lf 10773348921001831055364) (lf 963849490866372624) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12249124504285802479628) (lf 138550948364346) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 13577312605488510795824) (lf 990866690986606600) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3539291)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178869) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486322024707362447522) (lf 9298122862643030704144) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8781650092016033906830) (lf 136353669906516) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2007157) (lf 7453151215494289850380) (lf 2007157) (lf 2007157))) (node (node (lf 2885902347) (lf 138551552344088) (lf 2885902347) (lf 2885902347)) (node (lf 96218744414351) (lf 981897974504865816) (lf 96218744414351) (lf 96218744414351)) (node (lf 7986667591) (lf 8265096221399022469198) (lf 7986667591) (lf 7986667591)) (node (lf 68726792364093) (lf 7674674287159932289060) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10134659219) (lf 1116999922186387510) (lf 10134659219) (lf 10134659219)) (node (lf 66524279136281) (lf 117655261069340) (lf 66524279136281) (lf 66524279136281)) (node (lf 138553499295956) (lf 12819005460) (lf 138553499295956) (lf 138553499295956)) (node (lf 17249050873) (lf 936859778536783920) (lf 17249050873) (lf 17249050873))) (node (node (lf 270351) (lf 954842291477086224) (lf 270351) (lf 270351)) (node (lf 1630403) (lf 11677466670) (lf 1630403) (lf 1630403)) (node (lf 15503777959) (lf 14966997074) (lf 15503777959) (lf 15503777959)) (node (lf 3424567) (lf 129757136912476) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1089541) (lf 3539325) (lf 1089541) (lf 1089541)) (node (lf 10920724719606218129416) (lf 819747494782369816) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 15101206673) (lf 927841584031465526) (lf 15101206673) (lf 15101206673)) (node (lf 1117027414004498644) (lf 114358605185036) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 9731940491) (lf 136352529055772) (lf 9731940491) (lf 9731940491)) (node (lf 62126769446953) (lf 1117015860944044056) (lf 62126769446953) (lf 62126769446953)) (node (lf 8120868889) (lf 1135020364117442638) (lf 8120868889) (lf 8120868889)) (node (lf 141304224653533) (lf 990883183661023270) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10000416900) (lf 136350381572160) (lf 10000416900) (lf 10000416900)) (node (lf 33539064487963) (lf 11274813480) (lf 33539064487963) (lf 33539064487963)) (node (lf 1153045214564942032) (lf 11140849702) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3293453) (lf 103366441533496) (lf 3293453) (lf 3293453))) (node (node (lf 1564823) (lf 7895963147455695224848) (lf 1564823) (lf 1564823)) (node (lf 1712327) (lf 9150512897748741242926) (lf 1712327) (lf 1712327)) (node (lf 16040943819) (lf 1062970465587028060) (lf 16040943819) (lf 16040943819)) (lf 3227975))) (node (node (node (lf 2617319431) (lf 927831143100301328) (lf 2617319431) (lf 2617319431)) (node (lf 11745452171) (lf 95665028186136) (lf 11745452171) (lf 11745452171)) (node (lf 120410953375891) (lf 8265069188806141919290) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577650871) (lf 990873288056373268) (lf 16577650871) (lf 16577650871))) (node (node (lf 13892706443) (lf 1008901984982138926) (lf 13892706443) (lf 13892706443)) (node (lf 1089973376620322978) (lf 524316) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 138003407855819) (lf 1008923971792142422) (lf 138003407855819) (lf 138003407855819)) (node (lf 1007735) (lf 936842186350526506) (lf 1007735) (lf 1007735))) (node (node (lf 1677910037) (lf 1008922875703066708) (lf 1677910037) (lf 1677910037)) (node (lf 9224227824150620029098) (lf 963862685005905960) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876163) (lf 120952655151152) (lf 1876163) (lf 1876163)) (node (lf 3359007) (lf 108864268189756) (lf 3359007) (lf 3359007))) (node (node (lf 15033704592) (lf 113259361976336) (lf 15033704592) (lf 15033704592)) (node (lf 8634058124478159274122) (lf 116560447045686) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449731119) (lf 90169080578056) (lf 7449731119) (lf 7449731119)) (lf 3195219))) (node (node (node (lf 9740061023700435124228) (lf 107214597963800) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 15906152589) (lf 963870381587218456) (lf 15906152589) (lf 15906152589)) (node (lf 6241820693) (lf 1008922871206674496) (lf 6241820693) (lf 6241820693)) (node (lf 16980599027) (lf 6789149506826970382372) (lf 16980599027) (lf 16980599027))) (node (node (lf 82209907429036952849055752) (lf 15033172003) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 135802102669479) (lf 138546787123228) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332555767837) (lf 9127583752) (lf 53332555767837) (lf 53332555767837)) (node (lf 2023647) (lf 12348489776) (lf 2023647) (lf 2023647))) (node (node (lf 14698373275) (lf 119859854573658) (lf 14698373275) (lf 14698373275)) (node (lf 516155) (lf 9150539916047970631720) (lf 516155) (lf 516155)) (node (lf 1941733) (lf 936852082962071612) (lf 1941733) (lf 1941733)) (node (lf 3424553) (lf 111063962566726) (lf 3424553) (lf 3424553))) (node (node (lf 1026913085091496068) (lf 1116971880478670864) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 43435743043599) (lf 14630469696) (lf 43435743043599) (lf 43435743043599)) (node (lf 1990771) (lf 6936804508817045258248) (lf 1990771) (lf 1990771)) (lf 3440993)))) (node (node (node (node (lf 1335429) (lf 3375481) (lf 1335429) (lf 1335429)) (node (lf 1384489) (lf 9298167898639304491024) (lf 1384489) (lf 1384489)) (node (lf 5436465169) (lf 14362214486) (lf 5436465169) (lf 5436465169)) (node (lf 13724936101522781798484) (lf 93467883945996) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 11476770955) (lf 107214597963804) (lf 11476770955) (lf 11476770955)) (node (lf 855780147877691534) (lf 1135020364117164056) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 999917328870719638) (lf 8043744299713359953998) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 114852675792889672121417788) (lf 108862657576996) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12013723795) (lf 954870335869190202) (lf 12013723795) (lf 12013723795)) (node (lf 66524279021593) (lf 1135030259721961500) (lf 66524279021593) (lf 66524279021593)) (node (lf 778327) (lf 105014366699556) (lf 778327) (lf 778327)) (node (lf 3162371) (lf 1098999263142838320) (lf 3162371) (lf 3162371))) (node (node (lf 188431) (lf 1116971880478343184) (lf 188431) (lf 188431)) (node (lf 12027664488512300269574) (lf 11677859886) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 2040037) (lf 15839256684) (lf 2040037) (lf 2040037)) (node (lf 3506491) (lf 8117504252211544850506) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1409392645) (lf 3441023) (lf 1409392645) (lf 1409392645)) (node (lf 101716168335497) (lf 963862685005709336) (lf 101716168335497) (lf 101716168335497)) (node (lf 50033618214931) (lf 1135007169977516086) (lf 50033618214931) (lf 50033618214931)) (node (lf 8121147479) (lf 134149814779916) (lf 8121147479) (lf 8121147479))) (node (node (lf 1140973579) (lf 92369916002344) (lf 1140973579) (lf 1140973579)) (node (lf 11216124835161333678120) (lf 954855485616750620) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1549304248285167640) (lf 963886876006727764) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 139104664527037) (lf 7674674288259443916838) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 116558232961156) (lf 963883580894396494) (lf 116558232961156) (lf 116558232961156)) (node (lf 94902964506261946789871642) (lf 123156577386536) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1153045214564843680) (lf 11409285162) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3522833) (lf 108863999754296) (lf 3522833) (lf 3522833))) (node (node (lf 1318945) (lf 9150341744470226436112) (lf 1318945) (lf 1318945)) (node (lf 13960265864) (lf 954858786031042606) (lf 13960265864) (lf 13960265864)) (node (lf 15772246187) (lf 6789032397843495747592) (lf 15772246187) (lf 15772246187)) (lf 3162443))) (node (node (node (lf 10134560903) (lf 963877532305375248) (lf 10134560903) (lf 10134560903)) (node (lf 15771984011) (lf 524312) (lf 15771984011) (lf 15771984011)) (node (lf 8043744303020015894674) (lf 9298113878533520130106) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8658034745) (lf 7674674278363839266836) (lf 8658034745) (lf 8658034745))) (node (node (lf 7600842263877932630150) (lf 1116999921649516590) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1499191) (lf 14630469660) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675162) (lf 1135024762163953750) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 974943) (lf 7674674290458467172394) (lf 974943) (lf 974943))) (node (node (lf 3825410069) (lf 1135023667417153620) (lf 3825410069) (lf 3825410069)) (node (lf 1548349) (lf 1116985074618204200) (lf 1548349) (lf 1548349)) (node (lf 1892547) (lf 11946156082) (lf 1892547) (lf 1892547)) (node (lf 3490079) (lf 120958896275516) (lf 3490079) (lf 3490079))) (node (node (lf 417827) (lf 123154966773776) (lf 417827) (lf 417827)) (node (lf 7315628107) (lf 12214730806) (lf 7315628107) (lf 7315628107)) (node (lf 16040911023) (lf 6789149491433807593480) (lf 16040911023) (lf 16040911023)) (lf 3178841))) (node (node (node (lf 92918464454791) (lf 113260637044760) (lf 92918464454791) (lf 92918464454791)) (node (lf 129753781928076) (lf 102258876825624) (lf 129753781928076) (lf 129753781928076)) (node (lf 121510330785941) (lf 981902372551442496) (lf 121510330785941) (lf 121510330785941)) (node (lf 16846315739) (lf 765702099828031524) (lf 16846315739) (lf 16846315739))) (node (node (lf 114908697043081) (lf 1335408) (lf 114908697043081) (lf 114908697043081)) (node (lf 135801968320663) (lf 1008919572671741980) (lf 135801968320663) (lf 135801968320663)) (node (lf 8389369941) (lf 860277698176778252) (lf 8389369941) (lf 8389369941)) (node (lf 9445859000902036996286) (lf 990893079265738800) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 33537319477269) (lf 123158389456992) (lf 33537319477269) (lf 33537319477269)) (node (lf 1564855) (lf 9150548923247225389096) (lf 1564855) (lf 1564855)) (node (lf 15906676901) (lf 13288333382) (lf 15906676901) (lf 15906676901)) (node (lf 3309867) (lf 114362765934666) (lf 3309867) (lf 3309867))) (node (node (lf 56628540203047) (lf 8043708236831480463376) (lf 56628540203047) (lf 56628540203047)) (node (lf 114912858300615) (lf 16912449600) (lf 114912858300615) (lf 114912858300615)) (node (lf 8255332403) (lf 8707691939896383438856) (lf 8255332403) (lf 8255332403)) (lf 3539297)))) (node (node (node (node (lf 1335431) (lf 3506553) (lf 1335431) (lf 1335431)) (node (lf 31339370061863) (lf 102258473926680) (lf 31339370061863) (lf 31339370061863)) (node (lf 7584096337) (lf 136354072559706) (lf 7584096337) (lf 7584096337)) (node (lf 139104664576213) (lf 936825693676109836) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 11476885643) (lf 113262784528412) (lf 11476885643) (lf 11476885643)) (node (lf 8781505959233624260750) (lf 1117009263874179096) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6510272597) (lf 9298122896727891165262) (lf 6510272597) (lf 6510272597)) (node (lf 139105067245789) (lf 120957285662756) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14161436819) (lf 102265521045562) (lf 14161436819) (lf 14161436819)) (node (lf 12416630952) (lf 6715398561528040243240) (lf 12416630952) (lf 12416630952)) (node (lf 1827031) (lf 860290893927120932) (lf 1827031) (lf 1827031)) (node (lf 3285391) (lf 103366038880306) (lf 3285391) (lf 3285391))) (node (node (lf 1319055) (lf 927820693310242832) (lf 1319055) (lf 1319055)) (node (lf 14430101703) (lf 927837185984954414) (lf 14430101703) (lf 14430101703)) (node (lf 136354878750888) (lf 16375513183) (lf 136354878750888) (lf 136354878750888)) (node (lf 3408193) (lf 9003002014245277368400) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10000343173) (lf 107212047581200) (lf 10000343173) (lf 10000343173)) (node (lf 11342749833) (lf 1116985074618007576) (lf 11342749833) (lf 11342749833)) (node (lf 102158438020456222074355730) (lf 8265123229802647207990) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16712130803) (lf 8707854071681992327180) (lf 16712130803) (lf 16712130803))) (node (node (lf 5301723147) (lf 13087653934) (lf 5301723147) (lf 5301723147)) (node (lf 11289668611578869858322) (lf 1116985074618007580) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 104575551798932480008470554) (lf 1008922872280514644) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 9445872513900345131196) (lf 111061815083046) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 5838675991) (lf 1008919579315667022) (lf 5838675991) (lf 5838675991)) (node (lf 103916399648923) (lf 819747495453573160) (lf 103916399648923) (lf 103916399648923)) (node (lf 876647) (lf 105015708942384) (lf 876647) (lf 876647)) (node (lf 3293461) (lf 120958627840056) (lf 3293461) (lf 3293461))) (node (node (lf 6509830173) (lf 7822203192758487072784) (lf 6509830173) (lf 6509830173)) (node (lf 129207314800843) (lf 963865985285799982) (lf 129207314800843) (lf 129207314800843)) (node (lf 13429788193594314408036) (lf 666607514862911496) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3490125))) (node (node (node (lf 13355835527) (lf 89619862257680) (lf 13355835527) (lf 13355835527)) (node (lf 12684976293) (lf 14630469656) (lf 12684976293) (lf 12684976293)) (node (lf 1744981) (lf 963883575726948416) (lf 1744981) (lf 1744981)) (node (lf 17249018101) (lf 111060607123476) (lf 17249018101) (lf 17249018101))) (node (node (lf 44531361882121) (lf 1335360) (lf 44531361882121) (lf 44531361882121)) (node (lf 93694038668630720082395158) (lf 16912449564) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510321755) (lf 9298167939321234718810) (lf 6510321755) (lf 6510321755)) (node (lf 2105591) (lf 114360618450986) (lf 2105591) (lf 2105591))) (node (node (lf 1269787) (lf 117658683834454) (lf 1269787) (lf 1269787)) (node (lf 68723839311901) (lf 8265069178910537269288) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925283) (lf 12819300408) (lf 1925283) (lf 1925283)) (node (lf 3227941) (lf 7674737350748855124028) (lf 3227941) (lf 3227941))) (node (node (lf 1466531) (lf 7822239221555506102288) (lf 1466531) (lf 1466531)) (node (lf 6241787917) (lf 116560715481146) (lf 6241787917) (lf 6241787917)) (node (lf 70926084186161) (lf 828737101985349640) (lf 70926084186161) (lf 70926084186161)) (lf 3359067))) (node (node (node (lf 9731907717) (lf 117660831105048) (lf 9731907717) (lf 9731907717)) (node (lf 26941189349415) (lf 117653516058648) (lf 26941189349415) (lf 26941189349415)) (node (lf 120960574963860) (lf 123152819290176) (lf 120960574963860) (lf 120960574963860)) (node (lf 16846119099) (lf 11006246948) (lf 16846119099) (lf 16846119099))) (node (node (lf 936828446616682632) (lf 100066497396790) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 9076653869361651826838) (lf 963886874261880860) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709890978005) (lf 860290892316508172) (lf 123709890978005) (lf 123709890978005)) (node (lf 8658067553) (lf 990895278289027120) (lf 8658067553) (lf 8658067553))) (node (node (lf 51131384569869) (lf 136350381572208) (lf 51131384569869) (lf 51131384569869)) (node (lf 96718788228421268288241712) (lf 9298140890235679752232) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 6912794663) (lf 14966931530) (lf 6912794663) (lf 6912794663)) (node (lf 3211569) (lf 134153975529546) (lf 3211569) (lf 3211569))) (node (node (lf 100617059377319) (lf 9298086833846011674640) (lf 100617059377319) (lf 100617059377319)) (node (lf 131405532717255) (lf 123159127523406) (lf 131405532717255) (lf 131405532717255)) (node (lf 16443662547) (lf 111059801817096) (lf 16443662547) (lf 16443662547)) (lf 3244397))))))
set_option maxRecDepth 524288 in
private def p31582 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f927fbc51d1fed3efe1ba8fbe85330de414c429f86f20a7a207c521081d134e28e84d2879f0e441e743c987220f221e3c391078d3ea60ef8fa88813148420444078a42101a206c52108190bee1bb82fa85ff0ddc17f430186ee0c0222ac39308a90d561ba8354869f0dd41a7434d86ea0d32109c1db0425083e0ed820e842b076c10a42cd83be0b32168c1df05a111761c9845c88af0e4c22b420d83b6083224ec51f0939126e28f849a8933147c24c42f986ee0be217ec37705f918ce066863285ab077c16a42cf83be0b3a169c1df05a509760ee825c875b0e3c1d643cb87220f2a1e6c3910799116e1c9845a892b147c24a44978a3e125a299c51b0a65136e28e84da89af147426b44d58a3a135226cc51d09b114c628d85308a5f146c29745358a3614d2841c38f210541a61c99068a12715e40f74fcd8a3e3f327f3c1df1fcd3f461bb8fd09f8b076c7e2481b8ae218aa3a1c81b0e8542462c38212a11f045409b508d852e034406480848ea31d440cc508b8b0e0842844c5710b3e1554315476f90361dba3c7c81b0f1d421e126834c9c8b3914764508582da04e2841c0650b1e0eb2840c0d1019a00b2727c5050a6538867278eff02f23882462c16b11893b0e23184711cc511661c984589c8b3b0c2358e44a0ff06f41ac8161030941f62358f88a0f706fc3fb81850e9b1ea43a64b3f8cea0d3a534c4af09561284552481990362062517ca69167e28c41848a2e967f0c541878b3e94d30c5c186831314d141e62c3859ea0ef016401f8084a0eb39a42328f8c968b1b7c37386bc88b3182c22c4a75968a29d2839c3930905248649088aea0e3147c32583a50935116608f8458924324c41ac8920986b0e442db856486a30dd41a847798f361de25a2cc3506220c1c5a24c3596ae0c2c61a4a7594ea28fc1828a86a0df045422d402180320084042506d803a0212835c059042541a628e851f08a9419e2c6858b0ded4196126834e8583075c160506385562ea262acb0718aa0d6463950618cea0d4282fc39308b11cae3f4872a8f5b076c2c3820e8ef71eb43bd505d81760a321a9c37506a5416e1ba867506a50a761bc829ca0b30a6482bc5d70ba6159282ac48b096d414e0ea8089049541467198e3507ae38b2827c3df07aa3dea6dbcdb71bbe037c70c4db781c203946db4e479c8e05546ef4bd9a09e41445e6831517b14146183830f17e9413e5328a530612295a826c047025d412e1ba85fd0c020d52824c3d91f1d411e0ea8091049541162bc862aa0873f2c094473f8fd21cfa3a0c79b0e813eae2c78faaa08315bc2c3900a8817146c21680cb081540fe21287090b9a40f63f8903b9012201c2f550398b9a0dcc15580bb051540de0648100a06b1c041c050338a261c242128524a063001c3ad502fa0161c3c37b502d839a4022815c15b02aa3952814c65d0cca1bda813c15508e204a2812c29f013a03541e54fbb812209223c1c5f308e2042430b8fbb05850416411878281ff04140cf80fea047055472541ef83b2011c0f749bd854a0abc4de5021a04215b42b58f92a0433a842b48ea29ce3089c1108e70a03f39fc10e8eaaa03b3e142b48f86a037159430d85c4a033047c22e42e186e20b827f7c36d1fdd405e1c7805f01aa0eb280ac02d1f5e0b2417e501381320f22808c8330ef5403e3f6874790561d1a806c7ad0f81402e338866f0ac940260648102a00f3a0c756821d1bc940162d785da8423076c108500381320f2a7d5c1db1f553fee7c28ffb1eed40062b886630b3d3ffe0c980ea9ffb058c2614ffb87b638ba7d2c52101aa3e927fcc09907993fde33b844709ad3fd67c283e31c5d3fce28981cb1fde14947f8c7a50fe71fd43f94fef83960e127f6c51d06ea19fc37b4feb83de011c2434fe98c461b027f3c60b023e0b427f2c57f00a60e6a7f1c21d1fc3079c7efc06f1fbb1d74393c8250e4d3f6e07b80b29fb3044c7ebc043025d3f5634484730c2d07a60e8803903d13f4e0e881e88fff20543ff4fd18c9e052c17e4fcf8ada07a27e6c64f029612627e5c7610e7b200c39e4fc98cb6197c37b4fc7833e067414e86ed05fd04e633984d6826704e400a81328a6f146c29b4fc187223f027e2c58704720bb403082129f873ef40974fc18b6e028c1e54fbf8cfa0d3a7dec111021e06d27ddc7831046203a7d2c5d908150a6e1bc829a8d8f14842ec840e8d8b1b1436e86c68fa3077c7d247b78a42102a3d9c7e90f651eb641988048f57208c3db47198e321eaa3b8c1d903dd001e41187708007001c00185a304911e161eb8f088e3f1c7c3e8471b8e361eb23b4c769104a1e127dcc8250ed10a5e1bc82969f6f1da441287728ecf208c3b34fb58f0e1dd640a87749f671fc4399c8090e653ec60a2814900593ebe0a3814300593eb605d82a701d93eae032821287070db41c14fa982260b4203bc07700fa00b2319c6e50dc2093c14d462d8c6615343164aa9895a12ac24f8aa89f4f118479e4fa5822618041684fa39e7e0f6479c492d9e720f6c7a041e783a2079a469c1db0aaa0b1c10a48c58dca1b741298352909b234c496884d05562312469cfa311a60a9c4304fa385520acc4214e0980ba01840da49c785520acc4e34db3808604da6d8cdb31b6200c401a8e089b6336cc6de80391b6136ce0198037007636ca7d0c1cb0701) (ReplayFast.packedGroup 6 0x1a5c882c8110f3d438633a90e0a20743ec61250e58e164392870c3f307720eec60f850121c144060c990eea1ff140429947598cda0eec261463b84a216e219bc759066e309431d90fb8e22429203ec07d016203fa85ec0c906062f6485e81ff00fa07ac12150bd86062f640ff8297053a093c37690159f5e0bfa19bcc29083e1d64614863b06ce2f9456e84f317ea1c2c0b081bd202a0d5c29290b10fd61fdc15487950f4e2e643d480c906062f640ff8297053a0914376833705720bea3accc2915ba18ec1b38be502c22fd40de835713b60acc85f87a50e9642f4388875921f643f6208852ea1f72b7487c852e8eb313743ac50f985661c2c0de80ab21de02f42148c02a17b30a456e8bf513b60acc6128425217943de33f84da8c7718ec61450f584e203fa843c0b1015e00b23acc0ab030d18ee56e8c2d210e43d461245c9884a0acc8584547820a151c160863b0b921d6287ac4f50dfe06fc80a8357083e16f429287ed0fe21fdc40888070f4e1a5c368866b0bd22f945fa90eb10520acc5cc89db049a032414b81ff17b142be2e590aea1e70a9c05d90eea1e3010c05950ef870642dc07550dd8cf24372876c0c7020543760b382cb06a9421e86e8c2d15ba0d5c61486fd0b7a421c3708bf506d243ac5cc824d21d20a6c4ed80d50566300c2e590e4a1d7173415490e4a1d30324873c24d0535421e6148c2d0b7a437456e908717ea428c4ed80ab0566387c1388f10a10f30b42de86fd15ba13f486e835717ea10bc4ed82b3217e43943cf86d1210d439685f90e3901a17a2867c5bd0dfa13f40b1866907761a5c86784c2a1c305bc26c50df8e8e1d42417c6970e9b1d3441750dda02a436461450db810603fa86cc411084610544ed8c030106073406581029ffb3ff40c350d782ca130a86ac3a10ac9434e02c8210a12b42542924fff9ffe061a864cbf521922cea868c5cb07e543360b184e9214f19a4261501598522cec85390150df230a459d87112199433e3cd882ca19b2fd41578c2d0b7a0d5c56e84fd217e1e7c3d18811100e1a5c36885e4a1971adc24350c994ca0ca41888ef2a18f05bc33f84d8a18b0e7c20450c382460612365c39f081a17b6376849a8bcf17b436585e6a18306fc29250bf837a42ea80acc2916764054853cc25083e429c56e90bd86ae06fc27990b117e942e60e28a64a02b30a459d90b915ba0d5c85289db037602ac21190150e661e8c5fa90bb8e160e0a80ad01501dd42e659d82b1214a276a85bc7350f4942d6064829aa1671c341c1404180821dc2858c70d07063fc67f88524a15f02f41f950ad830e403c29250ab8ce61362406c7a7101942a60e68532a14f0abc5fa50a5885e428e0e68536a143172c2f5509f8a4a1fcc405509d8f821cc284dc5d9053542667618f0ca12f41642f547498e661d2284ac69710221fb2848d0331f6603b2843c8110d2d015e023901e80ab015402b81b4a0eb15bc2cf506583321fea82ec0eb0bd2416639b880ca093006c04250418ade41e281ac39f0935409e3348822a04b010480fc5730ee1406e08f860b05a540560358a649ffb029c07f4ff386ee40527f5c57520353fa60ed90909fc70de482c478383ae1e0a7eac39120493f3e01a8fe29f8f07647f54fbb9d8641d2738ce71203d3eb601990269f4315a47ea4e4f86da3fca53acff51f0528be1ba9086937b146c727483d87b6412241dc37320b920e61bc9064906f28bc53a4833856226f2415c1db208120a61b69034904b16947dd48238a2a3ff240ac1a11f8d202601d8fce8feb15b47e947e98e1e3fa215fc1d7057d078e0e881e2870b0db41c2428b86e60a2a123c1d5048d092e0ea824a8493075412443bd87160ef23f2c1c71f591496289852487370e241cd42e386e20b8a0fdc1d303f507f60e981fc83f3074c0fc428d86e60a32172c37105c90b7e1b882de83cb07440f242c383ae0b0a3d4c36d1f410e061b6838086ff0db41bf437d86da0df221ec38d08790e5e1c4839687330e241cc439d87120e7221cc38d087110fe1c6843e88770e3421d44bf8a2a12fa261c51509850fce28c83f28ea71ea43a947a78f521e9a39bc7a90e6d06663fa81988e971fd43a547bf8fea1efa3e3c7f50f8d1e6e3fa87e48e6b1fd439a400f8f36003a3b2c79b0ec91cb63cd872c8f171e6c3c547218fd21c823eec7e90fb91cbe3f4872e8fa71fa43e948079012201a3e2c8090f89204641588288fc320ac3f047bd90561ef23acc8330eb11c8e41987228fbf20cc3ef47c190661f023cac8330f291e36419878c9007200c40847db90061f6a3ccc8030f311e4e40187928f7320543dc4781902a1e023ecc8250fb11f2e41287ca8eff20943bf45479046151a38bc8230e2d1f3641187cc8db720e436d4835907a1b6a418c8350db51fee41d86da8ff320dc36d475990621b6a2a3c7f90a8d1d5e3fd854683331d5c0cc47558eaa06623a9c75903311d3e3a981988e471d3c0cc400f8e46003a390c721001d1c7638e800e8e2f1c5c007433786de0cda19cc36f06710cee1b7833a8983145426043f18a320fc21fac51907e9421628e9084967f0dd459f41398a3a04e2835c1db20d530d60ee8c34a0c30dd4830506f872641ba819c1c920653fbe3868feea08f169482350138722404a80cc60b20313fe61c88ff8a0070e448014fe58712)) (q (ReplayFast.packedGroup 6 0x4a47e581e6a35f195411951ad8bf2043421e4d2b9a5634a41bb91ab8b3a2f628d4c6e50de2199a8d3cfd30c2a46964018760a3430dd41bb82cf059a153400a87709a5346841bb8379179a2cac6948b8aa3430ddc18f91a0a34717fc83751a19a56467e8cf83050616295a8cfca2d060e2cba8cec377063d34a61508d28a33715e43b851538b9a454a8ccc78d0f3943be38581c7056643ba8cbc1dd03b60a62304c451093918163048604a32b19ac34b4c29805a420461451938076078a8c8c0ab0376061a8c7c61f0c4e415a8c6c29b053a094410185648b9f030c2e7518b806a08a42b6918980e23f767ee81e6a30f05bc33f84d6a30b1c3c3118666a3071c4c3335181818a031c016517fa16e0e1219cc1610cd60ce28bec36720b545ee27e882f86ba20ba8bccfb1093545de31c830f0cb145d6187813d0c720b8a8b9c4a9095e32d28b8c14b09393dee828883d1ef545be08e811903692c4e27884f309be2c4a8b6c441092945ae27884f309d62c223aac8d30ea945a60ff829ea2cf176406a840ca167072c85951658cda435a8b1c6010c5d40e60e390390e1640443ce8384a2c306ec37e80ab22413ffe0dd87350e963ffa7d9cfb301d5446638481c92231457e068820905391cce39980eaa2bb110424c514fa29e05a416650d98bb243628adc29722b306b4180514f9fce453c1675157900e178a8aac6690d2d454e15585e88f2f1e5c0c251518b7a42528a7c60909ad45360a182f8a2831f143f8513b82260b32896c14b0935425637f9094a257420414e510387260e4426a50d981aa0a72864c7530f9142f636e86e1217313640d387b6a1631b7c3708c1ea1371d340c347978e961e5a81bc5cd03e220ea417c1610cd620bc0c34e1f84220bfa616c74d0d2930a6127829a984b069c26c4c0f83fe0a6414b86ed181d307e0ff829d181f06b417f4bf58e7e1dda5ccc4411f992cee126833781aa426a119cc29066e08cc5fa82af16762e6486c8c24980701e40164b99883e08ca56ec67d04aa0d4a532c3752259015601f80550059276e02a8084866f08cc208833715ba2fd44ed8a65173230940e685350e2230b41af8e1e94cb29946144be5834e040a532ca6513b608cc20f910294cb30a456e8bf5037a30b487c87a10e861c041af84dd13b608cc208841f082a16f46128c032212146c0e680cb0cd619a45f28c1f06ea05bc27f81b5181e04ec08181bd00d2020c59d8a650622048c0ae4e1f89fa3bfa5ccc233083e30a24edc9db1852108c11948f9839642c2119cc291c3e23e45fa90b9055e0aa459d8b9904663094787c083205908ce47c8e1f17ea0aa45cc82af16761c2c1198add229e13cc292900f228108ce70f88f917ea2b748a790b901fe30a438582a9173240dc0e68c2509e614945fa8337055e0aa48a68b3b17320d64064912b046523e647c8e1f217242f489d8c25039a1c4429a85011e1e032c081808321913c3e60f90b91e1d44ee85c90c91c3e2fd43868add229e13cc29287f1100e1fb43a390bd22822e6489d8c28a2270734870c7110a6d42f670f90b901fe43240418e1e9ed3152c2ad862e91f32b74616915115ba30b447c8c2891f7094c87048f997ea1c048a9914f1c3e42e419b88fb11f216f415782a91ed22cec5cc80c9229a444c61281cd205a40dc13490bd052e08dc798514d97ea453c3fb87a7229a0e028a9d0b9066e3bf48a8c35f17e9453e0de8bf4a29b2fd447d88f9055e0aa459d90bd1731445e2928fb3222d452e3f087eca2930e0c8a3c187228b1d2c3d25129817a03aa88cc5cb017a4172787cc0320260eec7874e1f97ea276c70f82b31851425e0cf85369c3f2b745fa89db225242e419b8efd06be0d646168be51c3e029c88c8b99049a416c0d3829b0b8e17646148c030e1602f484b511993b62b7470f80a7223230a28a1c6e921cd387e85c8add0156387a89ec20921c30b140164233852e08cc13950b9a1c210bc56e90b918522fd41548b99055e2cec61281cb0e12438419b88fb11f213cc29287ed0fee1d1c3d39141217a44f43d4819b06b20d7c5f28c2d049a416a8a0c0c9066e23ec47c80a722362f94874824d0dd20a5c1a9820102ce421a89ec0c9010603ea886c24502c2443285ccc25217230a4612913d15b944fe2e6903d8e1240f4292513d97ea1c24279852521621fc41ac880717ca1c24870913d173243a42e385eaa27b1c2489dc5cd0bd544361ae910c8eab0bcc16847338e661d5289cc7e10f8544de36f82fea26b1b7c37386c2a2671c4433a86c29de30eec77851318c8e1bda897c3bb0b9f173c1f9512d8cf20d44302c6050ded0a2e2e7828a8bcf40cc3f888070bcd44ae1268be4a253071c5fa51279e120f6478251258b6a0972891c67d06a5425e84b80eaa24316f488e511f8ce61404361511d8176173482e51158bf618ba870c9db15ba44548708c28a23705841ac8186a1f30d7c3808382a1c343e4055911917320cdc5fa82b303760d641af8be5185a093482d81a721ce171c2ec8c03017a438484e80eaa1f343e45fa511997ea0acc38581bb0b9a425c88bc0bb054e03aa88acadd184a13cc4ed80ab037630a421890330fe21ccc5fa82b30b9203ac1ac80b501762f945cc85d921cd444e27a86ff0a4940fe155903ea223439c887c6e906a54436335833aa2171c04884c383220f) (ReplayFast.packedGroup 6 0x4a2913c6230a1548960ea827f1049488e0279188a443146c28f8d71a43e35c4530521f894a12c452e521d85ce0b3a90cc26b0d7d484e2318cb8a42311d46b24fcf809e3f3a907c113025d080e101829ca41b00fc83681349aa711dc6a950c98d7218c2698d0c907e512f669890831af112ee25e84bb20c9481e30091e182260b4a8eec013004604ba8dec51d0a42404a8b9c4b122e50e66029857f073146862588c9ca33b324c2548c8a8e3b1c7c38e51718ab611728a4cc75198e0aa45dd43ef8c020b4a1f6c3ef07da4192549c41f152541a615990688d27441434951278a3e14746a8510986020c8a880c2fd17b10a2e061828aa0d31c2c2e581c7083a40ee7ee8384a0331c2c1bf4fdda0761e8a7d0d1050d29367601880dd1ae73f7403a4d71895230526a9c51f0a3a354a6b4c113209935962ff90689aa7045422b4d5187264062020c577008134f628e85211a7716ac1e34d1f89fa108c05581bb0dfa0d7c15991012291347633f816f06a5346e1af835d14ed345e3808669221134568938e1c9a17477450a4cff8e7e1f4c90c812899ef014c0fe48c38b0e17da410c5d901aa0b9c14e47ff8ce6134a3c3c5ab07951d5e0e888088d0f16dc1e645f785ce084a2a3c2e705a114f6327917086c700e401a8dba86c3094c0b5834c8507043416187571fa505de0bb845f19ee33e4694837506ee35546808d0f06c20b6416d82dd1abe14f42fb82711b2e0a0c6ce83690c460c8a141c03b19f235540848d0104ca34d47e987630e7e04ac09481b90ebe1e043b088030eb604142d1835719ca34a40e9836b06f217cc16186171f420ccc19a868706c6061c6a1828311861d1410c8547056d17de2b582711b2d14f66aa8d291a1e0d8416c8d5f021200ec6b585f71fa614ec29e856b1b2e483469a832d23260b0c0f987870eea091a2fbcd551a1e042401d845f0ec61cfc094919d02aa090467643619a524874084803b0ed236741b08d6b03c6042422f875b0ec6041439f82c1025617e40be8d8b08ea36421b0c03b021234a42fb81fa82ef0d840bb47698ada17cc0f382c10eaf04143ad41fb8eae1d6c0f3853d0a720b043b481fa8eaf1d9c0828cfe8bef099490843619a020de41b08b9104ca34d49078d2886c3343c238846f1b3a0d846c845f5837a45221b1c2c105860b641998187228a20a21b0c375057f1ae41b441779ad605dc68041f79a52074c1ba837903ed0af669481d306ea0de415e8359171e07de0fb81f50eae1c5c2d0808704b905de67b8d0f19f23554694837506f205dc69a832d241e2e320bbc1090076479c90692131af6365c2d0854b0ab60e2c2b58fd30eb61d9408282bf0d0605da15fcd2903a60de43188d9d0be61a2c3ab82c103ee2e6a0bbc03b19ca34a42b58fd30eb61d8c3b0875f000e041439587990ffe05dc69a91e71af6350c10c83d31b060ebc1da920723b233b20bbc1091a520dac19685a3048e092c161836106c60afc2df8289050e023c2fa85f70e1605dc16d9064801b003416142858f4e2082141cd2906d60a0c14290649a131c1c1c24cf799f233dc68e8377236e0c7a67ec4c5079133de67b8d1b19fa347c69482d906ee2f341bd8d1699fb346c69482d906ee0de41328b8b19fa345267fc1fb0a820b0267cd1bd19f2348239cc7170e7133f613f8d1699f334a41ba837706f2478416682cf2342008c2ad825d19f2342c69e826b1ae6354c13f8cfd047a35a267ec379238933e61ba8377059a0b3c2ad83790046097467c85bb23c234a437586e51a0234d413586bf1ad6350c13f868b173533e667c8d0919fe3594694837506ee0de4167855b242609ac69d8d71243e354267cc26f19f233f467fc23d234133ee3b381fc99f309b41318cf91a520de467f8cfb243f09fc8e2c37b171d46f615c91c50ada46f290dc015004602ca90bc31f1a7d471690a91c51a52362c687803b242e486c0f3921d8432350a90dc5f108d6042c3ad87630ec21f3439f8803087a04a42548614a43312a421e5217857246f290ac37506ee44ea909c37506f247a282ec5bd20b9484669a920f84fe350a906c37506f216b48f4520b82ae04a2904cced00623402903cced00a235d2902c2ab05662912901c5ff20bd47fe08581289a5334a48ff837706f2161c10a9201803a004409751ffa3f20ddc1bc8587042a012c3d68217047608d46908ced1a1e00d40a980710e4e1d740f151ef82b647ba8fec089011634d48f38d7aa3f709ec13985ad04b947e61bb83790f5a08e46af474f8f1e1d3a8fbc5530b8947d62ba86290ab617128f9c2ab22a61dec41d51f185660aac5d0519f8b56400a595d19f165547be0288070a3db037403751eb8ab618aa8dec37506ee36748de8d54a3d3025c12e51e786ea0de48f2c5b7014609728f1c23103dd47861ba83772379477e38f87b0a3bb12a42588a08942b28344cb84a71429476e3ae81e6a3b3055403851d78e421d8a8eac58f00ca08528e9c01b042947462d58ff8a39f006c05951cd82b601c28e5c3f71f8147262628ff88c271d844018612a38f17fc31451c586ea0ddc08f860b05a9470e2d585c4a3831ffc2df51bf97e60a9c5cb51bd8c020b3a5f3c35917cd46ee23d8132a373008c09a4d2b8b46414a694cd2b1a520ddc8dbc59d064546d62ff91b38ae218ba566cacf159a0d6c56f51b18076))) (q (q (ReplayFast.packedGroup 6 0x4d4a7f0c0351fc13f7e01a8fdf03c54d9e030932e95d74cec5755365839606fc0e28a20a6c708e488453618b620972946c19d25194d7e063814700cd4d6e9ad8ab0a68b15249a2535d803e006c00882051f5e019a624cc7305522ee2575cc8715d60d74624535b950e0aa452853598dd21b8430f86bea6af2ab454182a914994d569298ff2a2f34ba48bc535383be15941649086a5fb067497e4aaf955e2f829a8ca8303722ba298fc601263d4d3e0ee81d904ed4d3613780fea6972f041548c7ca6674ccc5de534984f20d4412e53478bc23cd2632cc65083e105463153458a96176a9a1cc2b06be2b6a9a0c63717a14cfe37486ed0ac21834225802ca67b2b0c1af8b9aa6772b6c1ac8be2a5eb155c97a532f8dea1ba437986e1265d4ce62d783ca99c3338464082a9178d4cde611933585522e52999cccf055231e2998c095012606d2997d06704294cb62528a98a657129443e5329894a292a5f2c19b17c94c9e2d79002a64b11fc24385ff0c554c8e1c9847ca6430454097531fa5ca120a98ec1a706a94c4e2589312a5f7067497d531b8c3e1832943c0cb01064a1a98cd01b05f94c5e1878b8aa62b10645cf5313895e31ba988c12316654c3e2528aa692030c0c121487590ea0c3c480530d90960c3c41f515b83ba076c0ef915aa617077c18053098f8e1e92983c1db03b2090a982c5550ab6176a418c5190eb219b44185303833a1262980c5031fed4bfe17e82fb028e084297ec1ad02054bee0d68100a5f3110c24c52f7834a04e297ac55d0bb54bce1cf8494a5e3076c0ef82faa5df406c7e648318fc220c2976c5810b3d1e5e19c835d02c21e5a923c5d5248d4a2e8c7928a9e1f10bc78752eb83fe0c7467d5147a28e0e02974c393071e1252973c14b06023f34972c1df0726182c2b245ed833a17b240ac1ff10294b8e2198484a5c307740ed9156a5bf17fc31752dd8d7218b296dc44309294b662b292d788863f3296ac6110d294b4e1dd8d30a57f126c95f8494a2731d6489c912ea5a3136c0d2849ca59f048c561474d8e9a0612966d01b09054b2e0918188a593008c00e80d6a58f052c18052c595b6048c606507ba0f614925bbc4a716ed1db63b68cf6a587066c26b52c18a0a121a95fc14508b54af60d28300a57704f492e4ff18e1a3fc43d4529b894e32da8edc347036935ce01a8d72925b046c0da457f925a388a1cec57f073947060b7816708b533ee0a582fe900333ec3ad47fda3821d7a001c7fd1002001c3b2800303cd33de2bf8cf69053046c94d477f8efe476a0c6c1bd06be20a20c5c7e10f3d06260c4818d0315405e8419017052d4ae66708ab1256f129c66a52b59802276420d8c22a567059c03b52b18466262c18789c8a55f08cc5eb830f14c54ab65b0841317014aae0308212968728f45aa83071685371e115821f1b8d4aa680d8300a54f4a7466247398e723a82952d29d156233142568ce098cb31fc2098c64a5472a1c64084ad18e54a860b78354a4ff49fc750529f80ca0842948c0cd2521466638381c323314a2e37486e125154a7694e8aad09562a7294ec4b1095e32fa94dc33f05a538f61dd8e3ca533433c4ea52979316275c94ac4b104654a4e4f7898d096227aa7dbc72b0eed1ece4de813283fb3edc0fe476d8eda1ecc7f25199a2ea46641c0528f8e164a3a816c42f20594a4604b8296a51f178c4068380a51b06b407d528b8a0a1af2944c5d908614a1e2158102a50b45bc22e528383fe0bfa940c3f91f8149fe74f83d71d31455e06482968fe3455c3f8527d97e608cc93dc31514c549e614885daa4ef3a641ed8e128e730f84709412b8e7204aa93ac42b0bb549ce0cd81a701f549c61fc9002a473042491c42d58a9a152417385f7003a0b52141c5f9050530a68cb8c28a31b415c8c6513d83be44f288ec2ab22393fce2b08ff2a4cb191c9324d9d844e36728f9c5cd23e51d560308754a233107488c516188464582875c70b21d543ce0e390f29fab0de47ea52558b024952554ca691551490e0e49242a47b138491e526f8072079a936c03b03cd40e61599038a25f030c897475982ca1d622e4c1c90b91494e0a392529acb117c6b246098c8e182219cc35d067143e60de90f8937b1c444de482583aa20923d4c70d0f51468e23c91a2a4d7066c0d38100a4d302242d18248a4cf13141e652658ac615847d8802d074e126a931cfbd026d49860678408a25b193c896525f8b02160c37b525d8c720b8292dc573048549661268d1ca4af008c00a80f9016549562d3856f0ac9017e02f81b4a4a7081417f5251847e4092927c60505a5493629080cb036921fe0ed838f0b1e402a43ec87d10fe15924c2c1bd038e070c4c2496392c6129c4bc524b9eae0f5c7a84cd18a26145c6685249959e2fac0918a56955f0d6456c4aa995522abc55484a319a1491e2e88564a48b1ba43db5243855602ec2128fb32065393e3868e4ea48302f420e85cb07e948fe37086e90d79359623284711b4235946c7523d82c648ee0df8186a23706f488d52398be60b0291bc48b235948d62ff845ca4670ac407652318c0218aa818cc91197e106c501480983a220248188824a45309348be4b5f882a2d7a25ec51f0a4212f27e5cfcb24513f6e01e80971fb5482e0858465241548be2358614a45b46940f3522b9816129c60352298076) (ReplayFast.packedGroup 6 0x191c97c52eb8c8a4baa95dc30f25754b6e32392daa7c715ac93753e18e26429267dc64f19f54a7e2c7929ea4e316bc9384609828a182225dc515097534c628c8d3099ff042c67f5121884644827fdcffb27b74f6c1f083d31c594f7e7a08f3b07c2388a54fc3d31e7114d60e6853492c72a7c660488ba7be258c44553dfa656220c254895aa65712c4995422d845a1dbc3d053dd8b5e0f1a9edce3507aa3df28d2cb8316ea12a451d4a9d953a32fa30cd1a50c314f6602c93b8a7af1ba4376849d27ab069426b53d389ce13cc65e53d1814213440b852ad87be3c1a5afd2ad083e2d7a9e7ce4b08e63c329e6c2a1055e2eda5d6c2a117594f1621780fea66f032407d4bc5a78a4e7254ecbc5153a4a6e24f8aa6978b12b494d4ba5974a0a841578bc499034cdc640509f8e12427c2f44b27964e2d4a9e5ca3d14620aa45154b7796ee28fc2528a3696ef12c45bb53c3a7864e729e4c4a316e91fc638487f10a4949e62c59278a78f15cc97643fd8b120ff42ed53c5901a179285dd0bb2787203472953c1a10a1e1a9dfc1dd03b209d2592cb25169a0aa45b64fb79f6e01ba9dec2271fbd230615282af118137561148dd4a77715b478c53b98b1608429dbce7f0ada3c329dacf4308d63cf29d9c5f30c2d27ae28189eaa7633c342388e4aa75f010c9d6c477211d4eae2f8861698ff0a945224ba598fe0a945d24b2797020aa4593531386b24c4a6edd3ab275a376c6e853ad844608a473953ab9d6e3a3c10e8df2a75317447fc93709bb7086c6ed53a78a0a14d2535c30914d54e961ff9004a40b182c90253a38076370a9d0c56b03cd4e7e1ac891ca7370f4c78253658b62176a9a8d39b26a13f763858fdd217d4c4e0b085f4985f0c3c61752a3882a44ba53ed2a3262629f29a8d36526a124c68b7845690eb21d4498539d8e160e1299bcc7909522a0a53eca7d150521d699b831510e94cb608487689ca71c2c2f44a7d895629f22f2c70b0bc932e60aa8e52953f32e42538a9ea2e71c2c2f286cf901a42ea19dc6cf067529a68b98a69265a2a6a07ec19d035a03f29cdd365038606f45135399823e120a9cbc24d06ce09d297ac0a704e51306334816309d213023a6c6e902ce4bd41aa46978e9a1a5a9cac39327270064015936b825e11fa856c16926d524c6498888c93e3111c287499b9792266c4f8409f8b5e0fe41e3409b8dea1bcc2d8825d013e026c0da50518a061af27bdc1c9215920f68288f7b107a0f8c7be5391a0c200ac16850ad815613cc856510d9c4a03746f950c383ba076413949e189f6430a4cec7952219266e4cd899d06ba27828cac5bd23294e3e0ce8532a71b1414360538b8ade4dfa9c4c4a917d94e1e01e80b293370d6c1af899aa707141436151f1a3e24e0c6385385838606e44ce5383854e2eda9c0c9e514060aa44df537f8b4e171290cc6e90dc209bc90c47498b861592073c74901cd4df690d8fd6a6f70e7c896532989522702902c11f08b546fe28086bca0c708cc4e68315131531268a28c82873b014c1ce4bc993ba0d7c4cc43ab8756019a5dfcbbf237d2e8e5d191bf17462efe15582b3171d2e8e6248ab193b2273415489ba942b4ae450a82ab17824df49948ab0942b342c50a937d094a26424e1c9c7138612c44c449c19746418c4e049c3977e270a5d1cba305560a9c63d4bbf97920acc9c04ba397460acc5df49c39386284a831c9e70552282a5e4cc7f054e2f124e3d205138e32141538bc8938f271c8315205a6f62862558cab114a20aac4cb4989a6fe48144c682a913114e061558ba4a6ff2a144ca82a7149d4df65268aad0556264a4f5c45d0905270e4e182a913d54dee4e389eea6f30ebc9bad12d06452f069b98bc7094e2f029b9c4b109522ef29b7c11508f94da680d920708fd4d8e00b802501654d6e1d18066a39f00448e75345a4360b4a969c51925a54b4637486ed25a14cde43a830910dd24c64988307121d4cbe2ba85c4a5eb1bd43798117125931260418c48a56705ac9594ff3839a032c216810092ff1c2c1c0423785fa08dc180409f813e4d8246ac97f125e0aa446a4c838e0e0e02623cae9188e0d746414c499892169c2c085db25ea31241db838f074603fc13780af25fa01f437693370486076c9978ff324a94cde2cd86ed04720c8c9b49362a5eb31242d3842b254f16042ed529d827a0b7a624d2f501fe2f9497e86e1214a1ba437692b725d241c424d8499073e0e9c98293450bb6157c2d89087023e113c22283550a0e4a7462492a7047a09ac17e86c317b24dd499b936f269712c452b52a78a0e1ba4370827506d2338631786bc98934a74670935b095a312294ed2a7253a3384256935aa61f0aa45da52f58dc24294376842b25ea160495b85db0abe4c3c9469333875e126a987c6f50de61bb405880af01e603e47d89179036a12641d3811d210d4ae695c9333261e2ab2999c4b10952333a6b8cd7104654ade9a592b726664c3c9ab52b7a696338495b935aa6974d2c9999357094a29fc1548a4aa66712c42549332a69733849ad84a726954da62ea85d101964da4033937326a54cde99b8bf0a6d74dac26d53778c020b429bad3471e614dce1c892f526e3032c204533ba6762fca9b7c2a926794db620a8af6a6d71364224850ea637031c033444b8dd21bb4225931aa6d316241c785d10746)) (q (ReplayFast.packedGroup 6 0x332c1db8cf512b632d42248447248e101c20683c109a213140cf81b100aa121a665c39318721f2c21385170a2610441cf83a112b632d433d8447248e15941df8fa50f6e2ef40d380cb09b2332c2818cd3161a353e8b08cce99eb1134220894f1421333628b85131829332e28b851310b628241cf844d142132ce0b4802c98ef11b42318d93098a3632624c2af178930e6289851917fd2f0e22092db22da125c373864b034a3ec42b283c509b528469238407081a0efc0d694030ac9281e0d281ad248a136a200c1a70802136a3e5c5190a2a145c28984111422281c6648ca10f962a8e24b8495035a1bb42064a0795462f0c295c5170a2a333461c8ccb082231dc2118a07039a4ff429585309873104461c4bfd825a190c9814bc39546104450886d30a3214540c886cd178612640ce8531025a13745fe8c6115ea2a3c6528ca719460c541af85bd187f441c1c04bfd978628449794bc39422104436f8537033a125c29784dd2146190c551839f0a3214540ca81910d9a318457a89f7151e3294653831506be4644585d14507012a8e2088a111b3e336c38890a30a6e06745518bc30932190c1cf85190a2a30fa551c5150a2e281c2118cca9423145428b841114222ff46248ccd19b61c4465984571616428c00a8023022a281c55180b3024602ac67a4c498822284428b851517fa31dc6cf86d90322332c585835f18921374344853122e607341598a069893145c5fe85151422104461c8ccb18ee14ac29881cd140e0acc6a7452b8a2e1454585835f1996146464b86d3032214ac21185bd140e442c157928716e530e628b851518ee14bc85184dd140e2c2c1af8c390e8e1e7c87c82b3199530e60ca919097fb10442138a111872367c28c851518920e7c5fe4cdb8e224fca624c5190a2a2f0c624812d0a6e26f436f86e1076e126c2cf81ad010610346308af513ee328c68f8ca69893146428a8195032206740cf81cd093601d436f86ed0a5e4fcc20684dd194e31846528a8f15ea27dc1af8315189246425e1c5190a2a2f0c0ce819f093601d4376840d187f323465284af151d2f0e09685370dbe1b84388849b27de2f0a61cc555187e14dc36f8c3908aa0e9495f4c39987e14dc370812d0aa6146428a89bd0b8a336c83883a5035a052c2068c390b2a31846538a8f19460c1c19385bd1acd336e2aa85530a32145428b8c9708ba0e8401183cd080d30fe28c85150a2e06740cf9071192e0e842ea840c9787146428a94231919284628985150a32328420887cb22ce2f0c28b8cc9225a30fc66d84231422032c20686ed2752126c07e936701062dec0f98d2ea86b101c20486ed035a1272a19c5170a26333c28b851308224dc42118a08984b101c20486e9184943de0b790f6a86328042118cb6a847146428a9422a85f0f4c6cc52d1a5a2101a33dc6770cf61592a16c0cb081950ae5078611141950a637683ff093946e600991b8a84f16f46cc54258b06191c2b25423994a18446535421808a1dc2a0fc46d1b25507628c85170a26327464c941b8e2614ba3ebc5ab0ac9024628c8515012216941de47cb8a32145428b851319920e7c650446b8e2214ba213c54b1b3e1464289941d0ade36641f083d31a0635f48e48d8d28361f543e787410eca1f2c2b98d2308d61f5c213446b81b2152c2b3809923923634059802f007a11ac0f3806b19dd50762b791ff9b320f746c944398a2a145c2f8843888d700bc0218d1108d647faa0dc5f10a2a145ca0b5419813200b2a0bc46308711f5e2f08d448f9b145c289815508ca12d4a0887cd0fad50560aa84b4a8271f6c25a54118a2a145c085843aa81f0454016540d80a20e5a160c5f90581502e27a835f0b91502638485249fe3072c7f854078c361884923540586ee191437b468781461a1a704ce090429500e325849aa803181416751a78ada469a068c0d104254ffe3088232a7fb13f42728b0aa7f7181c30186f6a7f31e1c7e0877f819a0a6a15bc77f056d4fde2fe85fb0ded4fd62bc86308c83190431f85648e9317043a445e98b9610742f4517f838e45fa1bfc64f06fd4fce282852ea7e30e7c81a93ef835a10329f6c1c700d60ab48bfd17f01d94e06159939c977f16442cb900a970f1c3c35e445388520e7c8b340758c86126a039c45309b5000603a800100e52d563898b29885214ba4d2c9a5165226d41538b54964747c49c041278b96049a558c54b0ab62e1a4d4cbbf156126964d482b3055226924d4cb23055626a2670c7130a652e1e3388ce096af465c016908100b20a724dbcb57136e0acc5c3429f83b60a7a9f5c1c7217548d6243923508fd1dee0e38382851b17342f4877b05194fa68bf80eaa79f4f3c78453e7883a43ba954c5b3078d438e9778fd086ff052c8968fcd253e4aa2096c7130a6d049e38590e306fd00160968005024d4f966068beb13a241a45fc51d78ade154c2d490290b3d07460e8821d009e475c0f14e49844e4f8a5b1cb5f082a26ac9f08b628bc70eec2e586fd0b7a139433485e310161e6c3e384c31883064c1f94b4982160424793417f82f605fc7244a7386220c145394ae595ca31041ae8c68956b2ad45ac835d1691311e5578c46a62b0a449ec4c878e121bfc6434ba5854a4c52593cba5164d1d5608b8754a2c30aac8b052798b6249e29d3c711274d4e160e09384a5f3) (q (ReplayFast.packedGroup 6 0x1a442088403073e3092201c69117020f0402a85110a26109c0d381b108064fdc24e86e70c96135c220894f13c1109e34884110baa1ba421345d588221a442ea8b8107820154288851311060e7c20693d70882253c46748838bfe135c0d281a928524fda348cb810782015428a85170a261044664895d12b632d4348888319a6187c3398627248e42e41df856518060e842064c038a26145c5c0895d12b60f0465a80551106334c313861f0a2a332420886910ce6491c85c83bf0aca14440d8925e91072e0428b8513199e1a0c2118a090196220c5c085130a2e1a443418515199201545bac3bf265e47fa5b1c67b0aca0efc26c47cba32600ec08490428d232e0428b8513078232d428a8cc9161a140c669805509ba256c4ae860f0da61b342088ccf0b7a108c3488a09105a032c3a58883077e300c5ba8b6319a218743128641248e470c3e54b638a2e144c5b18c78980706540c885170a26020c63c835f1ff92e0620890fd1702300c27f8cdb0a55300e5c083c10a2e32dc21190a514012e062088537033a067c3654afb88ea214a54cc4c510a528963168054940f143c8c3440582de19fc1a843c1880a0f0466649b38ae201523ebcfa107010f0620285150a2e104429790a31826137420280550c1e1b4c0ca86cd0a2e14041e087d7144a29fc4c8835f185a46423ebc40500aa1b4c0ca81910d9a145c3eb8ad48783145c1e047d78c1e1f5c1af8bec88170d7c3eb44058822102c0cf81ad080a26cc29b85150a2633744fec643206926ce20581ad08be01543298571222a40d2202c40b080a12744d984110802101c262864b0c8606c4288805527ee117c02a89e10aa218ba4f9c385050b0a1432c49e1919e01524d9c4050822102c24e8aa308031b9c2498400893b06c40d6851108221bdc1cf849d099e101a202c40b035a1bb4202849a919f1b648ff48b99366108c5c047cb8a221f2c67286f70996364a441c4110f6e3274229937f1b311f5e27d8c2d13c11f2e1ee8d988bab17541d4840c88170154208840b0f961f5c2ff8853873e2a8a3ebc6ed08be0e7c95f47cb8822109a36cc3910aea1f5a205c4110816109e1cf840c881701542b880550822109c2ff86ed25d217442ea840b0ac9114e02a857509a1109e3768aa309320ffc503440b8ba21754376841103b64b9c205852f214614dc2809363033a4dfc24d83ff1ff5102e0ed85d90baa0154289841112ea233c4838423073e216c1db88830106400445c830b03e634b202ac4111b3e1f2c02a840b0db214dc0cf89f3084e31dc862442793e6015420886d90a6e06840cf819d0f9614bc27f90a30816109c288845310aa214c22489fd0dda491c226849893fb19ec37b87b70c8e0efc2b2445393e6015420886d90f9614bc27f850109ba102c2118b0518e2331c0ca86cd06be02ac2fa845323e127ce02a87cb08221b6429784ff214614644fe89f3084632424fec05508221b6429b81a10f9614bc28090a30816109c6cf85190a2227f43218bfd098e1bdc9bf8d9f0f9631dc26849fd93fa108c6564a97884627ca36cc4110f96015420586df177a2a6438887130db214640c88a9718ba32546498c9115e216f45b1842306be2d6c4f991731e1e0aa45d54a9780aa2a6438887131b3e14646568a970b7a301254bc5191b3e01543898711153232b457d8c6919622d8c54b8b6496c71b640c8831318912bee28c8d9f00aa1c4c3888a99195a108c4fe86d9032218446018c6715f63c3c1af8b63055e45ca656ccaf0c2232b254bca9900aa1c443898d9f0db214640c8842313fa3c3c6018c6919622ec454b82a9178932761e98d7c952f0c5454b4c038db214640c886110b7a319c5d78afb05520d7c8b949fd93fe18444fe4bbd89fe45740ce85309533102c507c41113471b8436f93f0889315542ac83a91421102e02a87cb084e367c28c8517082211244d186e10e261c4464e8cd919aa108c2de8a0d039a102c29884c5238613fc9098dac9347104402a85190a2e428c54c80550f96104429784ff2146145ca188055082214dc0cf87cb0a5e14042138d9f18ee1edc2e885c509a350bc6be43c18782283a224c0550f96367c28c8517082213444d18611089214bc29b8501033e327c63b87b68893367c4d1861109a201543e585190a2e1c4464f844918ee102a4d1c41100aa1f2c28c85171346322c27f8531039a2a6664d842313e9268e26880550f96109c2088a9909fe336c991852f0a6242f40cd819f039a0efc8e18ff7081a145c4d1842312be43524d1c517141e282c4d185bd09fa36ba54cc7cb00aa134420884270a2e2a643888cb71976108c2de8a010816470c6cc4a998a2e31ac0ca81910d9a14bc85184dd0a02280457f8cbb01562a641af8315228d134602a87cb1b3e145c20886e10a5e428c28084ff28621126329861128560f062118cd680ab145c2898c390782104461c8d9f0f96015463b840708121bb40d690352865015661c85170a2601541e0c39f1829015602a8c390f96145c2898411154632d422483c124c111263e58411084e30e41db85130a2e2a8c4ae895b0906112433b847d161a140c669803f22ce2ef4268840d0dda333c30684230226300c50444d18a2e144c0658d4f1411112601f9247080e10341df80cb01a615942ca808480ab30e43e584270a22145c28984110726) (ReplayFast.packedGroup 6 0x91e7118f3b07aa3ce20fec1d3269d07ee2b785c503f3154c2a5859e83ef155c2a7859e83eb15642a8859e83a7157c2a885c483a315742a785c4815b077414f408fa25a4a7c67d408d86ee050c49680538c8a0bf2001cd2906ea0ddc1bc8d43015a34d424e81d31a0233e46aa81d119da0884001826b1ad60cb45ce8b2105b208f46af40039a8634a40e88ced0442013c0e98cf91aaa014c6cb80ad1a6a168c24e8ce506ea0dac1bc8d2104ea15ac001803503fa079c1e08369011e02343ad857d0af61a0c00387670b7e091c0fc85df066a0b6c41a8ac3171e06f43a941d183a207dc12081f483ef02b40e98cf91aaa350c24e8d2906ee0de46af82d9171507d60568d43093a0de458e41d19a8634a410c81d083a702b40298d431a52029c13b81d30442494467641d3815a34d40298d971a86127493487770e56029c69481d319da482402791ec83a702b469a80531b2e350c24e92690ee63ee46948cf709a107469288d20815b0de41ba91e51af6014c6cb80ad07b63402056c0531b2e0de41ba91e51af60e2c6a18d29014e098467c8d2102ee355410c856b03ca1d6c3b28105015a0f5c1e98d911b063f6c6768035275e362c2fc81d2815b350c69482611a4208641328d6b014e33e46aa80531b2e15ac0f2875b0ece1d940bb837906ea47946bd838b07ae0f4c6c88d831fb633b4027803503f24ebc6c5810d05060af4561405380a6350c1bc80ad04c609bc69a849d1a0207446aa92151a1e05e456141d19a0234a41ba837706f20cb45ce82d91abe08f402b8d0f02f22b12056c0531a860dd41bc81d1093a16b4134825d1a02348401c80231a5208640f1875b0ec61cbc15d8d5523ba02b20e9c10d03ee0b02056c37906ea12748f28d7b01160e2c69481d306ee343c0bc8109015a1c5c15381f515c10746690805306ea0de42958d3523ca16b41348d7b04ba34041c5808b1a0200e40118d431a52086415d8d5503a2078c0fd875b00161d9c0fc42bb86ea0ddc16641d19a02350c1ba8379171a34a410c803903c61d6c3b38cf71aea0aec0e88ced0a221d7c3c087630e5e0ad41ac80ac8a570d5c1ba8379048a09cc0538cf91aaa0cb45c640539a8634a46b582671a6a12740298ced009e0884138826d1a0248242008d2080a7350c6b582671a5209c41368d011a4247f401c80528a2303841d88d8280a707f402984d1876635d20fecd351a52127410c81fc893b34a413f8d3488a7399c2328f8a8893070c0e3899283e70c140f98ea682ff05fc705817d1c35109e2b6922d2755102e20f9408880302240fec4010a7614e40fe82488803079c1e0875b0a7e001c12443c19002079a1dfc0bb0e650c3e3218494832b189430e856483230de42eb86f680ab104436b83bf00aa183c36985190a2a06540c886cd0a2e0f0464b8c61081611246538427025a3294187805523ea114c268430f89ba318430784751f9a2bd4187840088a70efc1e390130b5614aa224c3bf00aa1ad426890130a55109e57a81cd13ee13741af80ab084d102e28c83bf0a2a104436b8c6100aa183c36981910d9a14c429781cd151e2bd4389871113ee32946518ca705660c541af844907090f064d984110dae0efc02a85190a2e0f042aa8853033a102c8388af2881741c420886d70c520efc02a860f0da614640ca81910d9a145c62f8c9f151a0d7c2058c8b09fe507418a84531935112622486928783104436b8629077e01543698519032a06443668517093a17f42ff851118be2bcc43b84ff0781144602a85fb0dae10445de851090ef327c645860f133d144602a85fb0bfe17f42ad84110dae18a41df8bfd0932069426d900323ea14aa24ec4110dae18a41df80550c1e1b4c28c819503221b3428b8883093a24dc4a3889d10ee2494220840b1265127620885170d9a06440ca85190da601541df86d711060e4c429819b0c5219ec2b2851109fe12748ff46298e22140429745118822145c3668191032a14643698055077e1b5c44188530342183c28886290e2614bc26288cf09a2169c37b86431916317c64f899f88162a32467c6d7039a0efc28c899f08462be2441c8530336183c44188cf09fe18a45fe8c8b18be327c546840b15e5233e26b86dd0a5d220e280813890a714dc298812d0d5613fc31446d7877e30e2295c52b1b3105b60b68cb28d2300f4a0c45d58ab618c2295c3e11a05127633d86d909b1109e84d8694877f0efc50784271999114e22486931905109e21383bf0e220154208845309fe2dd485e4453877e1c443898a2488030d7c2004427877e145428b85130822109c4d18cc8884f109c1df87110a55112602a860f0dae064436685e113e5109e50783be88070734298430f861e0c541848a70861f2a041878c3288031a548828c828783135c0cd8530877f01542088691077e17fc1e0839f28690efe02a8571077d0f06208842708062a6434843bf88221a44213840117020f042888513077e253c220885288030e4c1c8838f25a10efe9238449142219ec2b283bf0f6e06c420086f6884f100c3488b810782015428a851308222bec65e44038d220e7c34880550822100c2ff8aa28807104428a8b810a26100c4b589690d2226cc923840d035a109c02a9403119d109e5c085130a2a100c4b4896b0d2201542088453084e50d420385ff248d109e1cf86908807))))) (q (q (q (ReplayFast.packedGroup 6 0x333e3038454999b107c2de909e99973eac86c4cc7a4ee3a8265dc35f15992f9e5f38acc996f1abc35186f6996b4fec22d4cb3837e138483d4cb189be13cc2758b00995f13d40df9094995b3a6401c8e2c868716d41a1825c8d03131c3404ca5994a2cba653c1cd025922ce45d88b3055222da652cb3905522c72651c5a70b521bda64ec54923ed26ae211841513550e961d28c938c9e4b9a50ccc9314312c8659082b1055e263250ccbf31432276264dcb3305622742649cc93139a0ac45974c93855e0acc4d34c8ba0ae15942d6829a98d30bcc8ed4c138956304a62fd2c514c50ab61568a3c98931b743064c338d3a1a8c2434c2d8d521abc2434c258b4e16b485a4b8394762e0c2578b6a982728d42588b6e980712c45764bfd852209da5dec41f084610544fc4ba79d420f4c74c4b81a1b24ce45c04b9d8a9647aa12dc25b0ba642d25c6c6931717047c7e64b819f820a625bbc4a9196d2dd6128827496932f5c531830717e526562568cce855b26541568a849643261c51882b314792bee7fd80a304ed2b8630d86210ac92b16611842113b12afe0e681009547271c99489889533271c4c484af164528661568b38936f26dc50c82b1055e27ba50cca19055a3212538ca0314e22db2549ce5908e23d6a548d0d91f8129c61568c70944b2af455f84b114352846222848294172ddc8d249f79e7a118c7a149f39cd211b473249eda44a3b7a4f5ce1704fe09224f0c3e11c29271632283009367131428549afa79a2e841528c70933f143c285899d898a120a4a3d0ad0a1502a62ad80a8926f06b414e4833871e0e9496c42a3906624dc15182a113d924de4e282ad174d24ce06580c5079511461c783a5028a12642288564925b17fc36c492584f6025c13a48cf88ca33fa006c32d001a092a441c6b5265d2006064829c8ebb06fc27085248e4b107c279909e8bc710542f1471fa69608ca38bc42322a51a4e32792c6887b0e7c215942c8733095433e8354815309447f1406d887a0e647448ee900da15ac0548deb01ba36747e7815b1d6608e478d439980da0e6411e8f1a87333ba403680a91bd6056c3498725000e1ed403683e11e4a0f8c79483db1e460ebc11a83991e411a4e10b800101ba3ba221ec0a91bd600c4036821707c23c94396876527c63a241d7823d1e4247bc78d438d809e233a054c3e1076a3c92036c3e11e4a0f8c79483db1e460ed41d78deb1e42014403685b701463f04343926707d212e4793848b072e1ec438f838d07c23c941da8deb075e3c841ed8f2307c63ca403685b70146499c79380a91ca23f041f4805109160e5c3da876510ee4a04795880121263acc21e8e8881531194054406d9da601b4774438d8be2505a0eac3f9200901b61f08f25075e3c841da8deb00a200c406e81d500de01b411381551d12015c72841d587c23c941da8deb075e3c8402886931d66161c04481d5071200c41c680031ab20f8c79483db1e461c940038717110649a4695810704fa0cac108806100ba06d426681708d2703740188692871b0f8479283e31e520f6c7918ee9076a0ebc6f58f21006203740288925125a3b4c1c68eb30d2708847db8692871b0f6c79183e31e520f847928ee9076a37ac06e8925125a067c2dd80a70b0e1d74009801b04220a6c80f838c8ebb0f6c79183e31e520f847928ee9076a37ac06e8925125a0ebc7908051006216ec0538933126e3c6c115806f0e4e1d7472480571d1124de2948947126e0f2a4a3c42b039d24de2a591e304ed24ce1ed8f2307c63ca41f08f251dd20ed46f580dd124a24b4769808903aa0ebc790838900a200c42948e5102aa01b439280070e2e49a40838b4904fa131442992670f5a142c283855b225a27aa496c3af1e4206742db80a31f82499c2158f27092e122c50589af055e279a492c3e11e4a0ebc79083b51bd6014477480dd00620f8c79483db1e46085c03787250e4e001c38c875d1c923a2411a83999d661a4c1cc80a31da520060018d591e5620047e4907887333f941cc848b07d233f479348cf84464732429c47510a5220e1ed8f230036028c1088ed304fa49a243bc5b309960f322a2c687066e0f222a0d4130f61027604e83fb079110f610e93e28737132c954438da50209da092c2130f5a017414d40a982aa042c1c6803700a2122c21e85450a820e6c3da87410e5a003c09280a900d910f60aa810b006e0144245843d0faa1d043968125015601b2429c5ff098a116a400c5711e551dce85b80e88e9f04f43a792ba8ebf06ec055911c8e5f13f441786d30b761d144ce82748de70d6485f46d7860e0aa49e146d382c20d740c345d58a961752366c2b313a11a4e13f92688cdb15bc2e246258a3e44c22fac45f02664f3a2f3c6fd20b9063e2a685c482cb0eec33681650eb2130c3f1818f0f8a0fca2efc48724ce120a2dfc14b0c9e3f4418081ff065103be01f940e81d303a40c780ee8afb15f45568415152115f62098a928af71c040b184e90be914fe05e93e68a73137c1dd84c38a4a452c261452b88423dea288c6fd232913462a485550c61127621285e687834034897438b843608746ef436b9baa3a9a16cc6e90de61b8492f900085834ed472a42a7854e38da15ec3df07ba38d215dce9b07aa3a62153cf9307c23e1a14fc6ed27b20bfa0f9c2a103e50a0e2c985990ac9) (ReplayFast.packedGroup 6 0xe4c19c817311c20d7c473813711fa3eec35a827a82e70ce40b985050ff2238219cc437091905ce06181730672124624889510a87336443d4491893e128c44243398ac2153c2ae855712962574256887c85cb11947aa4173818613741c8839305ca05cc4ae8959037e43dc281891912ce19ac19c86ff06ba1e5c3ca8121104e41cc307869482e70b9421b875f02e60e4c248848b1c6112461c78e2a82e70e3c1c88393091a05cc247cf7909163dba0b9c179071e05cc2458d4308f639721f6cd91090505ce22f838f0726212423d8f7302e606fc28b848f0922186437f808b07263a746c48f8d00721a143fa91a70eb6150c3d583ed077918661c98e9d1f1a00e42b686190fe921260bc83931cc512361c7839309191d7e1c78391072625ac87b8503123a25f41ae848d9eaa122c7a742e5818614540b182e5091a25ec4ae893f19ea23441b98885027e06e46a7885d004202ec208872312ee1cc405582ab01d51d46211875e891b0b94061843709ba06fc470848d12ca24e467a88cb0ea20d7c1ac89671232188c38786750d7e25842dd87598b9a0aa420f909e8ea333d4465838f07221d4442b937112c2104466e47518b922582246c43705ca238443788bf09ba09f444b848d0ff2238c3a880cb10911d461c783910812103c20886ed230a0c0c7278d4f10991236253848d016a1c340df816309ba0e3c1c8875120f6104420488788ea312e4090922720e5123624687590e1a0db40df81630a2a1d4439187470fd648f41ea875c891b0e3c1c9848d09223d8244bc4b90176142c1b681bf02c6145426e83930c46120c09088970ea21d1c0c1c0ab0305225e1c78393091a12447b9486f8e1a06fc26e89451a9e33d443188d70156108488b484b8156490a010c38f076e167401047f986be23f2172c4b90186137401580190726142c17282e112f51d661c7839107263d742458f6285cb058c0df82e50e9f15842a7855d0aae21f41dd841311c21c3429284c30fd61b443e087df07e2122c25f42e5805600641c984a712ca0b863118d8a818713741c78391072614f4974849719da18d437386ed027606940d684db081e21d429c82e10f221e343ce80c312e2251445788e1031a260c3ac897b0776104c17240c38e9e1374061474fa5d218d41c783930a7a33b424b8875027614e4170878f06e206b41c886ed081e069437384db0eb21d3c452889f1162145433486fb0ff2172c45647598a0a36b23a7d2e90dbe0e3c1c98497033a14dc20886350a7a33b443a813b0a720b843c6879d0f221f1c3cd81ad07221bb420781a50dce136c26e87591102223c3a788788eb30e3c1c8840f0726136c0dc87ef0eb2212c0c688e09097252489789728fdf23840c68c8306b2439c491475991b2231c466874f8776409a29cc38f07264ba436f8ced0a7a21bc48784af0962241448490a50a0a2434425889712220c3668f88e085cb1fcc3cd8d5481870b941c78393092e06b41c892e90dda103c0d286e709b614f425888a9121225ac49f81b902c60dc495d85150e9e1e4405e80c30f362174468875921d22472172c38f0726125c0d6839125d21bb420781a50dce136c09d863519da14f4244888110de223443c8867110a104c0df81630e0a0eec29285390fde1fac368878f0f824974172912f07e20c343b64dad871e0e4c24b81ad07224ba4376840f034a1b9c26d819d02761b7c676853d1b5a3754440886f111a21e41b884ab110a14dc852888910ce104441f85cb02c60eec0dd80bd1a6137561c78393092e06b41c892e90dda103c0d286e709b61b7c676802b003212bc2568971128a25ec8528131115e218c09180ab0776383a6d6c38f0726125c0d2839125d21b9c26d81ad0dbe33b429e890512aa21ec4a6837119b214544a890a5114221540dc816311921d3a6cec6450ccd06160de81630309360e331862a97eb2204253896a886f364421b48ed8c8a460a21bc4371b5a36723ebc4a912a910de6d6835709ba1584015854f07220e4c30786b91b0618ac47e8dd505a643dc19e88ed0cd210dc181886d11c21c040e187d6886f0e4c1c890f711da0cac67688e91bd6122c21b838f07223cdc7158e971db63dbc72e8157007204a45fa90469bd70e4c79e8e6302ae21b26eac5610a9e0e4c3158ced11d237542458f269bab0e3c7904dad88be00ac00c83931b5a36be0988fba9b5b117c2b0854f219106ae0d586f69b3b41cc4734d8388f6360a6cbc64505f532ee086843f865a0b0c7da90468313145c28a843e81cf06240dd80e6917f238c67a88be97cf32ec5f34d91805600640974d8b825e120a6c1c02b003204c2200c039080135ee11a82129aeb120c35c847e9ad71b9c36e86669acf1b9c35f4d5f89be44e26a7c38f0722353a6aac8230d921d726a7c42b26e1350e00c802b025e41ca69ac5cb0fe133f62808cfc9a5b070403592329a5712a41194d218962129c4a28ced1271343e28c88789a0334044bd870913013406381870512ed33fe253886699fb0e441c987fe8da702ac3694cf58bb20e3c1c880d5081d33b632192e899cb0e3c1c885c70b96103c49a4cdd855223e2464c38f072202ec05e88c899b312c42538cd912aa190c4a54cd3871e0e4c09e813f19a5336625392e912951b1e06a86c699a7241429e894a919324d436388c899a30fbc80d811b0271)) (q (ReplayFast.packedGroup 6 0x58c969402791020ce443c4021801e0e4c010888d09424e4c43d4021801e0e4c9c984a30fad003e0e8830d11d2003c01384a703ae00846a781f711c20c3447484a71112106426e81cb28121fb43a381d1001e029c1c883930c32446c43890f717ea058c3a740219112029c26e8021107e490c2188cf510d1009e0078027003202cc0e8830d11d22214254897b12ee124401580190726353c0fb83870b7a0b844be438783a2221418688e9001e18640dc8491014e13741c88393070e43dc281891d12fa1bf4417438783a20c34474833917e9075e25281d683ef24fc690887883a307440078027003202cc1c7842f03ee0eda19cc3bb070d0c3619c92e90dce0e441c9838f092e069426d853d001e009c00c80b3061a142c24783ed086d123e2b0939087db33b4186800f1a0210449a888e1071e0e4c29e8875014e13741f687a507022484247852509621fb443388710e8e446a247d39f11510fb63f9874b0a4a0fb221bcced071e0e4c24b92fd03ef020c0fb43ed9152446c48e430d801e4ba436f802700320c3219cd2e90dbe003c01380190166429497486e707220e4c1c78497034a136c015850b0a0e1ae47eb8482861b429405941d1801e009c00c93e1016503062fc8cba801f15842a7855d0aae03040e8932b03a20304186800f0a9e00642ce8770861b25940ebc4a7111907460608ced252a21b20b9c4ad0d29030606088f502e614140078561005600640979073208a33b447440c183a205cc0608ced27c2215c010896108520ce445140c1871e0e441c980c1129621ec97484970a72334c36f86e70dda06940ce81ad06e214dc85284db081e104442a894d12a624d40e088c919ca0eec38e8d3102c6075a060c0c112ca375444640c18ac2153c2ae8557071e0e441c984af10fa4ba424b85390c6a1b7c37386ed034a06740d68371111214dc85284db081e1c0c208883f110221e468783bb017a172c86887c50db619a44478dad03ae0ae406041d192a212444ae8ced12f612bc442400f801e10dc248839307da003c18686b503a1114e38582a90bd5030e0df80c2886f05cc007430d871e0e4c186838707b638c42458e2a870f0e3c1c88393091d0c361c783931f16122c7ba41738d0a0e1c9f08021082210a422984370a0a13fc0e88173113e250c25f894882e70c3442c886110ca0eec2de8172861b0c341dd81730e0a02ac45685bd11611c161c78391072638e42458e3a861b22944b9830d12dd10de09f84a30a2e13741c8839312a610dc42a8935037602ac05e85cb0e0a253487b8cfd122e255c1b7816121be1b4a382c1630776341c69844538d0a0e1c9f0802108520e441c9883f10f21c1443d845319fa219c44080ab086a0eec71d445390f6006401588890726223c0e885bd0262114a382c8890722141427f8867111e074444080ab0b7a38f2342c391094212a443d850509fe223c44081d111123fec2de842902e60eec43c4387911a128c4aa850509fe25c44c1839103a226047fd85bd085205cc1dd89448187106469a40bf99b22542007c38f11d24ba437683910726125c0d6840f034a1b9c26d853906e204ec67680c309ba0e1c05f8d010ea61a1438281b90ebe25ec4b889451302107c3ae83bb0fd632b43ef800e8ebf12c447a475399da1d7a05fc8e9017e075c97486df071e0e4c24b819d0a6e10443768391035a103c0d286e709b614e41b88635214a229444f88ad1162210428a83bb0dfa172c33480bd0ff61f1c868471d871e4ba437683910726125c0d6840f034a1b9c26d894d126a254c2f1895683af141443381d7114102fe47492e90dbe0e3c1c98497033a14dc20886ed072206b420781a50dce136c29c83710276030c15c80c10372075c05f8505129a24d44a981630776339469890a5017a215205fc8e901860ae406081d725d21b7c1c78393092e067429b81a507221b9c26d81ad02761bb429c8ced0a7a137438e80bf12e625bc852830d10b11c761c792e90dda0e441c98497035a103c36f89431292429425fc30d10a102fe0dc841106e210bc05f41d788be3752060c38f25d21bb41c88393092e06b420781a50dce136c29c83710c6a33b426e802b00322234440887911121c0c2e5883110e20d441ab90cf111e141435c8daf10f502fe1c883bb195a058c28a8387001e1f8c3f387c50f4e1d4c2e780bd1086218c98687ee801f058c0eb8823097e1b4408691ad1a621f5405f80c1001d1c160eb838707222214446888110f2343c38281bf02c6104c1dd875d195a1fac3ef8723097e02fc060810d0e3a46b23afc45f1baa221434ac4ab11191a164338685096222a2342cced115d0ce649c841d0d0a06ec05583388d0b0acc47043398b9602f42f380eb12ce1cc467e87c112b20eec8684137a1ee142a061c0c3026e228c09b83390c3333fc454448d8b9a427a19cc339086e219a0b9c38f07220e4c0b944378946228219cc38f07220e4c28284ff114a22c443384a9115e4f840108429115a074444f85bd077605ce7cc848b1f2904de09b833902e504de21b813702e612a4250887b0a0a223c1af88e0886f04dc0b984a5095222120b9c137018615842a7855d0aae05cc4ae84b110f905ce2b0854f0aba155c0b989670a0a252c257887c82e70e44341817310ae07442178ffa82e70c344b04137818623a421b802b0032) (ReplayFast.packedGroup 6 0x155498f46958556448231bc64926a912ee27c93d287eb034c9ad4391860e46621b8c337202d088e0fb8e6d1cf6088c6e443358ac615446c1433381961eda0e0c8f7083e23c20ccc391038243ec0cc42dd8ab24f8483a42db815a0a2615082dc850f1c4488f4281833a0c020ccc8df1126077c0ee81c1167e06641ac88dc833306641408287112a23fc056828912150a1e14081df03ba070459f82871132244c0ef81dd03822cfc056891f05130aa434c428783be076c1438eb106e20ccc14082890976430c053889b07ea24ac0c3900f08150a261438695015a0aa447b428786e20a0425d86db015a0a1c144851306e60ccc19a82da8977072c25d43358e1223da140c19906e2077c0ee81c1167e02b41b981d903b6246c453890702c21b6c13a85bb125225d487581bd0e16173415480551d520a1c16d419986e2077c0ee81c1167e02b40ec81991252246c45389750b9a0aa438586f30f4e4bd40ef81db0d26256c28b81dd03822cfc48d80ad06e64c4c26e84f909ce253c4b486730fd225e431b8835066a1b6a0ccc19906e20a0419986da8503077c0ee81c1167e1c120ccc371015a076c0cc8281050e3aa2382c759113106660ef81db0d2606649df85bb0f2e1c140ef81db0d261c943ae80ad04fa235415484a512bd1d7638281df03b61a4c34c92b88e4b072c05688ab0b9a0aa43ae43f589e6226a0ccc3f50a26077c0ed80ad06e64efc2dd87250542072c85987a5033204ec17c83010c8a0ca23aec41f21751c96056889b125606fc2e682a50e490fd6056827d116e22cc448869911750dc61fa80ad04fa07640ee82750b760dc444d88b7125224ac0df88c10b9a1c921b8c1d903ba09d42dd83f50eba02b40ed87d70f8a072c1ac88ab06e222442e6841f1cee3a9410d93c28faf0fd43ae80ad04fa07744538b2706b23b2a1fac75d015a07741fa8929114e0d6476582a912e90fd63ae839103b20774861827511be16ec05681d903b6072c3e2835911561734154841f07ea4f0c07b89008f8b077476c475d83be07740e08b3f1132246c0ef81dd03822cfc3acc913037e077c0ee81c1167e02b40ec82750b76247c279875886fb1e941be470583be076c18e8d968db702b40ef81db03ba3b44773827f1d6118f602a8d6e89770714439441b9f6614921b8c0ad0542224216ec2a5125507060ec81dd038102b645e81db03ba455c05640b58b764f0a056c0ad117a1c1436d8430815b22f41b880ad25c21d743f1841b10bd02b645e80ad0169050627088f8816b4b8442340ad8f8a22d41b880ad10e612c42ce892e815b0dc428988bd0e0a076c0ee870d015a050415984bb21661f5c8cb82970dda171c05a915b05ba240a25dc8bd06e202b40a082b307eb077c0ee8eeb065a3b3a0a0c7e302820d644554141817a07240ed81dd232e0a5c37685c70dd2069c0d6915b12160504183888682831c341b687a91fe21e9426e87c707ea0fcc1ca83b9093613644af896d0c7a050425d40ad917a0dc405681df03b607748cb82970dd24c7448f47e38e0a2502056c70d0e0a0acc05688f921661f5c48a83931276138444e47d78f46201c15990a0815b1c140ec81dd06ae02b448a90c304ea029c2dd911886e31b6c47842dd86e2077c0ed81dd05661c2c0e38eeb1d9e3ab419982db866a0b6c16e90648f8b22f438292e10f8a1f5c3ae885f083625023ebc8bd03ba076c970821703b2005c846900711ee0ac442347c5917a4b8410b86db03b2076c0ee801712ea216c158875d211a401a295c1610a551e5e43984a7124d1d7e05e917e8ebb1b6c45e87050ebe1d7442d475f8db622f43828425083a24f23aec419109d1d4e27a88f88bcb179440690188e9f0c4c19c40ad83be07741a6834f034e1ba405647238cd613941dd90d68e3b0c449f6470581aa176405646db83ba076c45e8297232e067c37092e126c614cc36d850503f9179e21185e68db722f497081db03ba465c3708297033e14cc9b186db0a0207f236dc8bd25c2076c0ee91970dc20a5c0cf853326c614349a781d903ba1aec13946c983be07741b38b3e8d3719cc3604699883e13cc47c469583b63aa20e0c1d304e905760e0806b02b90e4e0b783928d0b3cf42328e548c330abc29c45618d361b2434c455d9522455a2abc2c506a9153e2ec93388a87161c11d906a8a7b003c5df4539839610642e58338897f02648784491981610944e8448f912623c427088ea886f118c7c443ed88da11847c6417f82fe38821e0c35d17ed0e4e0ef81dd0cfe0d521c8d36321850a8e15189a4871f136c26a86730a1d0e1e608835f15a50dae64d8a7086731c2c81d42ad96420ab2186d0e7034e28ba170c5cd0782394a0fbc38b06d5075e37486c083a3191417f41818e461d140c041738dce1b020b2cf931efe0f6c71b40bfa4963d62015c4131abd009e26f841302c900863e3879b082a0eec62090a680330c540c6400f805600641c9800f004e00849b585428043009c0108ced02e5009e1c783930042125c0ce800f25d21b7c2998ced00560064442897b095e4dac05f4021801e00ac00c839326d60084451855d0aae153c2b0887d001e00ac00c8393129604c40918e6508c2398a010c00f00424e54248871327c22d5447085330a5e26141b6819b033e10448818027094604fc4508953129a215449a8ce51192))) (q (q (ReplayFast.packedGroup 6 0x3ada10fc21f044a39ca4a7c60505a108b61168384929b19ec26c494b82d6059c01649498ade470a4a2ce1d1e0e0f5478249439e0e25069cd8f0a927f0c74607493d90f645e212cc25902d6444249dc33d20351bee38890fe8c2313ec37d45618c2213ec2b0493980c201740da493588f636ca09ac499028a04d2498c03f0979119e7328e6308ce39a2497c3cb079216cc26b482b905619b2495c29126c1017e02f815b02aa390202fcdcb02ae36f202dc05b00bd235e02d88d69117016c445483f80b620fa494c05b2801249e02d8ca29247016c65a492180b632da48fc05b18d1064602d8190811b016c046491d80b624c248dc05b249d246602d9330922f016c9fd491580b64fda489c05b1c11244602d91d6921f016ca02490d80b6498a480c05b24bd181602d860491ff016c8b748e980b62992473c05b20cd237e02d902890a3016c42847d980b63f2239ec05b1f791bde02d86f6836b016c0da46fb8df64b5230ac1bd06b22c2c83f452180b64fec942451f9506127c53f451d8a3a147c5b584a716cd147e25693c88a3b28d451b849f1475146e3208666897b016c7e142378aaa180c180823721a50fae02c823b21150e361af8ff0834712b460a405b871a146c2908bff0346239c0d183eb1af2016c47f43eb87d635fc69e91bd1b360f84682438d83460ed46c384130a3e148452c84a717f5068e6788615071a056c6d08615034615b48c586e300a212f21c6c51d1b2a484430a81a3045200d43ec8d8f071a344c394873d24151f6630a815b0a3a1f646ca438d871a47bc25e47d988f61f6230ac61519e1204e0b18cb28c2b358c30a890e8e4f0edc2c2859e8ddf15342cf46158ca6198c0d180350dde36842b688df0c2a204c3b2890d03cd1bbe6d08d650a3a36542318d131aa6363a0d1c1a31a491b8e01a821d2445068e91086ef03461b8c393866704651c9e393851b0a3e018c3ec88e90b3a424a3ecc51b0a3e1cee52d8a61093e2972393ccf10346358c28e8d952422363c28e8d9508f6240428e8d9508f6117c689815324161cec39387d9071a12f49109054834708f40d1490f8a36147c6b841b38aaa18ba0d1c1a3036615cc3b8804501f628646a3490d844e351a485c035009e087403848c38472230a484c6630651241e11a8770920b264c4c884a5132d240e2b9823503dd2406689803319e123fe28f852111f523f62c38d7a91f716141d6448b891623c647891df235923de13d827704aa0da247ac03f025d23c62458fe4807300e48d348eb8ada4eca474c51b0a3e018c33188e91a1a056c67348e982aa055c67548e3855242ea28ec51d1afe0f4447188e7876a361a471c3d707b20f4428d85211b36361c6828cf108620ebc06c8d791a8e014413793bd1a49222639588888a3b34f428e48e182aa15f246fc5f10be6363c8938d588a3b147429090131b360f8c68248dd89e2393a29ac5010a69236e68d8a1f06b62882093c415024d2366009904891af00f44ed48d591aa29242588bb891ab12ac2568a5091a32e0c6098b6f095a28fa44ec89d152a1294546489d894e4682407c5731139185e2f985690d16168c30b880f000e041400648999132051424b48b38ae2198c918489389e22b642748c1a908f211c47b88df1166224a466c3e31e151c5e37e85bd0e2d22ce385819906ae02b421188b29197190c33348c9839203aa463c7090bd523062de93c2917f198c8d946d3837613f436948bd89e6212a45dc441092d22de15490b30f46201c22948b3815643ca458c5710c61018e5348aa912c5017e031805e915f165c2c88564915b1c2486048ab81563ffa454c61f088e11f2453c1c705660ce2452c70f1b39228e069802c914311048ae850325ed130e0b181bf0985227e21281c92121227611e81ee913711e48da4899892a44b432382d0868b0d141b448978ce61afa44aca2118062ba2010c4e50b960082448c6fd0b7a4552447c4ff0a6606748ae488d89e23332445c58703b615c432f8fc927ee16d42b2488980664762007c00f1915221e0078ae08e93003c3a44885801e44aa054c00f015103be00780ee8507003c1414195801e0652348c00f0d2122060078b628cf7003c33d487d801e2f0a43dc00f284905b6007816c90f3003c5ab4641801e190243ac00f202921ce007940690e3003c47d486f801e4aca436c00f26b921ae007935290d3003c9234867801e4a2a432c00f24a9218e007918e90c3003c614485f801e460242ec00f2319216e007905690b3003c89e4857801e421a42ac00f1fc520ae007882a90a3003c817484f801e3faa426c00f201521260078fae9087003c7d84077801e01da016c00f0059159600785648eff3f042a293dd0efd210693580a4907f003c7e485b5032920d62b185510abe15644454831807620be2f991a6904f0f6c75f480d91b60c2c43541ab835206aa3fdc1df03b6271236dc54d0db51a5637e86948c330c4c30c443788da10da229c5cd08a50b6e16d88b28af70d7c2bd438b84320e2a16cc6f505b11fe633990508c6f158c31b455782ce155a224c1cb089105a60e3938080e705a4039470d8e1a321a02ac0551a991fbe02a8d848fd3015467947e780aa36a23f1c0551ab91f5e02a8d388f8b0154693479780aa36aa3aec0551b491d66007827d015a4202392c1bf20f51c162b1933e8db7) (ReplayFast.packedGroup 6 0x2c92418ce4d1d063c4c775847110612c7e343840523c91bbe2aa86ee94570aa458f83071455134e22384d294db2d045368c310616296a16dce7505b53a86363843090f32364744887905452c261398ae38b5a19b21adcae316120d6c5734e9f8832227274ec86908193a6642d829c9d2f2d8c43a418f8ab6063a744c01520d939de243848309fe11722c7d29f0b1e0dc2709d21f0465361622f8d8489c33a6474f83d91c25130e27084c29083031442042e1882a0b82007ce75001d1b5e0e186d687a310441e8482b8b5220aa11bc60b046d224627288909153140c45442dd85ba211a442d197110902a62a580a88db7156c36d485d9cea217242ace7510a938b60238e2c932708e44c94259819a096229ac7110a6919de20e90ae80e719dc0394e75a5c2211a739c08100f6020c423802c91cf07c447342e185520b82737c5ab0bbd1b5e2e686d6974b0abc5d24e6985664faa48fc377123d0e961d2912c9223169c488487183be21c2731cec11d7e0f5470a4e5d89523262661d16b19862c0a540c31715012d9e01682cb82ce0b2a4f9cb6713e5394e68e8d509ca300f4720d1cf010938f67868ee91cfe20c47254ddd9bba091a71dcc2717e20d7c56c4e3997e238de5308311166d38d617e92f11091349669281db05f10f461e88d8a9c6309dc5b7825c9c5b47842a6877088d311a47c64df39c3a3c1c1f08f0a9af737cc1138e8e96df09dc19e827a95032dbc5a68315146929de2c382fe948b35ec2874875a5e221d2015ca8114ee2a0c522802b14f538ae1b3901b1ae90f7e79f83df1c4538a648b84989c432fc4530830717a9385e6618b1709ee2c0a707c36704b9382e7458eed044e37ba165c19905960d4a704c11b036937ae05085b896832d0451a4a6d86220c145364ddd857608944a24dd780f2215a6eac60127e92d4e5a98a88968f2d1c5204aaf955e2fc2661c4f909fa330a6e9c16710ad37266c4834e9b830f646ff4c3f8e0230fa6dfc6c5112e141a6dec67b0c190b2e12a82cb06a10f061e08bdc9b5f34e437b4dad908612626d5c0b1015e210c651931b092e047442b46098c12379c757821d1d0d36a67c8907d08cd369623f88ff24692ad65f38ab49b4323fc4914d65862a08ca312c6250ded25460f88d2900b22f9449c438b83ee39ec6e582211cdd07de0fb838b044e08946eb40a181420f2210fc951043e35924a9c9530ac9366e1e98dfe8c1318246ee82191ba5365648a91b29b231ba43614d8f8c020c0266ec6e719b9239e69488e69b173e0c8278e329b130b1c18f4d87834a02944244abb89be13cc55d4d6f89e235ba6c2c4591f75360e1a98167129e0d3a6bfc377109200b40da811b060130de016878700e50aee15d8e1296a72d641858c3696832d341838b40969f2d3c5a943d187be0f447164d7b890613242854d7989e613ac55b4b7b96f6139c55e4d6f89fa2af218bc233062e0c4c52b4d659d063ab410d8ef29ac70dd40da4d5f9ce2378a6aec199110e1afa6acc73d11fe120a6aac849064d354e42188491a71353e1d3802c9a9b0f2c7fd4d47833200b26a1ce2707b63d4269ec4f31c9d34e62c186509a6b236c5144d318ad64eea693c15702b636fa692cb6305f934860d68fc50539346e24380629a27054c2398e029a1f054c7034d0d96c60c02685ccf30485182611382211ce9114693284510c112d3e51884a7169d27c64f8850a9a0f19f433c88ae9a0b24048004bc780f243b2526ca4d26e62f1a680d2cf14852f0e1aa8679178533fe2b889150c5533f604c840e99eb23545da8a4d095e2f1a679c587122531160b18c4499e3245448b848299db0a441214ceb8dda1b843334ce78cf219f41414b8b97163f42672c6f1035e126a66ec5b910f5336633c835499a71b9c2dc8b62999b19fc9504cbb82ce06d408b83549973245c82f4cb7834206c407d4cb5922a4112659cca3123205c21a0c6e706820c02656c92f10792dae3538b6a994703e407981b4993710bc2014c8b96c61bda643c37905320a6c02e8c3a98f31c3c4874c69945a2cdc2538b34988328b494a8b36968f0c1c5a34c3b91ce084a177c2ef0ded22667f38898985316a433c85648c4b18943258564982b2734609c98b060e2722601c51f17f731ac63784a714b5147e28f84ad094631e25fac60d11fe110c0a64bc38cfa15925dfc15501ba00025c1c8ff20bd2dae35986f696cf11c42378f9096c719343248564920b342c4824b578b661bda59fc62518692c861198a5b0962302a585c5ad0ac92ba620f89d695c31a9435886f6947f056c51f4a8d834206c4081486f833221bc1a94a719f823fea532ca651c5129a6050878694cb038406e8dfa947f055c6e04a37997237ba517c1f11a52181417a89270ac9287e1c7850693b707c469481b51092244a4e2c70f0d7d269611c90788923124460649938ade199483c42cb859615924c1c64110a12606387866692fb1aa448a497b881e10c24bcc8df20e925de48a856492eb4c1443249738c0a15924b8c11300591a3e344868f1e0525be4e8898b024626624b6c70f12d7213435e496984664c5c52149679f96464a4b2c63717b1258e0d081b10201258612a85b889a719ec269495f822e05324aecc67060e30ea4adc56d24d925668c391e492af210c24b4955832a146a4a9cff7079d25467478ef30432)) (q (ReplayFast.packedGroup 6 0x10446b88d9076600f44db8dd711fe255c03149b7864a30ec4db48d9815e2362192c04111ae30ec1da81f9076600f419285370a621b743708711081a400c61280791bae143447f816d82da136a612ce5100810c9602088d718760ecc01e8063064a02bc6128dd6864b01041da83b3007a236442186cb064930ee61d8ccb808200f4655c0f51c8130ee020803d11ae35646eb8e40864b3c1c61d912d064a20dc77748e5a762239246bc1a701e2235a498c0f101ea24c2652c67b09ad122e7408e6d091639e263fcefd1e263bac76786171e2130ee95c857d1d3e105472e8caa984b23fc4ab4bfb86ee11a48a64a4f8dda334a150d3cb17f6293c1508a8488e700b4234c1171c1101061da804088cf36a4233847308d12ff638987110c592fee1578c7e968f2ed42538bb28bc72b5c56f8ad10bc62b6a03fc07f194926de15689b7095e0daa54ece0d1cce0f6c72f4995932a2a725a0c9d71316129c4e94b319846298c2538c16908309dc420827a957f08cc59a84a9145905ae180816b07dd24ce5ab83c6919b120c24385df098a45c2382d12d00c516ce22880628a6b4ddc30084c98236045c6b182ce879b0c5c69f4237846e15d423f932511fe1adc6a342c989921172152cb5707990a7e7408e85246e39e211bc8830d6a2e7210fce1d119a3c220dbcb471e0904062d785b311be07e203fcb31055e0a945c74041a04a0b241d980410e0a14d4181807f1fea332c97d823704ee09ec4998a7118ca2afc080942d07d62c9c8f2829f036e171c10f836716922d0447ac5bd0fe101fe29a83170e0a0b242d5830305b616442b7807f0cd914d629a93df0a6a0ecc3828329063e199432e837716ae23d497d82770146319461248f59d9614d638285ab0ade0b2416d80410a6a19041d9866d11ea4bec6538bfb00ea46145394bfb8e0a0b2447a85ab194e0b6c1d98041063e198c89688af0bde147c74d8653008238bc01c8f8691eb236475f87868a6b0ca479d42c99e0e0106020870524a20ecc5fd82c91be614d497d827714e231947f988f48a6b0b246f992511d110b26382804124a22fec1d985ab0ade19b418b853517fa50b41648cea97fb1c3c4238641115e186c333453594de1e1c69d853511b12fee1d983df27be3bbc4a4856f0d6a1aec1398fc11d7e50b45a9cceb25d923d6a168b27053e157620f8b4887872fac52d831116650b2635b861b033222ba11bc5b704ed01fe320884f1301010618f832916a64bec3fd86450e0a157403f802301460f0c47a8337008249443318597115e0fac13b82730b8a08dc1808e2b1d5901062ae870500fe028c19b8b53063e0ca497d83770196008c47a83c324d649340db937b194e19146f985bb00820ecc33183eb0cda10349d88273060238ac2e38bfb153a0d5c8b9407f96a61574065831f06524bec3fd807f00f21914382802d0766459c20683eb0b5e0b24457455d863e0ca45a98ca70e0a3f0461d802311ea3acc1d98b5f225a15743bf90b524a22ff47378a729d67329c6f98d3b1cde198c9d884189cdf16ac759899d933a121a61dcfc126721e1c85a8b5f1be52d4e194831f0c8a0ddc38288d918761c4c2978b5716a60f3475f86290cda37ca61dd02511b20c7c1948705187639bc9068ed11d7f0ecc75f4ed1a6f619141bb83031be616ec2d58c030892198c2cb85910cda4ec476c8a9d0b8e2f12737d0250e0a39bc765cdf31d130ecc6654e6f9d1223642d58eb311ea39ba759c623265d3776982891496af16bc5ab4c3b9f821e1c13b4c2587d63aca164c2c9060130065ce932e87b338bc1ec8f76917322e42118415139d22e64ec84171801108645c8421083e26d25decbbd25692cc65f982a1172d28ae6118413180110665fc8c0b083230324b9c5d5265d23ae4758ee4862f0c5c5168d65165d1c167fd87051d6e428c3888ca703f5258e63c831e880309fc2004911921e30ea420c24d06d11c163828ffa81872acc5988b3901862cda382c7050ade3adc1d993711da201e403f85911d963b442c88eb7128a4bec1d980750e0a0b6c9288963100221040e88ddd048e28ac5a748418cba244418f47059d6e15bc2c3807f184a251416d856500b24bec76883b300ea29cc0ca8973262a33ac42088c30e0925ce2b78587184a0b6c4b189830b8924462b781d10602199448889729d971b8437485a726fe176c73a915710b6093c133884f186e00b436085071d96112a76cc85115c20662769c11511e93b4675b894507663b4437781f525f63fec83a88652806200495b4ed1a0f215bc7fd4ecb82264e620d1c4a303453b164f884829d7f459c1514eb794322512759ce3106011d0e5b782d28917122c742415d8e860572758c3770c8a249a612c553184a434a70acfa31c45209e76388271c293abe75f8ec507b23852756cfbb16493a9e368910a9d4b1c3c3604ce599ca1892645c3771915332e151827718cb459c5384b438046417a515ca2b16852eb6387851a963f2e0458f4b47968e3c2a5d2cccb22cd2d7e5938b5f18ca2e942098bac9c9b417c7dd4c318e061d425a9d33910ee1bda5a3c3db1c392d065a38b52955b028c13c449f893e29b2539c51f168129be2be8c6506222d7a24fcc030a3a29cc1888305093e29ba28fc45f0a3e14741578995932a4a6c5564995894626525a0ca9d17f60abc28e4b25935e) (q (ReplayFast.packedGroup 6 0xc8a62eca7d254a0aa467a4be7834a0cfc1804bb18eb20a6a1a5c2e905d60d2c0d581b4959b0dd41e049b78b96173457282c906be2ec2417ce9306c620ba1e0cbe707822b32417ce931eb620bc78f48a3936e2baa340c6810ded033e06788a29887017420643ff87fe34ea5d0c41f2675075e37081d696f72aec5bd41738dbe05ca4f1c9852785277e9e08d3a8de31bc424c49bf969a2d6c4d6906916d91a0647385da8c0f1a8c303868081eb02ac07a898e824f31b45d08c432272317207ac9e51406277c36b89be807313742dd81270a0234ec15d8363234e03d401c821d1bca2682093d351024e374484f8e4f18e126864f289a106b2278a1adcd1d06b5184e2b686131fa53976480907494bb12842578a5c9ca306642e1884d0d81391e5f88bd5172a298436b8c22869706d41a588b4999f21241804b0195a6139c6044af18ce6333a564cb0514462b9c1649385278513de00e85f685c32b245738b0515e20b84580443789f213dc56043ed87da10da720cc0b1c6713cc56944bb996212ea704c6df1c1138a67e680629c3734749028e1a886f10dc7c84e2789d613e456c4e1b869e0d3430391c089c7138c27c8b10997b32f4637412798de1cf465f8127191d32f665f8bb5197a0b84647421d9d46381c10e8ec89c131b9c37686249bcf379c9024deba6f610c26f3cd1d2035047608e93d0877f0dcc1df40e9815603a22f3c5cb0bcd25ee4bd82cf260a24a24bdc3531b06069c982897a95ff2bfc5834de588462db2378c6e70dda1bc431244c989920b426ebcb9115a6303460588bd13a12b166088b9115a630348b089d0906720cc5624dd18bbe40c21a4c0a3069209726e3c23314b20c545f44db99c0a0f8c6dd4b2d965a2acc1ac8b2e9b6f19ec26d4da9a43636ca655c23317d60c245e748e991d232ac5744a65909a1afa070ca6501c203946dc40df9c363bf406f8de09a7f20dc69f4ae991d22ba26d3c45f20be0b026d1cf031e021a2477f43ab82920eaa67ec09319f9362e137838a963f028c58f43ab81a60eaa5e4cbc91399361e0d68d869ac7416c68e80a09ab708cc5f8831514c134d669a8f40967f479c59f4d4b8d76432a6a3c61f0c4e159269acf3f07ae3ce2693c919016533667a08f3f07c6388a66acd970609334e0e88304999741c42b2887b1c51331648b8454997333641328350995709542b24c858132095c2dc4c7b844a08ac6e84c75808a407a595cccd0a1523c689688f0953f110c2414305860a2caa1c7c50719720e3a544c233095712ac2578a608ffb1ff40f34a799e822a7c79d48db91b634d4544835914f124e600e893898e71104249893282cb46bc0b24c6b9a4e391a62bc6bb0a5d31462418e772592148257fc4a915fd25ee23482d0907f077441f4851875e25ea41fc83f10a130ee37b89010bb5088e7418de504523bca0fbc223071607dc6e34c259b6e44347794b77920215925afc83716072d8c17f4ae9a2461592092c58702492b1e74382291bcd24e600d817112712a5e5b182fa950b4bfc3d64a758ae2167a539c8af12af16c42da87d891af44b446b4931a53e0eda478d2ab09350c2e0e1939c860b0c2c52b830514a50c2e188830b17992396215833291b324e484548d79f564aac03a48518cbe196c42889151161083e2fe869f116108367e68fab092a125c2c692aa811f023c106929f041e0524a0148b588d20b4a1efc3df1e7521e637691589067108c574473d960631bc1ac8c50870f0e1c5f5435b8e7a0d6c63a835d1885203615e8a748e7b0d6c1af835918ad0f66500898f0952281215ec2bd1f1e0f8471943d187a20f646c5473996ee33122efc415152d00e67178f8700723a6a2acc9270cd9147e2518cd4897712ec581449f893e147c25084a914b5147e54384a318e5127e63e8a7f095e31aa192cc7b190a12a4542430f883e10545ff42c98b9a172c56340c19f363b8c7cb80c11e590a2699d8aaf083e1fc211bc2e9067e06d20b5c02302d606d20fac7391d3503d67a88f5307aa389a078c39f1bd620ca077c6a90d3a322a046ca7f094a2a1a03cc4870592120a020c041014e0ed41d988d9011a0de437881a10dca06c437a81af1a5233e429b840d093603c4612807901ea0b6c1508b270a3e2d7c07784a71ab6368c4788da681eb0ddc6a58a6f242d03c60468041014e00f480f8176811b010404688471262023402083b5033209c405688d901e20a2445a40f183ea077c0ed855901e240046cb8eef101a22d2078c55f11ca177c4a1408d8082023461280f501e21cf46eb408d861e15c402088d9076600f461280f501e2375c47f8957046e0c9433193e1011a150c24f861d14e5127e74c807e864b08dc020803d0766236461280f501e2375c47f8957061e15c41da86ef20f218ac3178e9919b64ada11bc041007a0ecc46c8c2501ea03c46eb88ff12ae01e418783b5046e164433193e1011a0c9424f8eee846f15c40fc86ef0c5e08dc74e83cb12850c9632d865f032a249c5ab8942861f010401e8cab064a01041d988d7184a375c47f8d59061e21e41da812d14e521e602088d7184a375c39e88ff064a11a4329803d203e21e24dbc41f188d21e67dd8e3c864b332c02088d7076a1bbc0fc88d9076600f461d8325136e14dc29886df0dba1b843889179081a21e45c1900300f205b428649b79876) (ReplayFast.packedGroup 6 0x163e332865d0b3a0c7c1bb85588a3b0c8c1bb87150ab2193c6b8448f89ce337a070ca4d1782292c52840df81c2037a22ac23d1611113609993b0871f341c1a843219ce2373a093c49900c5026e0cc91e501462d9a039c073071e09c40cc812701360c84331853d1d490c861388199016202bc82090751aaa16142c1931b076e03e40798d7f064101ce35786a3071e09c40cc809b04d2049c0398375069e24046c4874880e709c40cc80b1015e09a42e0856f089a01cc37685810bb621942158451063e4bf41db83a310d639e2039c6af0d4609c40cc85c10ade322c3d68073151a24044bc407384e2066435186af0ade170464586b5016202bc13780a708560ebc8cf893d0642197446f88af02ee33e403984770c19113635786a30d6a09c40cc80b1015e09a42e0856f06f2032485a833722ae240400786ed1f8a163c07c844d11523564659444d84e206647418209063d0e3e093809b0b8215bc65b80ff251a49cc1c786c906ce19d48be9061049a115436f86650d5e1aa483a858508563f0424d90ab1aa211f41f6844c88ab240493a88e8871f026c07f841124e64a3465b81270b8215bc2dd830308560ebc1c786630cca19742c88ed900ea171c2ed84551ca20d5c136848f0026008c09784870a3a265460182af0bc9123e2a790ab091e2dec271c4e11b8236ea247c3570606123c70184e19a2a089c270448f969e3fc459b44558136049c1c785c101fe10ac2c88cb70cba15bc76c85db251a4d442e383af00ea198c20880d90b76137435d8f1f08aa138c13188d688ab171c181927904e6203c77d8e5908aa37e45988155055e295a22ad35116724a3c5a7438f81fe10ac939928d196e15bc820907525da1bbc2c1907110022b84490838f101e123c22a87871686277a22ad0ab08a9123e2438c2d1866341222ac455089a18bc233444d964a34521c7d1fb04e6028c6c74127824e0d9c364823908990a269b78486824f0a242ca812704e206643a48239013616742e0856f071e4bf42478d4708fa05cc3059108891f2a3413881990e9209a48ab80b1015e170424785db12fa05cc2d9448fa5fa032c3658062871f0a242ca812704e206642b7809b016202bc2ce85c101f203cc1d7893d00c6351c2438e510dca12f2039c50700e630dc98d81a5035e0e3a144c6af09ba16540938271033215bc4268239013609a48ab859d0b8216ec5a085c717463bec9a88288824f165411c809b060632dc07f9273082210ac4f1835704ce1adc35d86a50d62455c09380250f0e136468a80ad1d5e09fc2478ee0824f17042ed85bb0e92245c26b847d07da12ec65e8ff1024d278e04d80ff075e10ac9468cb70b2a167411e8239033209cc3a48a9113c6324c4ba897d02e6126c6c7d2b71a29324e40086ed03ae363c19149e3847208f42ca81990ade213404d80ff085616742e085bb0d6a1abc4f189751683322c19149e389ba036440093510b8e235e1448e931eb615b475d8fcf1bf111362e0856f0b3a1132417d08b0022407a224c4492785163e1db845106e1026e2c7809b0cea0d9c42385c1105e22bc46b82631b91235e04d858f105e211c2e088af163a0d9c2b7827311ae09341db929f13c52c7633a836704d2372246bc09b0cea0dd441788df086217641d784110b8e211c2e088af06ce15bc2c785bb04e6091446b89e382620c7a46bc2a30b220c0c46b8b1d1bc62d04598806b13c6295a417c3290b1f16742c7444d8b2a11322c7c2390136211c2b785950b820d9c226c749064604c65b182c7257a418204dcc93108e16ec19486630a7a026c13881308137211c64983290a7a198c2dd809b04da04c675284dd143220ba04dcc930652026c1db88470b8222bc29e86630ade16ec09882670d76379415183370b1e0f444ef844d1a7504c61db8ea504e613747908c7926a2171c09885c726a20a8c2ec8289177a3d4a790cfab15223ada04dc84719260ca429e86630b7610c404d826304da0cdc75282a309ba20be18f8c7926a2171c098c2891df5026e218884719260ca429e86630b763c8463c83f90bb20a8c04d86bb1a29026e63c85c7039e4d443298ea504e647ec26e809b0026008c14482e9026220ba790cc93063d2a4654891e49e372e8c68a4c93908e16543a4859d236e3c6c2e0856f0b2a167411c8c9300c53c7e99d87f1155d3c6e96b8d709e2726a49d84f11892a018a77ec99913ba276494c89ce9c8328742588ad89c4f389c7204eeb8eb20a5a773ca5509622f8276dcfc104e53b4622a8fba9d9f004c3b84a4b894a12c45254c3184662e5456c8c231862275a765c01d1ced2efe7008e61177e38ba562c3690266333422a90991589271e4c484af138d3b26243847d1d7f04548264eb393120c8c4e3864f265104c622f813115253ab60e6933688e709a402484728bdb17b429b46c7866e1a1c36340ef81de0c9a74fcbf10566308a58ecb39165e269c81c8b1c9d13262c1598a568d9b30343668bea81a7034c10a447383e234a40ee828f0402093c2394e879fae3a169be810f0222328a658c6a91bba18ba271c33722ae10c225dccb109c612ea740c409080e034c9dc458f8b1e3a02741c66f03ae30dc2834e8190aa15541b84e1b870e0f0470d84669cf30c7c2c783009cdf1d24426860c9cdb2e845574de59e124ab470e4dd18d26018a67acb9d1a1a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23a401c85c30e2216ec101804114320f347768ef920f24bb472e86a30cea14cc2978ef7165a067c208842908da0e2c6c5829d1d920872101c23311d200e42e18eef108e26a449089bd0bb6067c2eb82029243247425786cc923b3a2453148e98072170c2e085bb108e2f64831831716c61d4446bcc0f03fe093c131824305fe02044244207840e0bfa3a8c23310fe1c0c4548751118b2e3c18a8a4291532b3c18a8a1c90ff49ec5f9448f89fa123a436cc190952299a2c7ce5b1bf605542c7415d8e160e1438e87a1032e0572418c37705d6249a2c7ce951bf63dac2c78ebc8fa7137c2798ad68daf30745f78bd314be1b5c5c9477793ba30ac1598bf6826f04dc1b44739895a295a378c59d05451b96148908a81a3194c4188421025a067c3db89ab16c2105c4da400f8b8a32740c780a901a2003a371c2c710a91b264cc84f313ad184e7d2929f1d0117de96d8d708bcb2314016403380664cb22edc711109a4e322c7c56d0dc5138e1008860826b191c09a44e182e639ba01cc03908ab09040204449802a151c2aa85f681cf02ac073428186f206c456682a305023502067c0cf0819102624384290a4e14a427f8c508803297411942cd86ea0b321ffc0811ce60ff61278eea87ab1b7c37843d18e72127a140c36906ea0a0214fc29f15b50e961c38b231df50d8e4c489c109462c8a1a2c0cf0d221022193d2a5089229f2190c84724361a42041c08300810b761548b9085771c44854429f95862b3c50e86d715950a4e31c9340850306d41a286f6843b04cc0bf8ac882ef11f4144845c81df0ff48ea887f191501ce42a90dd1dd500e603980ef007209c49e2403981de01cc0cc81cd007215bc85293e1085e32748e1937f132607ec03e833302062f1c1db885f075a2e34191413188ea471a077c03901de198c60040ef8072163c01c81fb0472211c33680a901de08f49be89a9276e03d67558e7f1bc6408c37140ef81de00e40fd8239108e15bc336818f238602a407a8131090e27cc5918d1482630da48638131075e0f42098c133051211f49ba845c81eb01cc01c81fb0472211c33680a90b4215bc8e180ef04ce08f410b80f50a4e05dc0988945090601241db8847154611141d3802d010e398c15d8db103c61d6c003828113d60f5410e804f1bfd0a066d882bb03c61d8c3958bbe826304c41404177826611dc0bb421d87aa100476e417786463f34551894481eb01cc01c81fb0472211c33680a90ade4dfc8e1818f0b2a05dc07a83b70a6e067c0d087b7124e0874140848309263b2c1d642819646251210ed2010646193c47d40f580e600e4077826703f608e4423866d015205dc2b7937f031e104421483af0a5203d427f821d06d20c8c1ba912d18a1087633685a90b4208f410b847706d20dd4493832b06460bac2ab812f005e3acc9db8ecd1c3a414c3bb80070fa61d6c0f3829e81eb063c2dd8303164638740018927159203d489682eb158905de22f81330263271c9d840ef807211540fd403980e61c4485280730b8204c401c82dd0ade198c16c80ee807300e490d827104d209bc053807302620b7438885c1074a19742c888af0a7a2c749c6821d05463bec6d9817727621bdc4d085db085221b4783421d866e087418193e4843b28646d993b0807304c4484803904da098c039813105ba1c442e0821d0cba14f4752850105020a8c149897505c3000c46f4293885214dc1db81a10dee0ffc4a2428180e604c401c8263066e203c960830327ca203c50c93b0843b203c96082dd0e2215bc2dd93c720ea410414c858505460edc9d88429043a0b840bf86a319160c9a10ec7110df619cc0d08900807301cc09882dd0e2217041d28663115e00e435d853316aa066c10e8281260234ec27084e31c050a06181813313e64f9210ec7110d7614cc0cd821d260234ec50c8d14843b0c0c09989f3137d00e6039813105ba0e9429e85910cba198c38885c104e63a94280868700061bdc01c82a30bb610a44a24039874a1974039871102620b7429e83030cc64e3413980030dee171c75285c1115e17bc329856f0bb20934148821d02660c7c140836b007108761d2865d00e61c4409882dd0a7a198c13980030dee0a442e088af0bde194c3418293043a17941b183208bcb184c190429380e604c416e83a50a7a198c752852904e619743888303271a000c37b8293049e176428085c1115e15bc4df813300923eec228891c874b0ca4098c0730e2242942ca86c904e206643a4859d047201cc38881310d6a18042fd86e5064504c636482710ade16540cc884d00e61c4436085c10e92486c9c68db30a02167411c85bb06060c8c64581310b8e0e922efc5df1152280a1d2c3a508ae3eec2f248a9882e3242436c423160a314c1ac8c708bcb127c2d989850e723bec5e285e48e730f6452d82b30e711b2603993c50b2a211c3a4859d047a08e403987110b8215bc1918b630d921ad430086e5a71e0c02364c8470e221b2462b88470d92336c09987110b8215bc2ca8b630e9209cc0988a9105021b92435c86d1afd0a061d285371b0a0a02372c6cd12891b2638885c10ade16544268c8b16c610a41d789750d92099c35d8297033e14ca364c71104e61b049c6824f052614a4099886d009235fa2f2c35918a516ce57f8a228a3f12bc28f451d89422642039c0730a3a) (ReplayFast.packedGroup 6 0x38470e80ab1405088e01c8c01044608cc1a786cd17d6296c18a8eee869f2474226422381a200e460082670b76121c26e8223085213fc193c0d104e20d5c2dd88471dfa0c9c1ea8406864f388c05585e2844710c419b89c308e63bba101cb2b06d106c628985170a323262007c0d104ce211c01c856f001e1adc2e086b10d4a146c2b78847069e4bb472e82a3191634fa007c041001d06be2b791c304e22512007c56f01a2003c13891c31d6d06861118c7b1af5003e2b78039108e07ec0d087130cda3ac400741a183f615bc01c80d104da063c8e1895d086221440d3819f035a06c446c89fd149504d6825836881a3211c01c80d10aea06bc2e0869d0d5204d41bc832707aa080c2e081a0864f211c0688575035e170434e86a9026a0c9c1bcc8870c820642193c1af026a0de406886a90d3a397209ac0d1035e17044238973108e03440d78039079a1aa42e086b50aea04d44ba861f0bfe18047e68d25033a0a062998062826b211c06881af026a00e41e686a90b821ad45ec89750c3e17fc2fd8281076a0ecc2978f108503211c34e86a912ea17ec2ff861f0b76090c14091f923aa1a04208897d092a10a450a85c7064d0f360d7803901a21aa434e82a3079906862ca8d46826b29b42ce81af14fa29b40f5826f01a21aa42e086b50aea211c4ba82350c3e17fc3008a9717b20f7c09a8533034210a4658413597b22a2409a806295131a146eb4a7d847a29b60d785c101a200e415186a90d3a211c1e689738b22221a1e6c3cd1cb90a0612191d5076d06be0d780d10b3a30020d7c0d112e60a0442380d10aea06bc30e885b06f2073c2e24281980203420e7c5a90fb106be06880390aea4dfc2e28c010b520a8c0d787131d620c1477741af839e1f6432f865b035e0a0252ec3b50485294617d8bd883a335bc0e88ac0891f123c5898b1709ca2c42517d0031db522a6762850e892313c427e8ad883a313cc5c2412d915208ca092c50b13e236f2068c0df108e124406885c10b861c3c01c898881a316442ce856f031e19b49bf91c3137e16a40e88039145e460c389812d0c8a321c0cd81250546448c068826f128903461518041235209cc0fb937d12520342007c00f060a0a8c7774a2f8b3a07445174409977a3c1a0e8c66d0b5215bc2c8818f137e4dfc2ce8491076a00e48d481d123061c4c3218645190e102409282a300ae09cc77d81f721e22ad404a912283a346a41da856f0b22063c4df91c30cda1674428843112ba069c0cf81ad13fa0a8c46c912303a2292c02b8c6b11b60c147764a4b83ee31a2248c039108e12442e085c3175928be4198a191e0d12465258a2f0b3a2944a0d8a19092129461da8a5113e60daa248cf07279e1242528d3b1149b31ac52d4a4b908e143c8c1859d0c8a15bc00782a3145e4ec45368eee945f167451748fb91f60eda517c56f031e32744df80571b5209ca501c7030dfa2c6a4f5c5c1130526262c8895487430e8474e495d875e3a82038c72b001601c22f2c2c50bc924f649e895c835306a44c44321a39e0c82247c4f3091d278e33c8cb893b73f046b149c79cea3a62303c5a90c0d0d262db8348938311ec96e40a99cea02a24b8c1df12e126fe0ee8b0a936b03e465944518a9a11424d5c6ed19b926566898d0e9327076c4ed499183be28ba4c4c19b097925e63878d5c92eb15bc1654067875e019a48ec4af123924f618a8c2e92430e8c06748d7a50606b48b448c592d24abc15592b090a3211c43288508d371c44280869a912b07fc67d487b95122c82404c1ff052d1d663ac885b05351d468af82090dda21d224ec8c5046511ce1198d5b20c6127443f43d5862e04445ec43a5875e103a1a7d0790dde2152186d07903ed037e18680df00720cb650c8eee861b037c18b42cb8b2a159214fcc2906a5037e423803901be04442dd87508223235c60790b10dce1bb42d6859b1915037e06f80390b760b2c137826303d604445ec8833135230c414f8e1909e602ac72789cc82232f6419b8431177a38945ec8f311de608cc0888e5702f222544cc82b315b5044676b8f31241e413478e8111065a0d3477342cb97b200e42ed80df17b2073c1658039069e20cc1d2824f1ae24a5c1868a111ce50c36134824316120804239830c874b09f41398337233e10c47a28e571d1e3b5c4048f4a869f2f6406f81cf059600e49be82731612170c126913b049e16b4900937d108e35c494b830d01023b4c6d6884307a90c362e185ad06f2211c1218c250b2a21ec415828f08621d245fa903485972f6401c82039dde248411940e181c24ae48f9890481bf080c0fd834f0072080c0c78c9d108e0c340f6826f04c607ac2e2937f238616a41658d87181e0ddc11f823519f60bfc36f80df08123c4c1d240df8a6e066c89183c101be418c4d48eec859707b45ec82cb1f7e0f04776891d047e28da474c2fb05f21b7c9c7430d840619b42d6830d007216ec6078751880e176e4d48eee880f1d44831430d80720d3c1018bd9061a063c42383b510ca25241d98f3b080e22e2186c039031e3274423866d10ca16b418642cb85a20b2c167430d848609cc90d91cf05a2085418683c11dde28dc48e434f840607ec101866d0b5a2524423937d00720d3c13981eb1ad208d41c5cd8705f10d3e33685ad0b52063c7d48bd9069e08761e08f2e8407)) (q (ReplayFast.packedGroup 6 0x3047b34a8d8dbe359a544c1990ab129f6007827a94f71aac34f891516ed25de95f8ed08ffb15ac3fe41b3836615e44bb496b8aa6152c7b4896a94db399c73283d71cbd291e65b83409407172c2e68bae8a8f05bc666875503690d2e1a584c889ef15342a484f70a8d17b67f39187229d10362f6840c93c34bbc349473187761cc43e0867692630eec33b49298c8a307a48ec2af06220e12460c6fd0b7a17a2206c429073e268c84b840c9153172c20a88c08bdb10a41cf86e10bd9223e86d886b808203fa397c041020506a607981a91945168e76089e11d8d0f3e5ab8c3a804b157c01283ce8497168c125470599aa0c5a367c2a90d9e114a129c277124a094c1b446d79f0a3ddc1eb8f828d1f3e9c79f46078dc236422fac4ff0882223c29986e72585163e37b82eb1251155e01a918889ab4754621821487530ea424d43f5890e181c24141838376060a177d0d90bb20bba0e2c1c51c8e137c36b43418b3a026a068c6df1891026e01c809b01a203fc40790210472036413b842b1f822472192c1cd274d049e28286c481a3034411c809b0086483c97e832306021a4c36f90a31ae10346743809b8b3a00e404d80d1047a09ea04dc0390b2a166c0688199047208f405780b104ea049c192894f14ca213419188010dbe21242ab89431f820fd404d4325824e08f40688275064a16542cd823909aa2f94191858f1df60f044a18341058e30d22c7c2750bea3bec1e0838712860f5424292e5163d13560cc84d4824f034419285950b36066411c8127129e299419188010dbe155c191819904720edc2c792b68aaf02c405780f301f20ebc435412781a20c942ab92fd047a09d405882390646049c58f8fc115220fd4438412786464bf411e8275033208e41db858f1a3622a409392b68b1f0e9c5c688568aaf03441928199047213561d78dab1ae10c960688f0f0b2a166c11c823d042e0c8c01c80b1085e2f940e68bc701b209d434791e90b6a24c41e083251d52378473e8f03009e1352192c27523d216d449883c114d6066421781cd178e215c05390a5171a163c37c83250aae298a347c27503320f5443889e30ac9155e20a8a7b0552291a192c55709521c141928b1919c61a3c62d4705882a2ebc1548c668aaf155c20a8325161e335c62c868f83861cba2abcaf3189a327c0dc872e86834184202850a824f200412686ed0dd2253c180894705a5034606880ff075e10bc2ce855681a329b42ce8239064603441b3834125fa1a3c6e882eb024d1a3e71586931ae10d0607980f9075e44b49af80631ab220d442b40d18b3a29b411c826504e202bc05883690e2a03443478be525fa0d0400f8a0300c51a3e19183af0e090346191823922ae02c4243850b133e0e4c068868f1746250a536c1cd085e2f1c97e8be50b3a08e488983408aaf0c8c8968d7086830994191836906820d542ab81df10ad113e227850c898f121c2418cf10a16131c2208dae94d70734065842d0205280e1d38a029497431c2c4c589274907160e28444891b0b9c26441c59c8e393c52b8b8f038a1232515cbf31fe2308a510c42b24f1280e421931a8d1f02bc1918849148a328a346c68d0d1e3c62345cf150d163c5a4c2c99d0d0d25ce1a78155153901b66da806d1bd921464288cbe824f406c093495d8dde46ca4a7c6e10dd21afa4a2c67512631c4435f48df8b224d9446f491d904e331c7e7834e920b014426a48998cea271216ecbeb05ba3032428d30f18dd06ae355869f03551f4e0ed806500591a0698d8680853f066414f41b38a9206ca3bbc199109a3a92340d30b1afd12469b68b14889b1244226416582ca15fa050c4cd014118561e0852c8bc700e413b45598a7a2712296cd431eb113562b68fe088e72e6c61582a917ed113656f84f3184d0c3e1878a2a888b2fcc7278c22881f18545a543ed8fa60fb2203c85725190fb656c84e718350f7e42b80fa87ab095413a43d1965e23e459b43cd87d624c21bccd9b1c0908666af8e711b9e08646ec43639ece3e7c7ce8f2d0c2e3b8a1a7ce051bfe0f6c6dd4327804611146d642cda25a2262123d22b14b5088e0ff90d883ab2fac7278c0a83230b344a74111a7f216ac8e983ca81df24bc26a40d38c9a0642068cccd05d63fb2007c00f0b3a034413880d70d7600e406983df04463792069c0d101ae00e435286b10b861aec2e086b7001e09c4133826d108e2974473874901a60cdc08884310a662f640cd819d033e0a6c37693331c2a1dfc3c3930123723bbc4f983d081a7297447380d303aa07c469488471916245c23e83ed19562c8c77740d3908e297407781f11a52034c214930519ca322c48b8bd908fa0d8c77740d394ba211c2188f1b11ce322c069840e81af003c2ce80d6835f261451040d79802035a070ca6b14f5035e07080d7035e0342070c03901ae03441388267064e20cc11183df048e3d0c4d480e1066e13fc3bf43278072035c79d91af1f0d03864d480e1066e177a111c84707aa26a2070d3ff0eed035e0708429031e0344007826d044600e452e81f11a52211c8ee9201064e20a47d4811105ea0bcc06b85590a5a06d2193c0e10852034401c836904ce333419340e18e2a03441338431066e3274007826d044600e452e81f11a52104413885bb2402038410a82f50ab103860f89201042a3f4450a89052572) (ReplayFast.packedGroup 6 0x934404413da6860f041ab8199027a0abc2398ae3019207ce126829b052e080437481671ba60d4a09ec36314ce04f456f81bd26860f041ab939d0f421e943c787f3092207cc064824d10720a5c15c81f105bd07ce56f81bd26864e743ce90110f4a1f1c1e08357267a07cc3468c0505164a8c1228d1d18411a360e69286892338ec226840a83e70d8c571831f0f5a07ca1b1cacb179a0d7c5ed4073849a01ca1a6c2b321f10a0e1b38944834f09341a681a71071059e0cc824d04b20d4c139816703d600b41008eea80cf0ed403340ef924a4e1c13d40c184d60764022885f0226069c0648261069a2c5406080cb01e6031409980ef194e428c19286df078238d43468bd91daa3cd477685e1120612445cb40ef88be044c130834d022a01140ec830f18fe01fc0f680ef00fe0c3c14190130a060f047a9428385062ebc95b40ef8d8a03bc1b140c183b2011442f81150226032c07980c5033e069c1358261026611ec298892f01de0fb418780c08fa72e2c3e948c9855602ec46446f5969628b2038c56d00e1038649e80e1152906be37a9385035d2a162c38a849687466c00a83ee967b508413c42d98ae608f40ec866321120b640fc8a7a960b08f44844617837a342221fc617087e3df2042c083010917ce262809f160900362f9800c9617188c2ac4b078332142c283853d0c4607144e24ae989e62c1a4adc7030bd50cae742893484970cac12540718076256c8d880710ec52b367428db2958b2494059432b8656406a21fc1090be610fa532c5270d56143a467c37b14ad17c63b088030ec600ec2f888cf168511462ad8450924306645a741c58d6a071248ec1dd15991b460e1891c86eb0dd465d4327802a0c9a00fc01f1241134e2aa84d28c971c4436841918dda06421d4c64b0751291e9188cf486ef0d5c70d415d855e05720b5c37702d50c3610b830c868b00f41a24a2183322ba250fc3751b0511462b184509243004449047599cea1d621c7c199071d134e2a684d29417000c74349bf8332299241fc571107d035e21780d69027221c5c346fb839a1bea34bc4f50e12058c33488130bc21a5a468c623170d208e27f8ce08e8b09ec36082728da319cc8df449184fe3ad21f9d2530059060e05e81630776060c3a287c10fbe0fcc36888228827124420f841315f10b2e2cd82ca8deb06e40dd81bd13191b0604186c1085e1bd2415c341063d1b0604186c10deb09a407f46c18b5a19b41318a210b861b0437a8083085649e441592ed06822972415c03919d51b0604181dd0b5a288413485c311a2282c1338263196e0d049469273048620ac2c389bf085617dc7e086c10dbe2b12360c6c1122e287a505c70f0c82199c0418a4691a3170c13485ad03ba010465b88d10b22260a468c0410b86098c4688329061923462e1826900824a3450588d120e24be44df4ae396162cf2510c083007216b40ee8ae30d3a1aa4131826901fe32dc4808749110e1bbc4be8a210485306606489c69807032442e4bf5a3ba25c2463d059118d2f4e22f8e4c978b09ec707827691034724262855b013a116c92b88fe8e53056c6b944b79fee2202000c001096e1f6c3944bc180a22c722abc15b0452155a5dfc5ab098a499c04f802308b6248c2a686af23851a361b48bd907823cc21b1c48f06c51a2e6d1868d0d152ebe4d583268c77174c31d4a97a0f207e454b428399d635ac2dc86410c1a0a0a5d6c08304852e4e12782910dda33b40f58874971b333c18080b125192e1616684588e5f03243974b7b875e020c5bbc0d91dde3a346f88f37044e01447ef4b5f86820ca22fbc1c50bee09c40cc8289090e480442b46eb915e0ca22fbc039038a020c2fb8b5f02e6075c375870f0e2203fc9469273075e10ac24d8b77260234ec70a4b7783321d242c38801256e3bba375c1c516be075c0cc85c10ade394436085550dd619cc041928d199605da5afc5f7038a020c07f842b1a9647743c38e148bef17042b781c5010617dc3588367251a352c144847d025e406c00b8d2511cf26245ec45f78b8215bc0e280830332239c72889890b2a4a342fb48e7838a05cc0cc85c10ade020c387928d08fa17dc2ca92e5220117de2b7904116bd07160e2803916ee0ebc35d86af0ade1a8c47381990a0a17043a489890bed2dde35d86af0ade071435188e70332141404185c10e92262483c807d01fe4bf413480af0c6e17dc8ea92f906e125d65ec8317191607fc98241c58d76066435786a30b82170c0e280391312000c72e41c58072170c2e08b770d76066435785030a0a16ec0418989048625d4137934d04c64b6c946841122ae2c0c5ec92b703892dde01c8b770106090c1d7934c96ef00e435d81990ade16145a99075235227aa5b3c19908d20b4c1a5894b221d0d2e302834a96c312641d64b4f9296416a5a5d3111565064636f82eb032120e68a18838968717c49174b418e1e36fa595ce0909292c8e2ce8232963b089c7f04b1b882a28ca58cc23b008120be11a882e962b0114589c23d203d2c462628686961f020c0074b0b95660d7c5974b098cd60d746574991985226fc4c88354960b0a9401189228ee70acc3b9816895ff2f748b28bee8c7719c431d4ae194b608cc18a8bea959b216c9b04ac983321c3c2c9859914c92b161d7849b00c50e961d287b6958345e41938d4e8183))) (q (q (ReplayFast.packedGroup 6 0x266c7f98ae483c3146428a81e10d36318421689e883c3144c5f8400d9b3e01546a28d611a0618f40f08d23001a09a62318d8c801b098c69b845f04ce35b43f78bbf1afa02442d287bb0ef21e2c0068de71aad07866cf80551a8a3584681863d04ce35b40f0826904e61d842d6879906ca1a0c336426784da099c35d8d231a6e09a43ad87ab012225246be463da83e367a1b2c37b06c909a62b6822524dd01566cf826904de18f402a8d331a32003c07b8ce9006a1fd43ad87ab012235243f9919e8c7b18f4007475d8e26232a31ec63d0a32145428987f30eba10bc650475d84d218f43f982710ade02c40578d1d085e066428c8513036232a457b8c63189e0ebc421849705520d6443e908f1526023a31ec27104de09a428987d70f8a18f404187e9044e00d40f1875b0f5602443ae919f23a229ac68e8aae9027146428b940c83cf089c0f347f38856003a029c30500a60c5a29cd3df08670ebc1f8ceef1c4637c474680dd1e823cdc2b58bc0875716f460b437f82d24c24920436b838e4fa2185cb2506d609f405a41a188661302069c03904f5023e05a81a101a64f845da840b17d60c7c3f98a4906222c945db80ad094e2ecc047830b0a722eaa185c083085627f41d580fd0397051442b40d3816a23540698bb4834302d40d081cb1771068620580b503424a7c52493e1225a2d1a0e5c40b016a068494f8a49095244b45d941a1881602d452481a117720ca42548cfb176506865f5840b016a2c943f98a4906222edc18587a50f8e4f845da81a11c9e129c26e8bb326f61a4c896837f1f9a2eac1ca92050b960fc41dc90c6834302d49f08bb5083e2eda069c0b501a64f845dc40d38fe62fac05a8a490622070c2058b25176e12a45d990fb081a2eec4548baa816b288c20587f3016a034c21583370bb201044358fa5174a098434381a10ce631e419440d3819217648738337008229ac208886b1f4a2e9413282610d0e19cc63c8a810652382c5d0873c816b102c020902d0832102c020902d181630343f98beb081601048168a5b0622072c0998a23015a0abc57484dd097619cc6358329063e1c3c48780d30b8e174c05a88129447102c020902d181a302c66187f317d60abc5748aa114460d7c34c4ae98fe62fac1578311083e393a3f9c40b1665072e0e581c315351e563ca8a5a88172e445f5840b06ae07cc569835917bd1e561838bce881716745f58b910f2a07fc0f88f0f08151e560568b9110020ff437687950646020c5c683410b36458a3cacb9101920a5c570879504be3cba3cac0c910021e5414b439194b608cc1c88bce881732ac9a892a512fe1e943f98b4d081630f41c88cc0881712c4574840a969b2a6c51184f3081524ce37b8673126523ae37e917a900734ac6034707810640b230bc707050a185a213cddf1cf63be401a856d084e079c77a87611fce200c47545f393a230345f5853f17f106065ad8b6d169a14fc4d6415182a2054c0c04003800617ca195c0030655220600188809057000c41542d980060b625b3c00316cd2efe0018bbe921b000c4864b5f80062d7a0d9c003036529ee0018a7a8353000c0d44b2b80062caa1e7c003079d151e0018546898f000c263434180060d0204dc0030135163e001858e8697000c1a54237800608da177c00305dd30960018d0a91bf000c46f49eb800627aa610c0031a4d25ee001897a983f000c6824c1b800633125fdc0031b29236600188d897b7000c63948b5800622d249cc003127120fe001883e92af000c4ab42a580060a925d7c0031ab111a600184688203000c0804b8380062e0a5abc00316ad24ce0018932972f000c6ee4911800624425c9c0031b412e2e0018da48c4b000c3124b6b80062daa4dac00313692e1e0018cfe969f000c65a4b4b800633ca591c003194525f6001897c9307000c4c145218006148202dc00300b5222e001888a924f000c49349238006248a48dc003123524660018918922b000c48a49138006244a302c0030c0923fe00188fe8fb3000c3ec44bd800612f237bc0030ded06d600181b495af020c83b4acda2ba11049ea4a95839a1c52539c00303ba29ca49ed05f122f000c9828916926b216c85a492f80062b321fec01307f9240618a8c828f2b020c676433b8f421e743c7879506760b8a442c23103da07ac03941f3819239d40f94077819239d460781ff17f6093c4008077172521662cc895489eb192416543fd80460ff2271c4e311090e3627a838c89330c9c227c44f093120e600a82c51c69202600189008f234cf45c744f7846213dc3b8468d800615c435a888326fe16a43ec8c00892347547e69082839f000c35a8571039d044e089893488e708d483c436381064d3216fc54f2169073e44181fb26fe073a09ec201027a0c4415ccae3062a2c8a100ca6706be287209ed34307820d5c09e835f143a080499e80c924b2093441c825905360a5c56b833705721ba40f88ad106a600841458791253a0d8a145c0c9049a0a5c42c81ff01620104939420186be28740e1934305521734454888d15a211cc71d413da6860f041ab8adf027a06f4100939d0f4a1e743f987c72022124416f933d10123474122828b0d19202661092a30d1b3014239c08314d50b7e0649259049a20e412c82971842151419b82e71de23012100d34307820abc2398ae30192) (ReplayFast.packedGroup 6 0x11dc223817112a620f221dd0e317b110e634f86ab0ded10b638786230a7a17dc35e43f79e161e1478243dd88b233ec7f343d78d8242d21dfc4d70272134433d43bd8682090a1cbc45f17063eea0e5d28d0292072a1b2c29b21150d2e2378e4a868f02a474b4333a3ca20f216ccb6f06d1077e37b867b054906ae0aa87ca833700d49d1416b8c0a1d0a078c23315b2129456a40c7849a26a2062c57102a2031c06286010cea487460c82d30046449413a80c50c0219d41698015162503160a880f10e1e03140cd83290c0218bc35581df05962b749b440f1818e054436182d9010609d430081df0cc6307c8d988090646098c6a385b10ded031e062819b02a218040ef86a90d3a1b041a988650b1d03160a8860106960314354869d0d820ccc4bd82eb10624a9c37b40c58c0205440ef80c50a6a11a445a848d05d60ba433a81b502d60d1c0b7836524e6031c7eb804528421a0418e862f06560e5c0d580f117150e5e300831d0c5e054430384751f9a35c21b2c86f0081031e0a88601018a22d429a82e9036a0d1c13a40c58c020d2c0a881df018e03140658365162a03cc058885704ea3f0490781070cc60c8c194862f05d60b1410b845f064a247489286f70d5649fc53680bf155e08cc258896686cb031c0a8874504f20d943318323065207ac438436582a21d1411e8b4286973064064848c8667077c43480cb06950cae3889382859f008c162825c84c70bac17a824282a3098c0a842699b7237120a8c60106ce0b4c08b80230d72334416788290d5a1adc35081df0656243c0c4862f12d60bd42bc836502a22c8c1348ff906650d965e290d90efe20f2195c5710c020d9c16980230d72406c41486b703be21a465682698c020b4c08b801d059e406c7e6882902a22c8c04188fa84cf047c80d8b851496116a131c367240e38aa125c59d236505461b38601268902b613e80ad10b50236640808d094e12c463e400d801a0542107c00d077d07a600690648363003439941898d5a1a8437b41139cfe00ec72540f78fb22fea048cf0b1e0e0f74784408b92e238d2043c3370efd01be4c0831680ab406c84c40318ae224542b2400d801a35dc1d787ee801b0e5400680310f2e2c3c1db4031801a366400787f3085e30e2006c7ef076a01bc00687ef0062117c6c68cef08f201546884031801a15c403780311b1a33bc2ff88130f5e1ee40438d93110235f40488d3714e618ba043c03100de363407b83d71a2235f4938800d0bfe15c48d184cf0fb218ba037c031001a022c23084651a2201bc04381130656364a045c08b00df1f3c38d806e8117145428b9411010e10ec08381891a2200343f78d570fa2022c9034189806236cc6884113806200343f181130fcd04362fa86df021905ee2ba86a90b89022e00685190a2a145c289847b08f2461c7e6808a82f3197c458820f1012221a086c6dd159900c668180310fde04346888189081a10bc28c851502f22bd457c800f1b320f8c2de8d930a022bf20bcc00d0a3205ec0bc80ab1b2635b44fd86b9001e509c4ff4189801a146428a85130312328457b817b02f2364c6b686b90a1e02ac22089f91b1a020c3e68cee8313144c56c842b001a144c0bd81790156364c6b68a130d721fcca138a16821b1fbc68185170a26043458681b1085602ac504410d8a32145c217842915e602ac4fa40f788de0152045ccc90852325a018c7ef1a060ebc6bb87ef001a15c403787b50eca00c46cc808b1afa16ac8e188830d3a1adc3548199101224b436c89df07f225f2037c365102634bc58c8cee806311b4006803100a2204c3da872d1a8a0374724806f1a46085c849408b8f5e1ee43da87650a3214540458091077a34dc29d826303d2348a043c5f9021a062202ac5170a2605542a08812801b367c02a941f010e0154133800d1b3e340c6cc8d9307ae35f404c80f70eb612fc0598d11008a118a07bc00d1b3201546c983d71afa099c6818087097e367c38c87ef001a366402a8d9307ae35f434480f70a32145428988131aee0fdc2438c8f191a192c64a40f7810e0154133800d1a0636646c98cef07ae0c846be4087810e1fbc1338d031a2203e407980430979021e09080550fde146428989f3090e10bc2158c8e80ab1fbc6cf85150a2e144c1cb826908723444238805501ee33bc0aa808715362aac2208aa4810f146428a842d151e13fc54540559b3e10e4688847104d200346cc83970966348c022826104d602cc69b8d6d010e026402a843f0f76355c3bc824a89670e5c6cf84391a2211c428b85130eae1d6c3b187ab0fba01549c3941519dd015604c809700a910e613493af072d09a61cb82691a22282c3f742699b3e09a46c684390faa1d043f7810b1f5a11b61da8cee88c71d5c691439d811e09f442843979a06099e13387ee86cb146428b839c84cf00346cc8d9f0ad2146428b83b5075e33bc6bb8051072e1ed43d887650fb60f6c6be826708be11c4231846d18ee34446c68d9320de156c8dc926684cf00c428b8513096612d432a81551ac234444078fd31a45015669b80911af9003602a800d03c3223c007400d801a015428c85150a26003c041842b075e10bc94681b1191e22ec650400d807235146cf80550fde18f4681845f1ac2099c6b6837b001a02ac0f08745001d078602a851904c60784287850d1a3a)) (q (ReplayFast.packedGroup 6 0x85c53087cb12ce298c384810b0cb201c42cd8de91bea182c42e4005827607c40ed8fc500c200b458c845f0b3a00cc0ff8233043a18e4171878d102e1e7410b8e550076078c3b1873f033a041c0a289bd099e0534002898b14c6299c1a68a56829b39540aa8df0820f00ec0f1814d020e04644b3826d05271c0c8bb81550ada17c46fa421d94a62f5c10e84a917a108765e6819d028a133c63582b3139100ce11a8217163203ec7e2802d1caa01840d6819d034a161c0ed891305ae052c0a182f307be2a8c6ef8ee51cf600cc77c417b82860f7a07dc5711f8a00b472a8061035a06740d281db01f6052c0a28fe911fa150c5a5885d099e180423c89e31dde0ec430f821c81f715c403081ad033a069409d81f101f63fa45a5885d0bfa05ec48a87d90df2183c11982930cb2205c3c682e317a212a4529417b80c203ec0a68fe90ae206b40d2819d169621744af8fc505221d340bd844b043905ee7e2819d00c203ec0d28b4b029a046413e802d0d0a3bbc04786cc81f715c401680611f8a06942c381db028603ec1b282bf046a422c05684730c3a1a140bd42bf9f8a00b434282bf02f7296c58c8c6b061607fc0bd42bf8ae212fc3708fc50b0e076c15f8954897f3f1483c81ff17463bba15fc2f3005a06942d385b1073209d415f847e86cb17fc901847508ba15942d7894c81f70d9425f814300c23f140ed80fb10ae13440ff85da89a315c432f907881f72c647e281ad033a03ec23c44bf8ae2197c239436585ee1bdc2c381db006216d40d282f3073215c442685a906ca0da413a421d86d208721b2c061035a08d41b2402d9f8a12fc56b81ad033a00b4023804301f6003c56b853887e315fc9ef91cb07e1043e1138e8c805b076c0878061005a3f1425f858704260bcc84581ad033a093c270856f0ae6134413b45139d1a089c6f844e1a11621842e986e103b6161c1098a9712aa243226dc099001e29e225fc4bf021e0184268c1db0086477401644cf90ae4cda25fc19d047606b407d82351f8a11e60078538876325bc92482b318bd0d56056829a835711e4282847f137a067483892c101ae43ec4238627109a0cac0a8862306aa336c388810d081a117c25f912d0c9e3f4418085bf07622f6c37b832904622e8c10b927f1bc606ac77444bf97b20c8c25accd9202634d223cccdb0a0a043420680d7141647741e4883c86ab4b043118355088f2f641918e5486ab1414388840d01ae44b47e68bdb14d9043627f810c853f298c44a8c170b3a34aa136c4a9182d01de40a807683a71c3c3fc418f92c60ca205ac4070072003c05a8c9d03a61b0404180a501ae063c137857704da49cc8e1829f129a0f042478eff1bfa3ccc115815b04e71674516418f801e020c13984b5080e00e405a8c9d03a6063c36080a506d215bc1d788651a0e470c4a68bc3059a1f641aa8177026509ce05280b5001e063c01c840703a61b0433688650b521f641394407816a003c600840701ae1c5401c8c9d03a6063c3608083014a15bc0fd88652386300c139826f24e628844a68ec90782123c62e8efe84e709cc5058355890e0d52203c00f010612d4138826d01ae02d438a8039193a074c0c786c1014a15bc0fd8865238624d470a82431a2a2f644c890e3256d02d601c80b487eb050c20340b58b82003c2e180830fe6029405a82710d4a1ac435b928d07ea121c23e82891012477409784470f0e005c4738e1487eb02d435b800f014a04cc1aac08313e6023c13e817b85ba293205ac0a506aa11e405a89f3001e020c0bd8595061629320bdc1d707ae27cc2e1877715c20b7477740b588f206642e0800f0b861b043f980a502f61a741fa8749110e17fc5cb827d22ae25d434780b488f30d540cc85c1014a12fc24343558332003c36080a506aa133c23c8272899f1704099847d097f0fd46a34479925e11e42fb4355801e020c137928d0b82066405280d706aa1d2483883f50b223b2403143f582f61a7440443558b8206642aa83551a8e04ca1aac5551ad206642e18ebf09c1029600780a506aa07140994355801e020c05280d70a1e11dc2858c9d03a615bc4a48db7141649ca029c2d300a502963468355014a003c01c81990d5e1a8c0e2880901ae0e2c2ce887a87171d242e18b5313d61bba1aac0d70a16143c1fa800f0d82029468e8199010610ac01c84dd082229144cf894706aa2c8c058826f10ae01841de8eeb0782133a1aac18f0332035c9a886c1010616ec139857726fe24d41aa838b188e2bac4db87f08717396477d82a102ae28da1aac273033216740f5871505a6131c239838a814b035c13886bb03fa063c64e80a50db2267a052c6bb01ae142c28783f5001e020c1368271009207f425a835700721b0426e8411128e136c42f80a5005a12fc1aa8fe70ea2133c1319252899f01fc7778c6b1c7223e452b44bf8d760da21fac5a90cfe4cbc1fa44b584e249ca24cc07f1ddd124e58d8a3c81af124c36f87130e22003c06b8a9503a612d40418a6b01fe4bf45e38857093223ea25ac00f01ae100a249d0a5001d1246841849309210f4e4518f6d07a63d92259c6ef20f23062252c6551e19125649c8212891b298c2de8a6688df0ebc24a446d919a417a234c35f0ea511968d8876300162222231c6a90ded11861fe8b80888f4b94692443f80820eda08ac55b022a) (q (ReplayFast.packedGroup 6 0x137427e89b901562b8c5208b59097210cc4dc84a904662d545b2853f171105d621e8b3715661c4427384f909ba060451c8b69037206ac66d90a516fa2d445b98411085226c4159836d027e2d7405580bd0a7e05d40d841818df6060451a898719b602ac51e8a3101ae10a41438a3306ae14fa0c0c6730e2214bc06b8429050e0d5c0c081ab074208cc2548b34830326b4055818088870c54834443d89ba148c2798abb1af219cc21e88d1144910f650d800f0ce6129c55c84411142135c3ff86ed087a29a2219cb7f021a2de20c5c18b2199109e34f8508884b334c18b44198472166c686441392b21a1a205cdb91c05102694889c2880f16fc19143ef886210221d0c50501ae23421c8c653131a4a4c25784a913ca06ac4f3415d8622057215fc5ad057d0e2e33e896086cb1094464434f9cea24d20c1c41703050d360cc8b0a836b15240da432d8c8e11420e9c62303a5079e01a81e6864f054491842f7804620e2060c0c126f90bce0e1890085df1c2c36842ed8b8218ea014c029064d007e00e801e85c7158c26941258aaa0492151c45f12ed0a760df8696836707640d94295833217920aec1c302b9060e2738182842315c453d41f986061c120f0c597131106d62aa83a08353010c0d4416b954e0acc53f41658852336a0a5cea7217505262789150828b13f42de8ea721c90466900801717e9045604180cb0d9605140a4802c81a704646e640d18b7a23aa052c5cd084602ec34a80eb0e6a202c22985eb0e06322202fc2a51079005e021803300be029400b8df2808f16c42da82e0802f010c023805f0266029413b80170026034c2db88771f821a1c94084290a06034417087150dee0ca427a832281a3010c02f8133014a11dc23d8047007e00cc00b80d101fb3bbc252823281a3165c457851b05b20342069c04300be029401981b6814b02940f0405f8066010c0098de5043e34543f9878680a71674488403f8e8a29f2019c0330072014c021804704ee09ec019829500be0c7401f801310820d0c15180ff0856237a029c043008e09dc13d8033052a017c18e803f002e004c00883670e1e014c099853d0c46243c81086e526c2219c5c09289069e331c06c8fcf104d017e0198295008e00fc02180170026017c07e81ff044616542cd80a90072034c2f18565049a052c42080530266351c0b2811508fa0d0464585052511052e02f8033008e010c07e82950bc6093406981ff0152166c00b86e11a4234340a5893b06d2011c02180d30d6611f409941658ce61a9c2a2883c81370a7417681b480bf00cc194809b0066010c02380d30026178c1a1803f17461bdc02f80ff085e2d7c0c4871480bf00cc0218047002600e414a801500be08e43498aa28137010c02380330072178c14a803f002e192432680fd0266166c1658c3511ee20f423d85050136270a07ec3290065017e3a1855b1c61014e15f880d06d2097453886a70d660bba019c04300c2010c01f803300be014c07f8a1880bf010c0238295002a155432687430b0e0bea029c0110026010c01f8047052a00cc00a80fd02ca07e413b828f00a6067402f40538022004c021803f008e0a54019801501fa05940fc816b04ee093417e864900a610ca0b5c0110066010c02382770dca093400a91e102d61bbc387884083f3010c0238277049a00cc14a803f002e0054219870507de47842a68b0316a624da0b2c2111c620be494682a281fb09dc2ad82510e8608446cb81f880670a54023803f0086005c009824303fe16742cd8ba301fa00cc13d827705c616dc41e89c102c90b8e13d82770686322c5e28714857f16dc7fd40338b3a00ca07ec295007e011c2ce824303fe010c0098133006609dc29c80fd0b6e23dc282883c81fb38c407e4295857e0a5419142bf808e00fc021829517b200cc29c42958b3a0c7c1828047052a010c13b803f07e10a560218060852712dc91a426d97de2fdc2608ace848f399c2388f928453253c874421d8ae620242cf42098c8a21d20f1ccfb0fa645e20e2c91708b505ee0e690ab09763e0c2be84130832048c732414d82ae46c20a5c151116504ee34e8462823308941148de0821704cc9248e5481bf042c35d86b501be035c08581c510f5042e35786a310121aec0cc86b50b3a0e2a07ec30317b212741198fd110fe0aa407dd38914ad01c614a86ed03b6082417e819d02f5018605a81e08067101c0f0402d90ae03f2002c1db034a06747e28061005a03ec00280331fd2150c5a5827d00e2133c20581190581041e2548c0680e301840198fe9042e150c47e800500e203ec7e2802d1caa07c40838ad324921b341c8835f084d041e72a83b108e23be2019c071020e07fc01941078286052c002807101f600b47e286ef1b4e200c52d407181f601847e285870b3a084c17b91830b0e0184109814b000a1cec0d1824680bf076c50c8b1907bd00ee2b98472800b161c030800504263f140a181db033a06b458c83df065900162ce803303fe08d458c80fb005a3f140d6819d027607c40028dcb0076017c529403b8466395431c82e30f1a1e740aa803b1ae2166c54f885c807726f452b8a67031a2872002c59d0466117c01981ff042e2c647e2802d1caa01840d6813b03e2076c01d81e3043a18e4171878d102e001403884b118460a4c6b884430b362172038c2330c72) (ReplayFast.packedGroup 6 0x3845a292b721f6141454c405981422c8a00ec0e1000a08d400d83eb040a01945ec853916ee473a002c7ad003600144529078803708e4845801116261eb4173805d003a006c94f8fc501c2076c2c38005109a41e432989c500ea25b41709201079a0d9c49585e3239e10ac4da80f9260a140c1cb8058800b001411c854d0a96076c3754059861638f2002c59b000a0164900908a80b3001400b93210136153400281db0a9622bc10680591fae04cc6b885050511016608d8eee800b00142c38059042604bc0ed854d0a9622bc04d806f069615cc2b782771dde0a440388fd1023728640418ead1ae101c672a901b05ea4ed45b58485061500162c38059042604bc04d806f04ca3bbc50c8337000a15bc0ed8083216a215c993807102362c8c53c4059825e076c2a6854b115e026c2b980591dde28643838513188104be24c809b8a9a152c0ed88af05960c5a037c59b05aa15cc2b782750a960d2c13d91e9051e2494546854d0b0e026c03780f9016222d471a8495025e225a037c56f151a15342c391cf2436084c16982fd00de001204dc56f0ae609ec36282751fb610442a5834b23d20a3c13e8925151a253c2a6858703b60c0c7e28363042606a41bc921b013614a421883af074a23c45e9898509ba28640ea409b929e026c0b88673031d0de62b7857304f603e442b88ff175e3eec04741a983524df216ac5730ade09d416a800f0ade0de450c8f07128620cc143868686f3165c5af4363a2be20ac8e742d58a960d2c2b7857304f609d48f482d5151a0d8c5d28a2f060a29e21b1c54d0a96076c17e8005115e0c5a16ac56f0d8a0d2c2b9854d05aa09d480d91e106c60c5c7778a7905821a1c281830a86c715bc54689808697161c2a683670ade2a3433a854b12f215cc0ed939704f609d41f582cb21161eb402e834b239e03e448f8b5f15090d2e2b9856f272e076c2a5854d0596422c1b3827b0b0e19d44bc894f003e400c18b8347865229e21a2c3791c010c861b39132857f072420d41158856045215ec13318be395215dcf7713da3b0214bc18906d109a608f891a843742141e541f5890e27cc04741c5826625bc72a40ef81be071439a880b01dd0716211815b0fc903be211845281bf108c2e688a6819f10a478340a586963c2204bc5792841021666c815702b609a2040cfe7203633ec729407b8ad6055423293a0801f020c423800f161e0ed41d98081010a0104120859d00f64e1c90d8321068a136c04b85310dae14bc0ce913701bd025e04183b507660204007808500820904587823f0b3a4e1c26d884700f6486c1a283ff01de025c38885010a0a1ae48dc81c51f762b8204bc083076a0204007808500820904587823f0b3a166c9c3832109b6025c04a921b07fe03bc0d780a7108e033c09d81f512d24ac495782ab014907d667d82fb1fb20c9c5e98e7715c104ee4d58a4f1a71033e1b48bd9058e278a042c03d00b208ec04240818082003c1da83b3161e020c11f859d15f637cc13b8c6502761034551400f9632033c00783b50102020c9c384091e0d033e2ce8040801f01042ce8083001e0ed404080411e0e090411d823f01063fec57d8b8127be285467d88c481030ed40418bbd0766459c1f5845505760a5c00785a30102108410d925103e9020604183b5177a0ecc00782bb22ce211c040859d0b3608fc2ca8df3057a2e8c06742bd80462ef48b393db057a37cc43b8a15174609dc4d18b3e85770ed40418bbd0766211c020807b24360d1214bc00f27bd075e2a5830c832b174c67585d70329062e0c590f882f718fc306417396d6121209dc2bf1a99044693e841f1ab5038601c800e81bf4ac4957841d01c1035e607824f068d030e0418b5e816b0a5c43c829880c328fc51b4039807202d42b780830d82036487a806106c6037c1eb80c30dbe160c06b9075170e085c1de8be50b8a470c89188e50782124408890a5061d04467af8f6b1bf6241474a40d781be030c37386df07ae02d41b18061010643d40cc856f0d82167406b86410c8a16ac18287ad143e23941878ddb156a3cc206fc0612715030e1eb80df0b56249c47280b501060d8c03085bb01ae1c542ce83cd089a0c3c6ed80c281bf19b4030c083016a43d406f85c100c205cc0884061810602d487a86c100c22f9482d80af0162037c15d85c1033215bc0eb858110ca351c4278a750bfe18dc09983bf088e2f6479784bb18be3d1c20f8aae8223020c05a90f50d8201845f2905b04de02bc05880df057617040cc83d7027617dc0998e27086e165416583bd0c6e13545a5811102f510de03f8eff1dde2b1c596417383321b7c2c1803102e508be2e688e2845b05cc06f8a8c825f1b8436e818f0e1e0c5c3888233045a39040978f2e845b295c2588bf0825f1c3c37086dd031e0c5c388887b0dbe35c40148c4126a208b472a8017025d08b61ac87110e1e35c411986830df205f421b81550962308c157939d0f4208b43b7878f103207c41178cfb17aa4aec8bb856d0f0510de38782330e2229845318619055e29645078e4e886713dc0088448870b30245698c0b182219a437f84c286db45ac70b40d1837602ac06842859a022e420e8c3130e9e0e1436a8284837329ac5ad418189ba05d40e88c9b156606e40ba84fd09ce06045bf41b982ea10dc55b84fd16e10606559817503a2))))) (q (q (q (ReplayFast.packedGroup 6 0x1360ca90b4806b4a3413b8c191a1a0b3c3a14033815e094a017c19910ae1d12005c03f10550026023838f04b9001e0038f0702b22862003c009005e01441d98e011e0e001c79d80e1007e407411e8e9b03ce1d8c395823901520ff47608159108e0b2c485832d02aa00cc730400980a2001c79d82391d82038401f901d047a3a6c10b8f07005e0ecc700804f21b216140ac83ad06e200447f080dd1c5e09945624007805e01441d98e01042e09f40ac88471e0e36041818057046a3a6c0e7803503ce1d6c3b081050f26001c19b825101c208541658f8501ba038c06d85ef02b6155c717800b009a09947a9837b06320c6c15b86390caa195c2ee8f870c023c941618331065e07a2003c02f00a20ecc7008f070606015c11a8e9b039e079c3b1873f0eb6001c01a82172106166c10a80dd0aae38bc004800b047601c419680331cc2482c0a68f810bfe05c2038c02f00a20ecc7008f07046a3a6c0e781e70eb6001c13e858502b2211c42e8565051e16841248ede80af00bc02883b30b0a0564423824321b20ff4054925b03d6159419680e100a202a41fe802f0b0a0dc41308d4c805f00bc028c15913523c1a017c1e500ae08f401780411c0100be7b8805103ca015c070838902b23c1c80f8c75101e00fc008802f1c5e39847c380dd134e21141108ec1086623f4792820d02121e24390808918ca3b7a02bc1e502b23c1c79d823f18ea38bc1278e010456037479d805700e2261a127c23f204a079211fcf3b03ca459c13e8f7102b2211c783821703d607b411a823f1d8202a406b8e0119ee1dac3ba8781049e098480182ba849f05647838e2f01ba304c15a423b84fa093c04c8edf104a3dda0f2ce9b01c23e142b5843f042e09f47b881e50eb61d9c67b8ec104760eda106c2d705ce48e479241cf8ad608320acc1591d36036478380831c02073c13d8f3a839f020c10781ce84f700e410a856b1f09084e5f290091849073e78381591d360104700822703023e0c109856b0ada3e140e78f868427084c79d8f0702b23a6c0208e0101b20856113872884273c1c0ac8e9b00823804113803501b203847c2856b007e3e1c58e8fcf0016012c76088c31fd23c9416b8768841f00fc1a0415982b2020c63a80fe82b308d404180ff04d63d4c1308edf1e0e3b048ab827f047a471479d400d82b20032106c0e11f0907f633b9141206507be20b912880e70f0403989a882ff05fc3458ade83bb390c2388ea283ab02ec155889e835b117c3788a98835315fc9ef817b0b3a3bbc1d781a513524a3421792b71366125a0bdceef03fa05ec29c85731be20a840f7902a82f74f7c77783af0afe0694230858703520fe41fd83370d8e439c58883f10b6e132c2b9803b0aca1f640bd89f7061638b44ce41a98afe118477793df034a3f043bf8277098a00ec4818685061613fc0ca90b5086106960708cd88337093466641719f0e11c47304143967a09d209fc19b1fa504ee5678a1d060e2b2a098c62f1ed217fc595412f8a3a265a091c54f0b11046e25184af141903162c9865f007e07744ab8858813729840918ad8812322ac1be4063885e43ec53590a3080607341db92fd0dbe04c45e38b60807f02440cc86630ae200fc8b180630136031408d855b06520c8c20c8e29033a438208dc03f117d03163318571007e4b7a04dc663007e18b2031c663007e026c0318429085e0c0c20093e48137198c9bc4063875e00fc331937500c500fe3318323012224240628239007e026c58f84550332198c07085710d26046c97e8301148e1bb487d8801256e250a08dc909047200fc04d86930cc601262178d70807f02440cc866301c215c4062803f0c0222cc1948323047a165416582eb186a21342d8832b0dee1aac0248b751385012607083f6807f198c19485710cc6269404880c5163e00fc2ca823d03320384191869315462dd41268d4707823d64119848d09520eac436403f847a085c22f845501c200fc009804907ee250c8788475075e046a062c09101c203144844049809211ec10f403f812203845898ac5007d046e089811a81232c14048411b89163c2c725807b1bc503f600b84bc8123198c1918571064e0ca411c80fd04ca02d42ca869308aa024418081a5033a06b40a3814302362f0c1ef8369052e1ab45d1812f0d720a02097c9bd1a8e17441f7411b8abe211c19a9287254e0622048c5710cc60ca411c8323064e1a4c36f86ed170e1ae40488847193620d2048c6630dbe1bb45c383670d721b9c07b832305e217ec31a8571065208e407e811b064e099405a85950d260384181860f16c604ec64283b90b42085c23f811d0122104459180b3243600bc1498aa30d06029c0978e7f0ffa3c2a097c1af025e05c463e8a87175227bc625813f041e058457641718e060e4432c881f103a1f1c403867700de2e7a097c3391406185c16440918a5e024208dc323064e099405a869301c246ec9be8a0b0806024695b809081fb15c40708663064611541948239023609dc193812f01fa0d9c548883c825f198c070889b23ba20f45c0841281fb4d3c07e411ba69e0c9c35c89c101fb012431582530bf6333a062c23d04e9026e06288b280eb13144298023079101c670081531cc101be2e6895a80cb0114483405d9bee3f3c75c401d8b3a01fa00dc01b01fa161c00e82150c9e) (ReplayFast.packedGroup 6 0xa2c0d3403b81620664057808310562124591830301e603e407e801b007210bc2088e59005e00ec26e848f090a05bc08e80be807703cc07c80fd01620664057808310562124591815f06820c0c2179351014e006c01c841100762fcc5f8870d0a4a1fb43a3923b15de16f45228f6c807710bc9a880a7003600e42088ff1184625fc3d2874b030e2c5c55e85bd055e3c02017c36d005d00c607980f901fa006c21780310a1e0db47ab854b0ab618c41bb8255078100c60cc80af016210bc0188ac11ae100c62ad854b01e600c44e3859d0a96006c01c814304aa0f0403f8efa8063154c07980f901fa02bc058801b007210bc018803b04ea0f5412885b70782264c52280be8077152c03240318a96019400d8b9d0aa600e413a85b1107d009601c83f68037006c01f8024805f026c7f89248804b009401783171dde00c4012802f062e006c01d8627096500ee09982bd0216395415786f48063009403f8025005e0c5c777402f804a10bc9a8801b08221884311861b005e171c0568031057a042c03f83388063006c30d8621005e02b437680250072020c182803125e205444398159028649e42124031860a1bb497f858b03f100be00d865b0036188c310870f004a00e421781890dee050c33886730cea109c017888b100100be8f48332804b16740128083260e10bc1d78d710057126c013c08303950096012802724fa2f6403b849d0b9a193c2178d5b025a13cc9a88411256e40f2013c01b0bf6009c2cd8c02804f006c012842b0dbe020c37388090bf61bb49838039004e090c1d7803103d600ac057826b04c2354c36180590b7100ae01c842f01064a342bf8cd91dde01d424b92b6804f009401d8b7a804b196c00dc04d004e00bc012830300560c5c03b80830036090a026c039004e2a34017864f004a00ac93e8411085e356c09684f3115a1fac3e0842b06060c5c03b849d01064c1c0f6825f149e0ee42e7889c804f10ac015802501060c5c1819307005e056403b80270072494c17f82fd009a0d9c4ed88d3129e0e2c165404d82324b32017c02523560c12013c025007200bc0138bd915920c12013c039005e10bc5a08039005e2a340cc802502660c0c041831715c2056417e8fbb203611649028027112d00be0128133060600e4041836700560c5c5ec8ae1260e05640178b452632119a017c02500562f64181831700ee020c983815915c20d9c099842f005e193c554402f96d60bf45d1805480570094181870f1b3a00942ce8304804b10ac0124027a4a63f4417b802f03d60a52012c08900be00e420880271f820094362894f04ea13741cd818f00561314281813302160b041858e4e80570f1c1e4854b1d9d00960138fc100be020c02880710e1e00944158645126649c499c80131626178a012c35706ce10447f88fc10072042c0e98025009a00aa038c05f00a2009c044808316be0d5c2088ff10216020c06d80710a060f1c1e4854b00261dc41864071807201c2028c357004e022402f80390106137491f8b4512661b74387818f01b63364801826b03ad009e01c808301422d7c07186531056022402f8411004e01440db83f71c9e282c72592490a060d3471581ce804f00e404180a116be022402f82db0ab2009c26e84eb085a0c2a013c3570072038c387805f085e10447f88a2b17d22b3c5ee87090b960584013872517de1fe492440db882205d47f88b2e814310bc044805f0072020c2088d350afe1374777807f05da37c405082db06ae1acc1358ff11d1a042c11381e11881028601c8eef0afe253c79790e9216a2cb4130810e811300e40418341011234d40448083068200e405080dd0afd028604484dd0142020c1a0930700be00e4116855901060d0401c857f01060d0498380b1015e2b0470940a181060d0402f803908220af4099810b1caa15fc72782a91fe203cc07c80b1050a023c1ab93b5129e23fc27140899f8200e402f80830682028485a80888143104491f894f0b5e13741ab83c71fe2140c085408981060d0402f841101121374050917d0056140c26282bd0266042c1608e4f0552023a015c42f0072020c2089013079237c413c91dd06ae39547f8815500550226041834100721b14038c0dd19b1017e21780db00be04846118089020a00e4217808316be038c557814d129e171c0e9865310560d042088e2b039e25cc0388a2715060abc7ee41cf88be020c07980f904d62ebc71e89b505b605660a383f4829b020c415803916be19140e9842f090e2dac5834105811200e42bf810524322dea082c089007215fc02f842f010603747978aaf21d237c4777842f02aa4d5a06ec26b16f5022602f812101b62674041809f01ba0d04044818e81bb10bc611842b078e0f2412d8eef266a2fc202fc0db0072017c72a91dd141615fc66c850308560f2202fc0db007210bc041882b16be191438781d301ba038c557810500be243c04f8e4b141606da02fc1d30e1e1a9c2438a0b23ba017a082c0390d8a271472c8a0b23ba21dc29640e386ce226206ec03901060d042178b2701ba0d9c11440dd885e037206dc039085e020c054809b06822d7c3878dbf06ce036c06ecbf118461c2c1578abd02ea103a06dc42f0266026c72540a98266395404dc09b1815022621592a880e325cc51d405783a611746ba405189ba0fda027c5d921d1)) (q (ReplayFast.packedGroup 6 0x7b432080110b7100ae3218645184a196c03c40258002191418f83050932005c07980f911fe02c400086ed0036020c06c90e9053621841b483c104c2012c6f78eed277a3a2a00bc0010c061bb400d8039269e005c064884105362004128858d0ae6159200bc001002e191432e802500530c1400d8039010605ea012c59d002f00e400b808316be0094000934f251a1bb4217841100522f646ad849d24fa193c015874506ae22dc046402b846a15cc17c8b0307ba354480d838b1ad22672014c039002e020c5af801b0351009600d803901060c5c0bd40178002180c00d865b103500463ec899c80170da41e08e588003002c01c8025036e0004217801b0a1e142c01c800b004a004422089f1002e4d3c04189731ae2165c457859d054203241288354804b006c005803908563f0413c8001085e080c13b839b1366143c00b86db090641142bc834f0cbe0f3a00bc0010016006c01c842f0232005c2158fc1040609e200bc001002e4eb421780390016006c008c50b026e43dc30a4001801600e441e80010ae60004005801b00721d1413b884100660d0c2cb801b085e1c5421583ce800300040058011004a00a4015802f00620c1401c8cd88063020c005928d14ed00be00d85550c561a1c051800b01064a34330831f005e30641808349101100be2c5820b1fda0972015c555003618ac06286308053009434380a300221554000801b085e00a4601825d0b023fb42c98714805300442c380390106004401280a30d0e00ac5af882b0aaa0004005934f251a00d460c830104ba0d2401491868057002c01c802b060a3362015c0010106002c946801b0072349417f81190416097419e807f02fd00a67e3826705c100960088555001600e413b827900360da40128ccd1ad2461c08f85ed0002020c94680290c5600ac18e820680571dc4009842b079500a68c38555010600a43b8801307960ea423640298682081a012c00108560f1a008c0010072002c9a7808324e6006c2b280110bfe3294343813504f10046000803900164d3c2b2808324e6006c0088ff70d0e09e41b48bc325ca046424240118002020c005801b007204cc008874505b22104012834113e60c2c10f40258016020c94682fd13e60b745f58a5b179e0c1c7774011826600e49a783b9010649cc00d842f0822004413c836917864b9450384670709004601c934f0aca04cc0419273003610bc12f817f004a47941e0827d1cb200447ab808f013613b4277899514510096099801b085e19e4126835125ca281c233838700510046099801b085e10440178e588003002c00d842f000200445ab86650e29004601c883c8003002c01c883d0022002c01c802504aa09dc0f5808324e60e649a78001078a461c2f6811f07e50006005855b0a960044601802504aa020c939839915ba0d5c01c82771ad2006c2178b570e2a194c10b80d90056175422f847f1aa212242058085000100ae01c821f090e00a600d842f240a119c0478c0d073a4524154924915ce0a7463640258072002c00d802506d209e2012c55b0a960044601801b085e16c412b91250dee167438a40118a96002c00d803911ee1dc40088369107a16dc13c4011802a00442ad854b0aa6020c0059273251a09541cc834f1c3e0b42005c01b085e03cc07c803106d2099401d854b0ab6157c33e835506ea215c028804d091e00940058029060a01fc77b4029801600ec2ad80f901e6006c217803106d209942a583550abe19f41ba885700a2013407e8411005201542ce802a80ab0ee424389f3070900a6005801b00620da413280f301f200ec2ad854b06aa157c33e837510ae01440268b9d0052197c5ab400b8016009600d803106d2099407980f90076156c2a583550abe19f41ba885700a202bc058884916460cfc5f38e35040a0404012405180360da421780830a16080c0b785470992016c9af403b8062099400d836901e603e407e842f010600ec285850f040605bc1c98b2302b21b6c264403b8062099400d83690072020c0268ff90076002c01283f7041e0b6a005c0830015009600d803106d203cc07c80fd015e02c442482371646333c4a58205007e121c4f9830b00490136041816f0726333459181590bd900ee07980f901fa00e47fc802914da34d40ab848713e6296a015c0f301f203f424389f303ea2b8415e810b05520092014c01b006209ac07980f901fa00ec316932517161544014802b074e215a01dc03907ee00e4536927f1a6a08940ab8272806303cc07c80fd003600e4217803100760134028850b1ff20fdc536803f1a6a055c467405180360f0407c80f300a205bc2028b2305d214d2026cefb007600fc05880831e5e017c07980f901fa00c47978199015e02c40418061145a0b2c2ce8964807700c407980f901fa00ec02680551e5e02c4041805f00c2016202fc2170456407c0694059803610bc2088a2d14c2295c533848d143a298c1548b09148607cc52a40559cb2006c01c80831bc23c0477681530919013601d80f301f203f400d8039085e104471d870d00a2142c7fc804d14d9014600d83c1010605bc92c84051a3a2c8c1308755048607dc571404d9c764d44285848f1ff2149469a83f70fd60dec3ef924925c609b201dc199015e02c400d8039085e020c1a0882b10922c8c01d83c102de142c7fc83f700fe) (ReplayFast.packedGroup 6 0x24a2025c4e7009500c60dd803080570d7401540f3974601fa072c41f0291032607991b2816b01f408140779f7600d202ac64300ed01462548058809b0154026402780a2009c059826b01c200fc1208239204203d2028c027016609ac132807100f608e42ce8051010602d419140518b3a08e4120803f06ce03840c8901b00a203f45d1817280a30d9c80d9021066e0ff45c08051068a001c0728ba7061e3f3c66d8e45019101461b3901b08de38ac028407b804e099403d8369047216742cd832301a61b8c05a407b804e09941b482390b3a0c8c34982c70106166c42a4027811a009c08a80b304d601047258de3007e038408993b100f63c2a08ac26b1cfd009e1358e7f00f209ac0598041007e378c9d88e4b01c234c409f87630e7e044c0aa82190252230c0848ee8800b00140134111800a04c2000c0011589043e00081ac80e700040394105800a0652081c001038904060008dea81ff001467340fd80022a6207cc0010761031e00080c681e700140bc40e3800217ca06ec001035d036e00282ca81b3001410840d7800a05b2069c0011545032e00086c8819300042ef40c580023082061c0011065030600086cc817f00044d040b380024df2058c00117910136000804c815f000445c40a9800a1892051c001182902860028982813700044b7408f80020ab2046c0011431022e00286908113001429e4085800a1902041c001135101f6000906280f300048e74077800a45e203ac00510d101c6000921a80cf00144314065800202ca031c001131d018600089d080bf00044e5405d8002277202dc0011399016600089d280a700044eb404f8002262a023c001134d00ee00089ba8073000450240258002280200fc001139d006e00089d8802f00044cc4011800210c2004c00113a9001642380018022020c10780110652004418f8017015e02c400281991092191400f80e10036020c0008b1504ea011c0048301004a04647368a9123d239646fc8fa511c1002600880e1000a005c58a82750002020c5f2831f015e0b9c004858700220c7c17380e1000a005c58a8275008e199402781990c8a02bc00f801b034e0a4417085590b2e22bc0ef867b024a123c1e94005802200fc002836900a6004418f800101064bf43fd8645004a4a7c02c40258002020c97e8017003e006c18082c510ae4d7c1d1830e800b014c000808325fa2f9401d8011063e191401c801f06ce001418081192036009409c8609090212ea012c011063e000404192fd00720014180811916d600ec070800100b200947158589135e250a029c01704ca007c00d8337061d013e01f80108073006c59c841f166e007e9f08011007e030a008c011003600e400f8017016202bc027803b04c2014c02d8bf3027a00ec797405b883e38ec9a38eec80a7004400d80530aba3882029c01100a6016c1048337105d013e00b804f0022016c00d859d14de02bc05883050412076c42489fd1c72107c0088b3080b7044400d404f802e007c01c80110036000402d8eef14f2017413a8f2f1f82228c027807e80bb02bc13282df00fd016e041800125fa00442ce800100a6032c3658d7080b3020c00083b680a70c3c00d402d9672107c59b401f803e004400d81110b3a1c3c008801b00020c14537864525e200b406581b50c26199c5ab8886803f004400d801f0152107c15e401f8072004400d80830002070418781151ae22cc43878623069a33ac6b5859d083e00ec00f805303ee2cda008c083000203fc0418001076e0044022803927c207640e680830002100c88990a30dbe16142b9806325fa040c5358bc710be030447d8a11089d0046008805901060734000900923aa005c0ed92fd14d6246484184910162078a02cc01700b200440ed81cd0036020c000911321461b7c370942d00fa02bc109810312a2217c04582f707820da40308a59082a298a02cc011039a020c0008be50e5e2362008d3e100b200445d6808314d608cc00d84af092500460088bad0002329c41b90a50dbe00b6978802c8023016c0008ca7064a016400d8083175a2ce40fd87270ace00442f08eee8023020c06c801080b7303402c801b0106105412181b880b3020c0fb402d8106000417d82ff028e045c0164055893e3034834919d1515014624f8001009a0acc606851f02d61284119404d87b2046c097898e809706f42bd818b06be0f6c68b404989f64b2a01dc001010609ac07f40358f2a2faa019cf69036500c605581ee805f06f41ac8382805719ac3084029815604b2013c1eb03da07fc06b4025801e077401282272761009670384711b85006e0008006802f020c00080fe802301747484001803610bc20880010022005c32d802514164d442418fbb181a023c1c386cf17d5009600080170cba19142ce8028802f012404180010dda006c36f8b8716be005c9838011004e0ebc24b401781060004376801b0dbe2e1c5af83170dce08745bd40118022005c07980f911fe02bc05880010c06020c01281d918ea08d41ef8d5300cd0096008802500560c5c5bd402b8036000430180111036009400b80f301f223fc07e86ed0dbe10bc041930704860f7c10284c710f5009600880010c06006c041881b16bd0046000865d00021bb400b80b101e603e447f802509c61b7c32185210c062e0c07e86e70072020c983802b04c2))) (q (q (ReplayFast.packedGroup 6 0x2640204033806600f435c86b504ea16dc06c4033811600cc35c86b504f100ce01e86ab0d721a1c28180328083032413c403d87f2027c2808010805b03847854001808a00f4313802f00020104194830d03562afa000c001007a00bc1198627011a00341ab8045005a0c4c01f830d008701a4056402d805a06041e8403d81660004046803d004e1c3c13888cb00e235d4333860300ad00f618b83291ddd004e022827480030004021803d0026016c04283171be239540aa808f018628740068d3d14c1016e042832880030384000401381c214143888085050e44d40008013054a0ca418b8d3480030004022cc75012a09ac039805b04de0114093832b0c3e19c406d404584de09ac022805b00e6019c0f6808900ca024c03c807f1e0e0c3c03a87b680ff01140328085002201d467e839f01e101e605380b304d60114130807300ce01e44908efb1c9602141198aaf02fa12c45318a432486013a03ad35900e9019e039807100ce01fc135804504c2016c13780a880cf01cc02d8261008a2ec40339218815307b4041875926b2138a039c073012b31d4130804500e208d47754073810601ca040c2b300b901ce1358efb00e609bc7858261008a09ac053808907ee02a40228065012a024c03c807318ea016c130826b016614a429383c1018a0d8412c83530eaa1b6c5b386e9010203fc5a7848281531374008850b012e0cdc68e8aeb0b7a01749218b9a812f309c2de8c2280e7011404480ec80b7016c039857904c20114135826f0166019403880a9017e021404b862f0bf617f406b843901e63bac0ff80fa81af1b0c3198082812f025c03940bf9baa0d841e040a980b609ac05980f91cb1016e022808901da02fc13780730af2098402283f70a1e141c532869f002201c403c80d700b6480c2ff8075015103b61378942817f09ac039804516263bbc8cd8bfd006608d4125859d0dda1804528407381fa09bc135826100e602fc076868b182103b6137826b04c201cc07e80bf0a1a0d6c77d40bf808a02cc362894f010a30340538071011201e45d8892112823bec7258b9114b60dcc085850101ba315405f87030176055c0a7836b036203b4573410b89ba303439e9243017d03f605993b100e7011413580b318ea07b407e80f91cb208d403940fd816609bc135826118ea253c04280fd053203e411881ff17b2395207dc0f9088d00ce48a8033010a4fd2076c1611889039e96e8f69043502e605c80ec805700bc0154029805201f2068c0411be102b60078df08117026405640898132019202dc5d10b7100ae0708088801b00340858232801b03ec1f4811d01162fac56780fb00b62fcc073839524821f0c40880d117e200345fb802b17ba045492c83570b7a158208ac0fb00b62fcc073839524821f044028717171d042e07d805b17e6039c1ca92410f921cdc20e80bd14ae34b42ce8b2e81cf03445f8808b17d6016c56781bb01f60fa45f98a57249204cc2518bed059a047400680ab17ee002c08d80c719990346045873917d500360458beb00b62b3c07d83e901c22fcc20e80bd023a02ac27c8501050e0c841ab8bdd14ae492409980e706de0584708800d004e042a045c08b09ba016c56781bb01f60fa45f985cb083a047427f850317e223d45fb408b80b62b3c0dd80fb07d203845f9841d023a02ac08a811917ee13f48b085bd01a2046c5c78f9d1c7e2f74046807900e249640cd90c7230e0934045807b04d63f9c131927111ad0456567805b015603ec1f4811d01c22fcc20e80bd17e2004438488bd09e63e745c781fd057e16f41dc808d17ee0b8c17680da81f72fa407d8115081a2d545f68a57022e13fc2518bea822b2fcc02d8bf1022a2e3c45e8ace822b2b3c5f9811517e6016c5fb80d1023d03ee1198be90242103407d41218e3e2fc208bc05b159e02ac08b811d17e6108c5f78165085210345f58133249238bc5f68071086a115c7354117823a016c5f98bf7159e45840688116823f2cec5ee411d80b62fcc5f780e117d224c43e187c10fc22044402811d023e2fdc37e85bd0e4622442f48bdd06ae031c13c411f80b62fbc5f98be912621f2439b87c30fc21d1c1dd80e1159e06ec055811e823b016c5f78bf317d224c43e487370f861f843de87470776038421180a7023a2fdc56781bb023f139c0b18031030e2bfc046808306ae038a08ec5bd09ca0f9a08dc0bd0bcd04663398119074208ca08cca57021a4e2208bcbdd16762e3a08acbf10e12016c042835706ce14ac5ee40e38cea48a41268167012a032613a80ad808a0192052c02f01131c3c04486bc810b00bc0708a88805f02b4017859d011a021405240ad8c36188c064861b0c4202b435a86b90c4616c412581428183013c2808a5f0062427495140ad8d3e1f62042c623026500be01786230c3618843878ad300c22fac071835706b22f7c042807501c22fe460680c10d861374056828718121cc40184085921e1bdc50f8255010902b6605806100ea02b41878b91181a40fc45640e38c462fac56980e318163034060869881c7188c060862315a60454604850100c202ac5aa80e2822b188c569816309722fac0308c0d217e1e943a591910c462c02017c6230cea19cc569806117be2fac60680c10e1600bc3d2874b16020d640b09190805f2b4c0178bde82273a7c02940f5863a) (ReplayFast.packedGroup 6 0x941ac805e804f030c013800c804b0d9c0124029818e303a013ca631662007401384ad1819009e0148233003a038401381d3173230ac5a4838d15b5009e00e8c1d09be009c2228b4902023c1a013c02904660074070808d01064bac5a480271fe100a6258801c804f0d5c99d8025818e004a00ec11301c20094089800d00a6071c611870b004e0e0c3d2801d001e038456c88ab09ba02946ad4027803a0d5c01380851ab5009e08980e1004b025c7854005800a07fc52e8f06803b0074611800f00a60034089870b02d200945ca802706d6064c0cb80bd17fe436419b8b3b044607c41228be117aa2abc19d402780a602ac56c402580a6308c011c0df001900766118053166e0ac40078f07075e014c611800f166e00340b487a50e6a1e8c4038453172a071c38582b10046007447788f301c2298418f806b02ba1c7489687730ebe02e401b81a3016e029c5ff80e902560424410806c8047115400eca61003a010c6f8805314c201ac2ce8b36803b00346b8802306460072011cc2300a64dec896806517fd007611984a91ae2014c611800d02d21e748088113003a008c5ea889519f640dc5ca402380a6308c089800f001a05a43d188070f4a1f1c3d0878f22ea01bc0f882171846014c5ca876d21b249045ff401d80a62cdc71b806b01a100561ab8084801f108c00782330822005403080c30002506c02e800d09ba13fc00b80dd0162002405785bd000e19a40258c3f0076023403385d901e90056061804f015e10342518058801f108c00780590952013a007c0450185001e13e808300020384003842300820172003c001000e02c413e808301c20104006800101de299a003c00d0002173400380bb1cd243bc2de80ab15bd001e027805d038616f411740038b7a00b2000c007004614a43d98023002a0094000860f005e1ae40078e588003009c00a80251caa0074011800701c200043888fbb0cce000c54e802301c214040008071050610ec22b4027803a0054011800701c2140429480010e221b9c37680f71f762e4c491809d00e22a72012c01d004614040008711007e3eec01286ed0cba306c3278322804b008c2808007003a00fc00a80e10e22009c35f866f075e0a8a00ec0070046038400a8001004a00a426e832300660d5c013864f003900ce01280070046038400a800100520ca411c8323007e251472c89e114b6041c62a4029810a1974013c02716d600f454e4025802a000472a8ae1006a00bc4764015802a00a401980070852000404d9249007200948c18645006900e604d924915c20092019c029002a001c1d7802309ba0004307802f0d7215c40078111003900a600a802300523eec761802f0d72003c1724029800200a407c93b0805300bc8da4015807e0c0c00383af0852000404d8c5f0046140429484110e22037407c9249067241a42e385cd050a00547dd8bf8802b481460d8b931246101c066801500a9003e1198001016a001c21480230a02003c72a812d1b8e060c006831514bd003e00080b501ba001c214802301c2104462f80f924921c0c0e886f5001e00940968dc7062a0304071849c804b009462f400f801e00960218df120d2055452c402381c2008c38886070d8a02140008bfa8027004c13c402381c200ac012802304720ca2011c02b004a001c0138711085200040998303064614cc0ce8023168a1af491f83010cea09a44f084670099008e55881510d260c04376883d078e3f041e580e71faa008c49e4025806600e40008711005200bc3ae859d004a0f0a014c033007200043888063005200945704029807200a4034ccfb17b1018e01c802902a223a45ec4039800e10a405280010072192c25a4029814a001c21480290002018c5ec803880c7029400384290052192c03188370969018e38886bd0cde00040528ab101b500a6388938f0e2200a417e81510d7a19c4337918301b6001c214864b062e12d2014cb450c8a00a4000800708520c5c01ccf691a6a400c0d240298c8a07c40008007082207fc01c80b501ba2b8424e927d0176043c2e6883b0efa1cd401480ea807307fc0418eee806704cc000c00d02ca00cc01780011b8e01f405e802924fa03842828007082243bc1ab9133001d0006019803f00661c4407081ab02ca187c0178505000e12d469a81a50ce649c44998fc1000220243288c0f01a63bba019c0e10a0a1c4435e866f0ff206ac0bb40258d7a2bc4233400f825a3594007401d95c2303406e8025093e16cc21182b30121003e1ac8a54800f1c4429b819f19b604cc31480e1000e00cc038800f010a009c132875d0cce33ac14d84570c8a007403b8eee801f1c44070800f19b618a4003803300e204cc1db858500723eec0b88457008b1034057403995c201cc35f89bf0ce2166c7fc8346806704cc019803915c24f7c194823d00d100e62ce808d1be500ce153824702e211c41f08e0c800f11ac07080331ff611ac34f80330d7200bc66d8711001e0384022800701ee00fc4ae8275128233b407940258072018c254802480e7303401380b515c2108c79d40699ff61a1c13b40679692108c0514065872a0dfa02dc081185501062de8f0a80670104281802f1ed21aac35c84cd00661a7c35a800f236603dc300805b155a153c9a4405b8132048c1db40418d0e1ae435a804104f1015e34380868083)) (q (ReplayFast.packedGroup 5 0x2102008c003001a013c0e1801b001e000402e801701620512002c04f0466000c002800100ba005c27d84e900c200240868050800b003400180010162005c119804f00fa0014191800d002e000c000805d00321e943cd84af00c20144001800100ba04347e681a100110016001800100ba00643d2874b095e018405681550952061402c810d0011000e011801500060184013800f003a03840088017000a02140e9835700120504006401180060042011c0030046004602e800d002e00440124023810602340118303002a000c03080e100fa074c08280570b26166417680a0804b000c02e8027003a005c0df805f0cd60d7407240238006009c007801d001a008c02e838d002d008e0068003004e003c00e80e1004a005c02f835901963fc2008c003004e003c00e8469071a023404180c70606303c05140058466000c00e84b1009d000e00e8027001e00340018083000a00440148023017617340e48709117a0f8c14693c303e203c41818068805313cc56140238b9a231c1b24011804e000c00e8005046612c400880ab2486290a008c0030106009c007801d039244fc5614005802200140068027003a038404281d306ae0fb42e440118006003400e80270022502c45e8b9a802300440148023004d00a60018083001a009c007801d11ba2e6a008c005000600740138ac315be287409d815b094e075456a8b99112500160018083003a072400a802717221734002888d1821001600a8b21001a0054013801d010a0d5c569802d0b91000e00184dd004e003c070800d05660014783802f0022035419b821f09ba005400e80e104ca1b140148e32800b001400184dd005600be2268002805b13cc00e4005801a009c1598027001e003400e823309620c5c69e8a1c8007038400e8027001a17241ab90330fee1e9c0018005002600340138ab505de236a002c003003a009c81987f70f4e00342e4816906ae021418b40038006009c007801d001a0acc7278303000900a6313861f10b9000e001801d004e40cc3fb87a71596038400682b30b921bcc1ab80131795000e00e8027001e003415985c91c9e0c1c18480290006009a014c357046602145334015803a00542568a1c802b0074014801d09de00544258026802b00740df8027001e13bca0487f70f4e038400a800d071a3fbc3d48169005a016a014c4ad009d005618184ab046600742778027001a005401480850e1e00bc1ab86670b9219140514015804e007401d8d1f0b9200545cd4029801a00740df8027001e13bca0487f70f4e117c01485c9095a0802014c133001a0c0c02e809b014643e400580290119004e1268012805b) (q (ReplayFast.packedGroup 4 0x2c001800102d21dec17782b8800f00240058005000e08cc00784430025003e3d28735002e000c000800500120acc0078adf00620042009c00b0466000c2548014800f000c00080e1001200641ab83c1000e004c3c840198f4a1cd400280090566003c001800100322b7c455803109ba2d54602401980061c4c3d18807000a0024159800f038e005c2de88c102962b4426e8b28802f002468f80048013002c0028003000230ac56d835f00121e943a587bf015613f48c886d30092057c0b18be3181a307433f84ff021a136460b83b9095208cca0d841107c90026001800118562b6c1af8701001600140e3877b05e60e040468083046600245a4401595aa1034568400b800600040058a668023033c602400b94c6001468f8a1c80130c7414f400580060034027801b000a011c188808d0022070c007800100ba03842de88a91e9210a400f40058022000c002800d009e070c00d800f0002017407085bd002e02c427e90eb0296005401d800b0012208c27f881501463d3200ac0030106006c000805d0b7a003402781c30cd2224461f882d01460084111801e8017000c00280830022000407c81330206002c05180c7127d00461818003001a000402e8017031a1e7c40880b10022020c04680e1003613f444885110012017c92c888500f6) (ReplayFast.packedGroup 0 0xd000e002438580050566)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31582 : (runProg 6 (evenMask 217) (s31582,get4 s31582 0) p31582).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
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
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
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
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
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
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 36] [30] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6247 := (m.poolC false [18, 27] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 40] [30] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  intro h26 h34 h38 h44 h76 h78 h86 h88 h90 h96 h98 h100 h102 h108 h116 h120
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31582 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3817,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z949,Z4883,Z949,Z949⟩,⟨Z2016,(R (R (R Z5563 u26 26) u90 90) u120 120),Z2016,Z2016⟩,⟨(R u113 Z2947 113),(R (R Z6841 u34 34) u98 98),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u100 Z183 100),(R Z4104 u76 76),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1132,(R (R Z5007 u76 76) u96 96),Z1132,Z1132⟩,⟨(R Z2185 u108 108),(R Z5748 u96 96),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3175,(R Z7206 u88 88),Z3175,Z3175⟩⟩,⟨⟨(R Z403 u88 88),(R Z4428 u96 96),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1393,(R Z5173 u78 78),Z1393,Z1393⟩,⟨Z2377,(R (R Z6062 u34 34) u98 98),Z2377,Z2377⟩,⟨(R u63 Z3268 63),(R Z7520 u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z692,(R Z4724 u120 120),Z692,Z692⟩,⟨Z1629,(R Z5307 u120 120),Z1629,Z1629⟩,⟨(R u116 (R u113 Z2621 113) 116),(R (R Z6541 u34 34) u98 98),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3547,(R (R Z7748 u34 34) u98 98),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3864,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z976,(R (R (R Z4910 u76 76) u78 78) u96 96),Z976,Z976⟩,⟨(R u38 Z2045 38),(R (R Z5580 u26 26) u90 90),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z3002,(R Z6955 u88 88),Z3002,Z3002⟩⟩,⟨⟨(R u65 Z238 65),(R Z4164 u78 78),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1187,(R Z5041 u76 76),Z1187,Z1187⟩,⟨(R u44 Z2245 44),Z5828,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3210,(R (R Z7255 u34 34) u98 98),Z3210,Z3210⟩⟩,⟨⟨Z459,Z4508,Z459,Z459⟩,⟨(R (R Z1442 u90 90) u96 96),Z5210,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6194 u34 34) u98 98),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3325,(R (R Z7588 u34 34) u98 98),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z745 79),(R Z4761 u78 78),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u100 Z1797 100),(R Z5457 u96 96),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2700,(R (R Z6568 u34 34) u98 98),Z2700,Z2700⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3980 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u116 Z1016 116),(R Z4936 u76 76),(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨Z2110,(R Z5655 u96 96),Z2110,Z2110⟩,⟨(R u127 Z3049 127),Z7041,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4326 u96 96),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1259 u26 26),(R Z5072 u78 78),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2318,Z5848,Z2318,Z2318⟩,⟨Z3226,(R (R Z7355 u34 34) u98 98),Z3226,Z3226⟩⟩,⟨⟨(R u15 Z531 15),(R Z4638 u120 120),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1480,Z5240,Z1480,Z1480⟩,⟨(R u49 Z2515 49),(R Z6358 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3420,(R (R Z7650 u34 34) u98 98),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z763 15),Z4807,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1912,Z5497,Z1912,Z1912⟩,⟨(R u86 Z2788 86),Z6737,(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4040 u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u86 Z1108 86),(R (R (R Z4975 u26 26) u76 76) u90 90),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u44 Z2137 44),(R Z5727 u96 96),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z3110,(R (R Z7130 u34 34) u98 98),Z3110,Z3110⟩⟩,⟨⟨Z369,(R (R (R Z4380 u26 26) u90 90) u96 96),Z369,Z369⟩,⟨Z1364,(R (R Z5116 u78 78) u96 96),Z1364,Z1364⟩,⟨Z2352,(R Z5869 u120 120),Z2352,Z2352⟩,⟨(R u127 Z3250 127),(R (R Z7449 u34 34) u98 98),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4684 u120 120),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z5289 u120 120),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u113 Z2537 113),(R (R Z6455 u34 34) u98 98),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3493,Z7699,Z3493,Z3493⟩⟩,⟨⟨Z864,(R Z4838 u96 96),Z864,Z864⟩,⟨(R u38 Z1940 38),(R (R Z5528 u26 26) u90 90),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2875,(R Z6795 u88 88),Z2875,Z2875⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3830,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z960,Z4890,Z960,Z960⟩,⟨Z2025,(R (R Z5567 u26 26) u90 90),Z2025,Z2025⟩,⟨(R u113 Z2956 113),Z6884,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4112 u76 76) u120 120),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1142,(R (R Z5011 u76 76) u96 96),Z1142,Z1142⟩,⟨Z2189,(R Z5752 u96 96),Z2189,Z2189⟩,⟨Z3194,(R (R Z7217 u34 34) u98 98),Z3194,Z3194⟩⟩,⟨⟨(R u1 Z414 1),Z4456,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1401,(R Z5177 u78 78),Z1401,Z1401⟩,⟨(R Z2397 u78 78),Z6094,(R Z2397 u78 78),(R Z2397 u78 78)⟩,⟨(R u63 Z3272 63),(R (R (R Z7527 u34 34) u88 88) u98 98),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z696,(R Z4736 u76 76),Z696,Z696⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5311 u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2632 113),(R (R Z6545 u34 34) u98 98),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3560,(R (R Z7755 u34 34) u98 98),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3874,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z984,(R (R Z4920 u76 76) u78 78),Z984,Z984⟩,⟨(R u100 Z2061 100),(R (R (R Z5584 u26 26) u90 90) u120 120),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z3012,Z6985,Z3012,Z3012⟩⟩,⟨⟨Z249,(R Z4176 u78 78),Z249,Z249⟩,⟨Z1191,(R Z5045 u76 76),Z1191,Z1191⟩,⟨(R u44 Z2252 44),(R Z5832 u120 120),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3214,(R Z7309 u88 88),Z3214,Z3214⟩⟩,⟨⟨(R Z483 u26 26),(R Z4538 u96 96),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R Z5219 u120 120),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨Z2495,(R Z6238 u88 88),Z2495,Z2495⟩,⟨Z3355,(R (R Z7593 u34 34) u98 98),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z749 79),(R Z4773 u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1808,(R Z5462 u96 96),Z1808,Z1808⟩,⟨(R u113 Z2731 113),Z6639,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3620⟩⟩,⟨⟨⟨(R Z87 u98 98),(R (R Z3996 u26 26) u90 90),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R Z1046 u22 22),(R Z4959 u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2116,(R (R Z5660 u96 96) u120 120),Z2116,Z2116⟩,⟨(R u127 Z3057 127),(R Z7084 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z334 79),Z4344,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1277,(R Z5095 u78 78),Z1277,Z1277⟩,⟨Z2328,Z5853,Z2328,Z2328⟩,⟨(R u63 Z3232 63),(R (R Z7361 u34 34) u98 98),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4648,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1491,(R Z5247 u96 96),Z1491,Z1491⟩,⟨(R u113 Z2525 113),(R Z6371 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3455,Z7671,Z3455,Z3455⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4813 u26 26) u90 90),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1919 u102 102),(R Z5506 u120 120),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z2811 63),(R Z6750 u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3688⟩⟩,⟨⟨⟨Z141,(R Z4064 u76 76),Z141,Z141⟩,⟨(R u86 Z1112 86),(R (R Z4980 u76 76) u96 96),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2143,(R Z5731 u96 96),Z2143,Z2143⟩,⟨(R u63 Z3127 63),(R (R Z7136 u34 34) u98 98),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z376,(R (R Z4400 u26 26) u90 90),Z376,Z376⟩,⟨Z1370,(R (R Z5144 u78 78) u96 96),Z1370,Z1370⟩,⟨Z2358,(R Z5975 u88 88),Z2358,Z2358⟩,⟨(R u127 Z3254 127),(R (R (R Z7491 u34 34) u88 88) u98 98),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4694,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),Z5293,(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,⟨(R u49 Z2546 49),Z6490,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3500,Z7716,Z3500,Z3500⟩⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R Z4854 u96 96),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z1977,(R (R (R Z5534 u26 26) u90 90) u96 96),Z1977,Z1977⟩,⟨Z2883,Z6806,Z2883,Z2883⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3847,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z966,Z4894,Z966,Z966⟩,⟨Z2030,(R (R Z5571 u26 26) u90 90),Z2030,Z2030⟩,⟨Z2977,Z6897,Z2977,Z2977⟩⟩,⟨⟨(R u1 Z213 1),(R Z4122 u78 78),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1168,(R Z5032 u76 76),Z1168,Z1168⟩,⟨(R u44 Z2198 44),(R Z5820 u120 120),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3198,Z7236,Z3198,Z3198⟩⟩,⟨⟨(R u65 Z437 65),Z4468,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1411,(R Z5183 u78 78),Z1411,Z1411⟩,⟨Z2401,(R (R Z6131 u34 34) u98 98),Z2401,Z2401⟩,⟨(R u127 Z3293 127),(R Z7550 u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4745 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5424 u26 26) u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u116 (R u100 Z2681 100) 116),(R (R Z6554 u34 34) u98 98),(R u116 (R u100 Z2681 100) 116),(R u116 (R u100 Z2681 100) 116)⟩,⟨Z3578,(R (R Z7765 u34 34) u98 98),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3880,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z998,(R (R Z4926 u76 76) u96 96),Z998,Z998⟩,⟨(R (R Z2080 u102 102) u120 120),(R Z5601 u96 96),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R Z3016 u90 90),(R (R Z6995 u34 34) u98 98),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u86 Z285 86),(R Z4188 u78 78),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1201,(R (R Z5054 u76 76) u120 120),Z1201,Z1201⟩,⟨(R u44 Z2261 44),Z5837,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3218,Z7321,Z3218,Z3218⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z4548 u96 96),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1454,(R (R Z5227 u26 26) u90 90),Z1454,Z1454⟩,⟨(R Z2502 u108 108),(R (R Z6256 u34 34) u98 98),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3392,Z7636,Z3392,Z3392⟩⟩,⟨⟨(R u79 Z754 79),Z4779,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u100 Z1851 100),Z5487,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u113 Z2739 113),Z6713,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4020,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u86 Z1053 86),(R Z4964 u76 76),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2125,Z5689,Z2125,Z2125⟩,⟨Z3068,(R (R Z7097 u34 34) u98 98),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z343 79),Z4356,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1285 u90 90),(R (R (R Z5107 u26 26) u78 78) u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2339,Z5858,Z2339,Z2339⟩,⟨(R u63 Z3238 63),Z7412,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z573,Z4660,Z573,Z573⟩,⟨Z1496,(R Z5263 u96 96),Z1496,Z1496⟩,⟨(R u113 Z2529 113),(R Z6394 u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3462,(R (R Z7689 u34 34) u98 98),Z3462,Z3462⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4819 u26 26) u90 90),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z1926 38),(R (R Z5515 u26 26) u90 90),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u127 Z2846 127),Z6757,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3703⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4076 u76 76),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u86 Z1122 86),(R Z4986 u76 76),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u44 Z2152 44),(R (R Z5735 u96 96) u120 120),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u127 Z3152 127),(R (R Z7178 u34 34) u98 98),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z380,(R (R Z4406 u26 26) u90 90),Z380,Z380⟩,⟨Z1377,(R Z5165 u78 78),Z1377,Z1377⟩,⟨(R u38 Z2362 38),(R (R Z5992 u34 34) u98 98),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3259 127),(R Z7504 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z669 u78 78),Z4704,(R Z669 u78 78),(R Z669 u78 78)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5297,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u116 (R u113 Z2569 113) 116),Z6526,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3517,(R (R Z7734 u34 34) u98 98),Z3517,Z3517⟩⟩,⟨⟨Z917,(R Z4858 u96 96),Z917,Z917⟩,⟨Z1998,(R (R (R Z5538 u26 26) u90 90) u96 96),Z1998,Z1998⟩,⟨(R u49 Z2920 49),(R (R Z6819 u34 34) u98 98),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3860,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z971,(R Z4901 u120 120),Z971,Z971⟩,⟨Z2038,(R (R Z5576 u26 26) u90 90),Z2038,Z2038⟩,⟨(R Z2991 u26 26),(R Z6947 u88 88),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4142 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1177 u88 88),(R Z5036 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2238 u108 108),Z5824,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3202,(R (R Z7249 u34 34) u98 98),Z3202,Z3202⟩⟩,⟨⟨(R u65 Z447 65),Z4492,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1415 u26 26),(R (R Z5190 u78 78) u120 120),(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6179 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3318,(R Z7566 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R Z4754 u26 26) u78 78) u90 90),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1788 u36 36),(R (R Z5429 u26 26) u90 90),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u116 Z2688 116),(R (R Z6563 u34 34) u98 98),(R u116 Z2688 116),(R u116 Z2688 116)⟩,⟨Z3602,Z7806,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3884,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u116 Z1005 116),(R Z4932 u76 76),(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨Z2104,Z5627,Z2104,Z2104⟩,⟨(R u63 Z3025 63),Z7001,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z305 15),Z4238,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1235,(R Z5067 u78 78),Z1235,Z1235⟩,⟨Z2295,Z5841,Z2295,Z2295⟩,⟨Z3222,Z7341,Z3222,Z3222⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),Z4628,(R (R (R Z511 u76 76) u78 78) u90 90),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨Z1470,(R (R (R Z5232 u26 26) u90 90) u120 120),Z1470,Z1470⟩,⟨(R u49 Z2509 49),Z6323,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3412,(R (R Z7644 u34 34) u98 98),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z759 15),Z4783,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1871,Z5492,Z1871,Z1871⟩,⟨Z2750,Z6720,Z2750,Z2750⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4032,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1063,(R (R (R Z4971 u26 26) u76 76) u90 90),Z1063,Z1063⟩,⟨Z2133,(R Z5695 u120 120),Z2133,Z2133⟩,⟨(R Z3093 u52 52),(R (R Z7118 u34 34) u98 98),(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨Z353,Z4368,Z353,Z353⟩,⟨Z1343,(R (R (R Z5111 u26 26) u78 78) u90 90),Z1343,Z1343⟩,⟨Z2345,Z5862,Z2345,Z2345⟩,⟨(R u63 Z3244 63),(R (R Z7434 u34 34) u98 98),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z582,Z4676,Z582,Z582⟩,⟨Z1503,(R Z5267 u96 96),Z1503,Z1503⟩,⟨(R u113 Z2533 113),(R (R Z6412 u34 34) u98 98),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3467,(R (R Z7695 u34 34) u98 98),Z3467,Z3467⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R (R Z4823 u26 26) u90 90) u120 120),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u38 Z1933 38),(R (R Z5519 u26 26) u90 90),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u127 Z2852 127),(R (R Z6769 u34 34) u98 98),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3726⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z4092 u76 76),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R (R u86 Z1126 86) u88 88),(R Z5001 u76 76),(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2172,(R Z5739 u96 96),Z2172,Z2172⟩,⟨(R u127 Z3163 127),(R Z7202 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z394,(R (R Z4414 u26 26) u90 90),Z394,Z394⟩,⟨Z1388,(R (R Z5169 u78 78) u120 120),Z1388,Z1388⟩,⟨(R u38 Z2366 38),Z6042,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3264,(R Z7511 u88 88),Z3264,Z3264⟩⟩,⟨⟨Z688,Z4714,Z688,Z688⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5302,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2576 113),(R (R Z6536 u34 34) u98 98),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3525,(R (R Z7742 u34 34) u98 98),Z3525,Z3525⟩⟩,⟨⟨Z938,Z4879,Z938,Z938⟩,⟨Z2006,(R (R Z5559 u26 26) u90 90),Z2006,Z2006⟩,⟨(R u49 Z2932 49),(R (R Z6829 u34 34) u98 98),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3823,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z950,(R Z4886 u120 120),Z950,Z950⟩,⟨Z2019,(R (R Z5564 u26 26) u90 90),Z2019,Z2019⟩,⟨(R u113 Z2952 113),(R (R Z6844 u34 34) u98 98),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u100 Z186 100),(R Z4106 u76 76),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1135,(R (R Z5008 u76 76) u96 96),Z1135,Z1135⟩,⟨(R (R Z2186 u98 98) u108 108),(R Z5749 u96 96),(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨Z3177,(R Z7208 u88 88),Z3177,Z3177⟩⟩,⟨⟨(R Z404 u88 88),Z4438,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1394,(R Z5174 u78 78),Z1394,Z1394⟩,⟨Z2380,(R (R Z6063 u34 34) u98 98),Z2380,Z2380⟩,⟨(R u63 Z3269 63),(R Z7521 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z693,Z4732,Z693,Z693⟩,⟨Z1630,Z5308,Z1630,Z1630⟩,⟨(R u116 (R u113 Z2622 113) 116),(R (R Z6542 u34 34) u98 98),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3553,(R (R Z7750 u34 34) u98 98),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3866,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z978,(R (R Z4914 u76 76) u78 78),Z978,Z978⟩,⟨(R u38 Z2046 38),(R (R (R Z5581 u26 26) u90 90) u120 120),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z3003,(R (R Z6972 u34 34) u98 98),Z3003,Z3003⟩⟩,⟨⟨(R u65 Z239 65),(R Z4168 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1188,(R Z5042 u76 76),Z1188,Z1188⟩,⟨(R u44 Z2246 44),(R Z5829 u120 120),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3211,(R (R Z7256 u34 34) u98 98),Z3211,Z3211⟩⟩,⟨⟨Z472,Z4512,Z472,Z472⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R Z5211 u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨Z2454,(R (R Z6195 u34 34) u98 98),Z2454,Z2454⟩,⟨Z3327,(R (R Z7589 u34 34) u98 98),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z746 79),(R Z4762 u78 78),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u100 Z1798 100),(R Z5458 u96 96),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u49 Z2707 49),Z6574,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3992,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1017 u88 88),(R (R (R Z4952 u26 26) u76 76) u90 90),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2112,(R Z5656 u96 96),Z2112,Z2112⟩,⟨(R u127 Z3050 127),(R (R Z7043 u34 34) u98 98),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4327 u96 96),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1260 u26 26),(R (R (R Z5088 u26 26) u78 78) u90 90),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2319,Z5849,Z2319,Z2319⟩,⟨Z3227,(R (R Z7356 u34 34) u98 98),Z3227,Z3227⟩⟩,⟨⟨(R u79 Z550 79),(R Z4640 u120 120),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1482,(R Z5244 u120 120),Z1482,Z1482⟩,⟨(R u49 Z2518 49),(R (R (R Z6362 u34 34) u88 88) u98 98),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3434,(R (R Z7651 u34 34) u98 98),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z764 15),Z4809,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1913,Z5499,Z1913,Z1913⟩,⟨(R u86 Z2797 86),(R (R Z6738 u34 34) u98 98),(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4044,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u86 Z1109 86),(R (R (R (R Z4976 u26 26) u76 76) u90 90) u120 120),(R u86 Z1109 86),(R u86 Z1109 86)⟩,⟨(R u44 Z2139 44),(R Z5728 u96 96),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u116 Z3112 116),(R (R Z7131 u34 34) u98 98),(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨Z370,(R (R Z4392 u26 26) u90 90),Z370,Z370⟩,⟨Z1366,(R Z5131 u78 78),Z1366,Z1366⟩,⟨(R u38 Z2353 38),(R Z5872 u120 120),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3251 127),Z7470,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4686,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1525 u22 22) u26 26),Z5290,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u113 Z2538 113),(R (R Z6456 u34 34) u98 98),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3495,Z7706,Z3495,Z3495⟩⟩,⟨⟨(R (R Z885 u22 22) u26 26),Z4842,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R u38 Z1944 38),(R (R (R Z5529 u26 26) u90 90) u120 120),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R Z2880 u52 52),(R (R (R Z6796 u34 34) u88 88) u98 98),(R Z2880 u52 52),(R Z2880 u52 52)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3831,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z961,(R Z4891 u120 120),Z961,Z961⟩,⟨Z2027,(R (R Z5568 u26 26) u90 90),Z2027,Z2027⟩,⟨(R u113 Z2958 113),(R Z6887 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4114 u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1153,(R Z5029 u76 76),Z1153,Z1153⟩,⟨(R u44 Z2191 44),Z5817,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3195,Z7227,Z3195,Z3195⟩⟩,⟨⟨(R u1 Z415 1),(R Z4458 u120 120),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1402,(R Z5178 u78 78),Z1402,Z1402⟩,⟨(R (R Z2398 u78 78) u102 102),Z6098,(R (R Z2398 u78 78) u102 102),(R (R Z2398 u78 78) u102 102)⟩,⟨(R u63 Z3273 63),(R (R (R Z7529 u34 34) u88 88) u98 98),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z697,(R (R (R Z4737 u26 26) u76 76) u90 90),Z697,Z697⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5418 u26 26) u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2633 113),(R (R Z6546 u34 34) u98 98),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3561,(R (R Z7757 u34 34) u98 98),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3875,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z987,(R Z4922 u76 76),Z987,Z987⟩,⟨(R u100 Z2063 100),(R (R (R Z5585 u26 26) u90 90) u120 120),(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R Z3013 u90 90),(R (R Z6992 u34 34) u98 98),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u38 Z262 38),(R (R Z4178 u78 78) u120 120),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1192,(R Z5047 u76 76),Z1192,Z1192⟩,⟨(R u44 Z2254 44),Z5833,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3215,(R (R (R Z7310 u34 34) u88 88) u98 98),Z3215,Z3215⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z4542 u96 96) u120 120),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1447,(R (R Z5222 u26 26) u90 90),Z1447,Z1447⟩,⟨Z2496,Z6246,Z2496,Z2496⟩,⟨Z3357,(R (R Z7596 u34 34) u98 98),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z750 79),Z4776,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1809,Z5481,Z1809,Z1809⟩,⟨(R u113 Z2732 113),Z6647,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3642⟩⟩,⟨⟨⟨Z88,Z4000,Z88,Z88⟩,⟨(R Z1048 u22 22),(R Z4960 u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2119,(R Z5661 u96 96),Z2119,Z2119⟩,⟨(R u127 Z3061 127),(R (R (R Z7085 u34 34) u88 88) u98 98),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4348,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1280,(R (R (R Z5102 u26 26) u78 78) u90 90),Z1280,Z1280⟩,⟨Z2329,(R Z5854 u120 120),Z2329,Z2329⟩,⟨(R u63 Z3234 63),(R Z7400 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4652,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1492,Z5254,Z1492,Z1492⟩,⟨(R u113 Z2526 113),(R Z6374 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3456,Z7672,Z3456,Z3456⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4814 u26 26) u90 90),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1920 u102 102),(R (R Z5509 u26 26) u90 90),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z2814 63),Z6752,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3690⟩⟩,⟨⟨⟨Z158,(R (R (R Z4066 u26 26) u76 76) u90 90),Z158,Z158⟩,⟨(R u86 Z1119 86),(R Z4983 u76 76),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2146,(R Z5732 u96 96),Z2146,Z2146⟩,⟨(R u63 Z3128 63),Z7152,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z377,(R (R Z4402 u26 26) u90 90),Z377,Z377⟩,⟨Z1371,(R (R (R Z5145 u78 78) u96 96) u120 120),Z1371,Z1371⟩,⟨(R u38 Z2359 38),Z5984,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3256 127),(R Z7494 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4696,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1553,Z5294,Z1553,Z1553⟩,⟨(R u49 Z2548 49),(R (R Z6494 u34 34) u98 98),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3501,Z7717,Z3501,Z3501⟩⟩,⟨⟨(R u86 Z902 86),(R Z4855 u96 96),(R u86 Z902 86),(R u86 Z902 86)⟩,⟨Z1978,(R (R (R Z5535 u26 26) u90 90) u96 96),Z1978,Z1978⟩,⟨(R Z2884 u52 52),(R (R Z6808 u34 34) u98 98),(R Z2884 u52 52),(R Z2884 u52 52)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3849,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z967,(R Z4898 u120 120),Z967,Z967⟩,⟨(R u38 Z2032 38),(R (R Z5572 u26 26) u90 90),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R Z2987 u26 26),(R (R Z6907 u34 34) u98 98),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R Z4134 u26 26) u78 78) u90 90),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1171,(R (R Z5033 u76 76) u120 120),Z1171,Z1171⟩,⟨Z2229,Z5821,Z2229,Z2229⟩,⟨Z3199,(R (R Z7238 u34 34) u98 98),Z3199,Z3199⟩⟩,⟨⟨(R u65 Z440 65),(R Z4470 u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1412,(R Z5186 u78 78),Z1412,Z1412⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6132 u34 34) u98 98),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3296 127),(R Z7551 u88 88),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4747 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5426 u26 26) u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u116 Z2682 116),(R (R Z6555 u34 34) u98 98),(R u116 Z2682 116),(R u116 Z2682 116)⟩,⟨Z3585,(R (R Z7768 u34 34) u98 98),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3881,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z999,(R Z4929 u76 76),Z999,Z999⟩,⟨Z2083,(R Z5603 u96 96),Z2083,Z2083⟩,⟨(R Z3017 u90 90),(R (R Z6997 u34 34) u98 98),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4194,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1202,(R (R (R Z5059 u26 26) u78 78) u90 90),Z1202,Z1202⟩,⟨(R u44 (R Z2263 u36 36) 44),Z5838,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨Z3219,(R (R Z7322 u34 34) u98 98),Z3219,Z3219⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),Z4622,(R (R (R Z508 u76 76) u78 78) u90 90),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨Z1464,(R (R Z5228 u26 26) u90 90),Z1464,Z1464⟩,⟨(R Z2503 u108 108),(R Z6295 u88 88),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3395,Z7639,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z755 79),Z4780,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u116 (R u100 Z1854 100) 116),Z5488,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u113 Z2743 113),Z6714,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4022,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u86 Z1057 86),(R (R (R Z4966 u26 26) u76 76) u90 90),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2128,(R Z5690 u120 120),Z2128,Z2128⟩,⟨Z3071,Z7107,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z344 79),(R Z4360 u120 120),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1286 u90 90),(R (R (R Z5108 u26 26) u78 78) u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2342,Z5859,Z2342,Z2342⟩,⟨(R u63 Z3239 63),(R (R Z7413 u34 34) u98 98),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z579,(R Z4664 u120 120),Z579,Z579⟩,⟨Z1497,(R Z5264 u96 96),Z1497,Z1497⟩,⟨(R u113 Z2530 113),(R Z6398 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3463,(R (R Z7690 u34 34) u98 98),Z3463,Z3463⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4820 u26 26) u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1927 38),(R (R Z5516 u26 26) u90 90),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u127 Z2847 127),Z6760,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3704⟩⟩,⟨⟨⟨(R Z166 u36 36),(R (R Z4078 u76 76) u96 96),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R (R u86 Z1123 86) u88 88),(R Z4987 u76 76),(R (R u86 Z1123 86) u88 88),(R (R u86 Z1123 86) u88 88)⟩,⟨Z2155,(R Z5736 u96 96),Z2155,Z2155⟩,⟨(R u127 Z3153 127),Z7181,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z383,(R (R Z4407 u26 26) u90 90),Z383,Z383⟩,⟨Z1381,(R Z5166 u78 78),Z1381,Z1381⟩,⟨(R u38 Z2363 38),Z6003,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3260 127),(R Z7505 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z679,Z4708,Z679,Z679⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5298,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u116 (R u113 Z2571 113) 116),Z6530,(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩,⟨Z3519,(R (R Z7735 u34 34) u98 98),Z3519,Z3519⟩⟩,⟨⟨Z922,Z4876,Z922,Z922⟩,⟨Z2001,(R (R (R (R Z5539 u26 26) u90 90) u96 96) u120 120),Z2001,Z2001⟩,⟨(R u49 Z2921 49),Z6822,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3861,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z972,(R (R Z4904 u76 76) u78 78),Z972,Z972⟩,⟨Z2039,(R (R Z5577 u26 26) u90 90),Z2039,Z2039⟩,⟨Z2992,(R Z6948 u88 88),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4146 u78 78) u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1179 u88 88),(R Z5038 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2240 u108 108),(R Z5825 u120 120),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3203,(R (R Z7250 u34 34) u98 98),Z3203,Z3203⟩⟩,⟨⟨(R u65 Z449 65),Z4498,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1420 u26 26),(R Z5192 u78 78),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6182,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3320,(R (R Z7568 u34 34) u98 98),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z742 79),(R Z4756 u78 78),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1789 u36 36),(R (R Z5430 u26 26) u90 90),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u116 (R u100 Z2689 100) 116),(R (R Z6564 u34 34) u98 98),(R u116 (R u100 Z2689 100) 116),(R u116 (R u100 Z2689 100) 116)⟩,⟨Z3613,Z7819,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3885,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u116 Z1006 116),(R Z4933 u76 76),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z2105,Z5630,Z2105,Z2105⟩,⟨(R u63 Z3036 63),Z7010,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4242 u120 120),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1247,(R Z5068 u78 78),Z1247,Z1247⟩,⟨Z2303,Z5842,Z2303,Z2303⟩,⟨Z3223,(R (R Z7343 u34 34) u98 98),Z3223,Z3223⟩⟩,⟨⟨Z512,Z4630,Z512,Z512⟩,⟨Z1471,(R (R Z5233 u26 26) u90 90),Z1471,Z1471⟩,⟨(R u49 Z2510 49),Z6342,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3413,(R (R Z7645 u34 34) u98 98),Z3413,Z3413⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4799 u26 26) u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u38 Z1873 38),Z5493,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2753,(R (R Z6721 u34 34) u98 98),Z2753,Z2753⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4034,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1065,(R (R (R Z4972 u26 26) u76 76) u90 90),Z1065,Z1065⟩,⟨Z2134,(R Z5705 u120 120),Z2134,Z2134⟩,⟨(R u116 Z3099 116),Z7121,(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨Z359,(R (R Z4370 u26 26) u90 90),Z359,Z359⟩,⟨Z1355,(R (R (R (R Z5112 u26 26) u78 78) u90 90) u120 120),Z1355,Z1355⟩,⟨Z2347,(R Z5863 u120 120),Z2347,Z2347⟩,⟨(R u63 Z3247 63),(R (R Z7444 u34 34) u98 98),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u44 Z585 44),Z4678,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1504,Z5285,Z1504,Z1504⟩,⟨(R u113 Z2534 113),Z6422,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3488,(R (R Z7696 u34 34) u98 98),Z3488,Z3488⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4824 u26 26) u90 90),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z1934 38),(R (R Z5520 u26 26) u90 90),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R Z2855 u120 120),Z6772,(R Z2855 u120 120),(R Z2855 u120 120)⟩,Z3729⟩⟩,⟨⟨⟨(R u100 Z177 100),(R Z4096 u76 76),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R (R u86 Z1128 86) u88 88),(R (R Z5004 u76 76) u96 96),(R (R u86 Z1128 86) u88 88),(R (R u86 Z1128 86) u88 88)⟩,⟨Z2181,(R (R Z5740 u96 96) u120 120),Z2181,Z2181⟩,⟨(R u127 Z3164 127),(R Z7203 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4416 u26 26) u90 90),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1389,(R Z5170 u78 78),Z1389,Z1389⟩,⟨Z2367,(R Z6046 u88 88),Z2367,Z2367⟩,⟨(R u63 Z3265 63),(R (R (R Z7512 u34 34) u88 88) u98 98),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z689,Z4716,Z689,Z689⟩,⟨Z1617,Z5303,Z1617,Z1617⟩,⟨(R u49 Z2607 49),(R (R Z6538 u34 34) u98 98),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3536,(R (R Z7744 u34 34) u98 98),Z3536,Z3536⟩⟩,⟨⟨Z939,(R Z4880 u120 120),Z939,Z939⟩,⟨Z2007,(R (R Z5560 u26 26) u90 90),Z2007,Z2007⟩,⟨(R u113 Z2940 113),Z6832,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3826,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z951,Z4887,Z951,Z951⟩,⟨Z2022,(R (R Z5565 u26 26) u90 90),Z2022,Z2022⟩,⟨(R u113 Z2953 113),(R (R Z6846 u34 34) u98 98),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z188 u76 76),(R Z4108 u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1136,(R (R (R Z5009 u76 76) u96 96) u120 120),Z1136,Z1136⟩,⟨(R Z2187 u98 98),(R (R Z5750 u96 96) u120 120),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3184,(R Z7209 u88 88),Z3184,Z3184⟩⟩,⟨⟨(R Z405 u88 88),Z4444,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1399,(R (R Z5175 u78 78) u120 120),Z1399,Z1399⟩,⟨Z2386,(R (R Z6064 u34 34) u98 98),Z2386,Z2386⟩,⟨(R u63 Z3270 63),(R (R (R Z7523 u34 34) u88 88) u98 98),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z694,(R (R Z4733 u76 76) u78 78),Z694,Z694⟩,⟨Z1631,Z5309,Z1631,Z1631⟩,⟨(R u116 (R u113 Z2623 113) 116),(R (R Z6543 u34 34) u98 98),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3555,(R (R Z7752 u34 34) u98 98),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3868,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z981,(R (R Z4915 u76 76) u78 78),Z981,Z981⟩,⟨Z2050,(R (R Z5582 u26 26) u90 90),Z2050,Z2050⟩,⟨Z3005,Z6975,Z3005,Z3005⟩⟩,⟨⟨Z244,(R Z4172 u78 78),Z244,Z244⟩,⟨Z1189,(R Z5043 u76 76),Z1189,Z1189⟩,⟨(R u44 Z2248 44),Z5830,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3212,(R Z7293 u88 88),Z3212,Z3212⟩⟩,⟨⟨Z481,(R Z4522 u96 96),Z481,Z481⟩,⟨(R (R Z1444 u76 76) u90 90),Z5215,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2478,(R (R Z6196 u34 34) u98 98),Z2478,Z2478⟩,⟨Z3351,(R (R Z7590 u34 34) u98 98),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z747 79),Z4769,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u100 Z1799 100),(R Z5460 u96 96),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2719 49),Z6603,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3993 u26 26) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1023,(R (R Z4955 u76 76) u96 96),Z1023,Z1023⟩,⟨Z2113,(R Z5658 u96 96),Z2113,Z2113⟩,⟨(R u127 Z3051 127),(R (R Z7058 u34 34) u98 98),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4328 u96 96),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1273,(R Z5090 u78 78),Z1273,Z1273⟩,⟨Z2326,(R Z5850 u120 120),Z2326,Z2326⟩,⟨Z3228,(R (R Z7358 u34 34) u98 98),Z3228,Z3228⟩⟩,⟨⟨(R u79 Z551 79),Z4644,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1483,Z5245,Z1483,Z1483⟩,⟨(R u49 Z2522 49),(R (R (R Z6363 u34 34) u88 88) u98 98),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3451,Z7660,Z3451,Z3451⟩⟩,⟨⟨(R u15 Z765 15),(R Z4810 u120 120),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1917,(R Z5503 u120 120),Z1917,Z1917⟩,⟨(R (R Z2800 u102 102) u120 120),Z6744,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4048,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u86 Z1110 86),(R (R (R Z4977 u26 26) u76 76) u90 90),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u44 Z2140 44),(R (R Z5729 u96 96) u120 120),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u116 Z3115 116),(R (R Z7133 u34 34) u98 98),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨Z372,(R (R Z4394 u26 26) u90 90),Z372,Z372⟩,⟨Z1367,(R (R Z5140 u78 78) u96 96),Z1367,Z1367⟩,⟨(R u38 Z2356 38),(R (R Z5915 u34 34) u98 98),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3252 127),(R Z7489 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4688,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1526 u22 22) u26 26),Z5291,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u113 Z2540 113),Z6486,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3496,Z7708,Z3496,Z3496⟩⟩,⟨⟨(R (R Z886 u22 22) u26 26),(R Z4852 u96 96),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R u38 (R Z1946 u34 34) 38),(R (R Z5530 u26 26) u90 90),(R u38 (R Z1946 u34 34) 38),(R u38 (R Z1946 u34 34) 38)⟩,⟨(R Z2881 u52 52),(R Z6799 u88 88),(R Z2881 u52 52),(R Z2881 u52 52)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3832,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z964,Z4892,Z964,Z964⟩,⟨Z2028,(R (R (R Z5569 u26 26) u90 90) u120 120),Z2028,Z2028⟩,⟨Z2961,(R (R Z6891 u34 34) u98 98),Z2961,Z2961⟩⟩,⟨⟨(R u1 Z206 1),(R Z4116 u76 76),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1154,(R Z5030 u76 76),Z1154,Z1154⟩,⟨(R u44 Z2193 44),Z5818,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3196,(R (R Z7228 u34 34) u98 98),Z3196,Z3196⟩⟩,⟨⟨(R u1 Z426 1),(R Z4460 u120 120),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1403,(R Z5179 u78 78),Z1403,Z1403⟩,⟨(R (R Z2399 u78 78) u102 102),Z6124,(R (R Z2399 u78 78) u102 102),(R (R Z2399 u78 78) u102 102)⟩,⟨(R u63 Z3274 63),(R (R (R Z7530 u34 34) u88 88) u98 98),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4740 u76 76) u96 96),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5419 u26 26) u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2635 113),(R (R Z6547 u34 34) u98 98),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3572,(R (R Z7758 u34 34) u98 98),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3878,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z995 u52 52),(R (R (R Z4923 u26 26) u76 76) u90 90),(R Z995 u52 52),(R Z995 u52 52)⟩,⟨Z2065,(R (R Z5586 u26 26) u90 90),Z2065,Z2065⟩,⟨(R Z3014 u90 90),(R (R Z6993 u34 34) u98 98),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4180 u78 78) u120 120),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1199,(R (R Z5051 u76 76) u120 120),Z1199,Z1199⟩,⟨(R u44 Z2255 44),(R Z5835 u120 120),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3216,(R Z7313 u88 88),Z3216,Z3216⟩⟩,⟨⟨(R Z485 u26 26),(R (R Z4544 u96 96) u120 120),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1452,(R (R Z5223 u26 26) u90 90),Z1452,Z1452⟩,⟨Z2500,Z6247,Z2500,Z2500⟩,⟨Z3359,Z7614,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z751 79),Z4777,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1817,(R Z5485 u120 120),Z1817,Z1817⟩,⟨(R u113 Z2733 113),Z6667,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4008 u96 96),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u86 Z1051 86),(R Z4962 u76 76),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2121,Z5681,Z2121,Z2121⟩,⟨(R u127 Z3062 127),(R Z7088 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4352,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1282 u90 90),(R (R (R Z5103 u26 26) u78 78) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2330,Z5856,Z2330,Z2330⟩,⟨(R u63 Z3235 63),(R (R (R Z7401 u34 34) u88 88) u98 98),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z562 u76 76),Z4656,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1494,(R Z5261 u96 96),Z1494,Z1494⟩,⟨(R u113 Z2527 113),(R Z6375 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3458,Z7683,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z793 79),(R (R (R Z4815 u26 26) u90 90) u96 96),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1922 u102 102),(R (R (R Z5510 u26 26) u90 90) u96 96),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2815 63),Z6753,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3697⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R (R Z4068 u26 26) u76 76) u90 90),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u86 Z1120 86),(R Z4984 u76 76),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨(R u44 Z2148 44),(R Z5733 u96 96),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u63 Z3140 63),(R Z7174 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z378,(R (R Z4404 u26 26) u90 90),Z378,Z378⟩,⟨Z1375,(R (R Z5146 u78 78) u96 96),Z1375,Z1375⟩,⟨Z2360,(R (R Z5990 u34 34) u98 98),Z2360,Z2360⟩,⟨(R u127 Z3257 127),(R Z7501 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4698 u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5295 u120 120),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2550 49),(R (R Z6495 u34 34) u98 98),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3505,Z7728,Z3505,Z3505⟩⟩,⟨⟨(R u86 Z903 86),(R (R Z4856 u96 96) u120 120),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1989,(R (R (R Z5536 u26 26) u90 90) u96 96),Z1989,Z1989⟩,⟨(R Z2885 u52 52),Z6816,(R Z2885 u52 52),(R Z2885 u52 52)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3854,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z969,Z4899,Z969,Z969⟩,⟨(R u38 Z2033 38),(R (R Z5573 u26 26) u90 90),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R Z2989 u26 26),(R (R Z6922 u34 34) u98 98),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4138 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1174,(R Z5034 u76 76),Z1174,Z1174⟩,⟨(R Z2236 u108 108),Z5822,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3200,Z7241,Z3200,Z3200⟩⟩,⟨⟨(R u65 Z441 65),Z4482,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1413,(R (R Z5187 u78 78) u120 120),Z1413,Z1413⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6174,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R (R Z3316 u96 96) u120 120),(R Z7562 u88 88),(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4748 u76 76) u120 120),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1765,(R (R Z5427 u26 26) u90 90),Z1765,Z1765⟩,⟨(R u116 (R u100 Z2683 100) 116),(R (R Z6556 u34 34) u98 98),(R u116 (R u100 Z2683 100) 116),(R u116 (R u100 Z2683 100) 116)⟩,⟨Z3589,Z7774,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3882,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u116 Z1000 116),(R Z4930 u76 76),(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨Z2084,(R Z5606 u96 96),Z2084,Z2084⟩,⟨Z3018,(R (R Z6999 u34 34) u98 98),Z3018,Z3018⟩⟩,⟨⟨Z300,(R (R Z4198 u26 26) u90 90),Z300,Z300⟩,⟨(R Z1203 u22 22),(R (R Z5062 u78 78) u96 96),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R u44 (R Z2264 u36 36) 44),Z5839,(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨Z3220,Z7332,Z3220,Z3220⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4624,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1465,(R (R Z5229 u26 26) u90 90),Z1465,Z1465⟩,⟨Z2504,(R (R Z6310 u34 34) u98 98),Z2504,Z2504⟩,⟨Z3397,Z7641,Z3397,Z3397⟩⟩,⟨⟨(R u79 Z757 79),(R Z4781 u120 120),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u116 (R u100 Z1863 100) 116),Z5490,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R u113 Z2744 113),Z6718,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4024,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u86 Z1058 86),(R (R (R Z4967 u26 26) u76 76) u90 90),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2130,Z5691,Z2130,Z2130⟩,⟨(R u44 Z3087 44),(R (R Z7108 u34 34) u98 98),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u79 Z346 79),Z4362,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1287,(R (R (R Z5109 u26 26) u78 78) u90 90),Z1287,Z1287⟩,⟨Z2343,(R Z5860 u120 120),Z2343,Z2343⟩,⟨(R u63 Z3241 63),Z7423,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u44 Z580 44),Z4668,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1499,(R (R Z5265 u96 96) u120 120),Z1499,Z1499⟩,⟨(R u113 Z2531 113),(R (R Z6410 u34 34) u98 98),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3464,(R (R Z7691 u34 34) u98 98),Z3464,Z3464⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4821 u26 26) u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1928 38),(R (R Z5517 u26 26) u90 90),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u127 Z2849 127),(R Z6765 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3706⟩⟩,⟨⟨⟨(R Z167 u36 36),(R (R Z4080 u76 76) u96 96),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R (R u86 Z1124 86) u88 88),(R Z4989 u76 76),(R (R u86 Z1124 86) u88 88),(R (R u86 Z1124 86) u88 88)⟩,⟨Z2168,(R Z5737 u96 96),Z2168,Z2168⟩,⟨(R u127 Z3154 127),Z7184,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z390,(R (R Z4408 u26 26) u90 90),Z390,Z390⟩,⟨Z1382,(R Z5167 u78 78),Z1382,Z1382⟩,⟨Z2364,Z6031,Z2364,Z2364⟩,⟨(R u127 Z3261 127),(R Z7506 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z681,(R Z4710 u120 120),Z681,Z681⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5299,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2572 113),(R (R Z6534 u34 34) u98 98),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3521,(R (R Z7739 u34 34) u98 98),Z3521,Z3521⟩⟩,⟨⟨Z934,Z4877,Z934,Z934⟩,⟨Z2002,(R (R (R Z5540 u26 26) u90 90) u96 96),Z2002,Z2002⟩,⟨(R u49 Z2927 49),Z6823,(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3862,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z973,(R (R (R (R Z4907 u26 26) u76 76) u78 78) u90 90),Z973,Z973⟩,⟨Z2040,(R (R (R Z5578 u26 26) u90 90) u120 120),Z2040,Z2040⟩,⟨Z2994,(R (R (R Z6949 u34 34) u88 88) u98 98),Z2994,Z2994⟩⟩,⟨⟨(R u65 Z233 65),(R Z4158 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1180 u88 88),(R (R Z5039 u76 76) u120 120),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2241,Z5826,Z2241,Z2241⟩,⟨Z3208,(R (R Z7251 u34 34) u98 98),Z3208,Z3208⟩⟩,⟨⟨(R u65 Z450 65),Z4500,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1429,(R (R Z5208 u26 26) u90 90),Z1429,Z1429⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6186,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3323,Z7571,Z3323,Z3323⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4757 u78 78) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1791,Z5431,Z1791,Z1791⟩,⟨(R u116 (R u100 Z2693 100) 116),(R (R Z6566 u34 34) u98 98),(R u116 (R u100 Z2693 100) 116),(R u116 (R u100 Z2693 100) 116)⟩,⟨Z3614,Z7828,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3886,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u116 Z1011 116),(R (R Z4934 u76 76) u120 120),(R u116 Z1011 116),(R u116 Z1011 116)⟩,⟨Z2107,Z5634,Z2107,Z2107⟩,⟨(R u63 Z3037 63),Z7014,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4314 u26 26) u90 90),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1248,(R Z5069 u78 78),Z1248,Z1248⟩,⟨Z2304,Z5843,Z2304,Z2304⟩,⟨Z3224,Z7346,Z3224,Z3224⟩⟩,⟨⟨(R u15 Z518 15),Z4634,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1478,(R (R Z5234 u26 26) u90 90),Z1478,Z1478⟩,⟨(R u49 Z2511 49),Z6346,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3417,(R (R Z7646 u34 34) u98 98),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z761 15),(R Z4802 u96 96),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1897,Z5495,Z1897,Z1897⟩,⟨(R u38 Z2767 38),Z6731,(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4036,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1075,(R (R (R Z4973 u26 26) u76 76) u90 90),Z1075,Z1075⟩,⟨Z2135,(R Z5725 u96 96),Z2135,Z2135⟩,⟨(R u116 Z3106 116),(R (R Z7128 u34 34) u98 98),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z365,(R (R Z4374 u26 26) u90 90),Z365,Z365⟩,⟨Z1356,(R (R (R Z5113 u26 26) u78 78) u90 90),Z1356,Z1356⟩,⟨Z2348,Z5864,Z2348,Z2348⟩,⟨(R u127 Z3248 127),(R (R Z7445 u34 34) u98 98),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z586,Z4680,Z586,Z586⟩,⟨Z1510,Z5287,Z1510,Z1510⟩,⟨(R u113 Z2535 113),Z6423,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3489,Z7697,Z3489,Z3489⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4825 u26 26) u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z1938 38),(R (R (R Z5521 u26 26) u90 90) u96 96),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨Z2863,Z6775,Z2863,Z2863⟩,Z3730⟩⟩,⟨⟨⟨Z179,(R Z4098 u76 76),Z179,Z179⟩,⟨Z1129,(R (R Z5005 u76 76) u96 96),Z1129,Z1129⟩,⟨(R (R Z2183 u98 98) u108 108),(R Z5741 u96 96),(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨(R u127 Z3165 127),(R Z7204 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z401,(R (R Z4420 u26 26) u90 90),Z401,Z401⟩,⟨Z1390,(R Z5171 u78 78),Z1390,Z1390⟩,⟨(R u38 Z2368 38),Z6054,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3266 63),(R Z7515 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z690,Z4720,Z690,Z690⟩,⟨Z1627,(R Z5304 u120 120),Z1627,Z1627⟩,⟨(R u49 Z2609 49),(R (R Z6539 u34 34) u98 98),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3542,(R (R Z7746 u34 34) u98 98),Z3542,Z3542⟩⟩,⟨⟨Z940,Z4881,Z940,Z940⟩,⟨Z2009,(R (R Z5561 u26 26) u90 90),Z2009,Z2009⟩,⟨(R u113 Z2943 113),Z6835,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3829,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z952,Z4889,Z952,Z952⟩,⟨Z2024,(R (R Z5566 u26 26) u90 90),Z2024,Z2024⟩,⟨(R u113 Z2955 113),(R (R Z6847 u34 34) u98 98),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z194,(R (R Z4110 u76 76) u120 120),Z194,Z194⟩,⟨Z1141,(R (R Z5010 u76 76) u96 96),Z1141,Z1141⟩,⟨(R (R Z2188 u98 98) u108 108),(R (R Z5751 u96 96) u120 120),(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨Z3188,(R Z7211 u88 88),Z3188,Z3188⟩⟩,⟨⟨Z406,Z4454,Z406,Z406⟩,⟨Z1400,(R Z5176 u78 78),Z1400,Z1400⟩,⟨(R (R Z2396 u78 78) u102 102),Z6069,(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨(R u63 Z3271 63),(R (R (R Z7524 u34 34) u88 88) u98 98),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z695,(R Z4734 u76 76),Z695,Z695⟩,⟨Z1659,(R Z5310 u120 120),Z1659,Z1659⟩,⟨(R u116 (R u113 Z2624 113) 116),(R (R Z6544 u34 34) u98 98),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3557,(R (R Z7753 u34 34) u98 98),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3873,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z982,(R (R Z4917 u76 76) u78 78),Z982,Z982⟩,⟨(R Z2055 u36 36),(R (R Z5583 u26 26) u90 90),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z3008,(R (R Z6982 u34 34) u98 98),Z3008,Z3008⟩⟩,⟨⟨Z247,(R Z4174 u78 78),Z247,Z247⟩,⟨Z1190,(R (R Z5044 u76 76) u120 120),Z1190,Z1190⟩,⟨(R u44 Z2249 44),Z5831,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3213,(R Z7308 u88 88),Z3213,Z3213⟩⟩,⟨⟨(R Z482 u26 26),(R Z4530 u96 96),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R (R Z1445 u76 76) u96 96),Z5218,(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨Z2494,Z6207,Z2494,Z2494⟩,⟨Z3352,(R (R Z7591 u34 34) u98 98),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4770 u26 26) u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u100 Z1800 100),(R (R Z5461 u96 96) u120 120),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2727 113),Z6630,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3994 u26 26) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1045 u22 22),(R Z4958 u76 76),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2115,(R Z5659 u96 96),Z2115,Z2115⟩,⟨(R u127 Z3056 127),(R Z7083 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4340,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1274,(R Z5094 u78 78),Z1274,Z1274⟩,⟨Z2327,(R Z5851 u120 120),Z2327,Z2327⟩,⟨Z3229,(R (R Z7360 u34 34) u98 98),Z3229,Z3229⟩⟩,⟨⟨(R u79 Z555 79),Z4646,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1490,Z5246,Z1490,Z1490⟩,⟨(R u49 Z2524 49),(R (R (R Z6364 u34 34) u88 88) u98 98),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3452,Z7669,Z3452,Z3452⟩⟩,⟨⟨(R u15 Z766 15),Z4811,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1918 u102 102),Z5504,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2806,Z6748,Z2806,Z2806⟩,Z3686⟩⟩,⟨⟨⟨Z139,(R (R Z4052 u76 76) u78 78),Z139,Z139⟩,⟨(R u86 Z1111 86),(R (R (R Z4978 u26 26) u76 76) u90 90),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2142,(R Z5730 u96 96),Z2142,Z2142⟩,⟨(R Z3120 u108 108),(R (R Z7135 u34 34) u98 98),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z375,(R (R Z4396 u26 26) u90 90),Z375,Z375⟩,⟨Z1369,(R (R Z5141 u78 78) u96 96),Z1369,Z1369⟩,⟨(R u38 Z2357 38),Z5960,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3253 127),(R Z7490 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4692,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u86 Z1535 86),Z5292,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2541,Z6487,Z2541,Z2541⟩,⟨Z3498,Z7714,Z3498,Z3498⟩⟩,⟨⟨(R Z887 u22 22),(R Z4853 u96 96),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u38 Z1948 38),(R (R Z5531 u26 26) u90 90),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R Z2882 u52 52),(R Z6802 u88 88),(R Z2882 u52 52),(R Z2882 u52 52)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3842,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z965,Z4893,Z965,Z965⟩,⟨Z2029,(R (R Z5570 u26 26) u90 90),Z2029,Z2029⟩,⟨Z2965,Z6893,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z211 1),(R Z4120 u76 76),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1167,(R Z5031 u76 76),Z1167,Z1167⟩,⟨(R u44 Z2197 44),Z5819,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3197,Z7231,Z3197,Z3197⟩⟩,⟨⟨(R u65 Z434 65),Z4464,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1404,(R (R Z5180 u78 78) u120 120),Z1404,Z1404⟩,⟨(R (R Z2400 u78 78) u102 102),(R (R Z6130 u34 34) u98 98),(R (R Z2400 u78 78) u102 102),(R (R Z2400 u78 78) u102 102)⟩,⟨(R u127 Z3291 127),(R Z7539 u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4744 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5420 u26 26) u90 90) u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2636 113),(R (R Z6548 u34 34) u98 98),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3575,(R (R Z7764 u34 34) u98 98),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z35,Z3879,Z35,Z35⟩,⟨(R Z996 u52 52),(R Z4924 u76 76),(R Z996 u52 52),(R Z996 u52 52)⟩,⟨(R u100 Z2074 100),(R Z5600 u96 96),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R Z3015 u90 90),(R (R Z6994 u34 34) u98 98),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u86 Z276 86),(R Z4184 u78 78),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1200,(R Z5052 u76 76),Z1200,Z1200⟩,⟨(R u44 Z2258 44),(R Z5836 u120 120),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3217,(R Z7316 u88 88),Z3217,Z3217⟩⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),(R Z4546 u96 96),(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨Z1453,(R (R (R Z5224 u26 26) u90 90) u96 96),Z1453,Z1453⟩,⟨(R Z2501 u108 108),(R (R Z6255 u34 34) u98 98),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3378,(R (R Z7633 u34 34) u98 98),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z752 79),Z4778,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u116 (R u100 Z1850 100) 116),Z5486,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R u113 Z2738 113),Z6695,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4018,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u86 Z1052 86),(R (R Z4963 u76 76) u120 120),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2122,Z5683,Z2122,Z2122⟩,⟨(R u127 Z3063 127),(R Z7091 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4354,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1283 u90 90),(R (R (R (R Z5104 u26 26) u78 78) u90 90) u96 96),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2338,(R Z5857 u120 120),Z2338,Z2338⟩,⟨(R u63 Z3237 63),(R Z7404 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u44 Z569 44),Z4658,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1495,(R Z5262 u96 96),Z1495,Z1495⟩,⟨(R u113 Z2528 113),(R Z6387 u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3460,(R (R Z7688 u34 34) u98 98),Z3460,Z3460⟩⟩,⟨⟨(R (R (R Z810 u76 76) u78 78) u96 96),(R (R Z4818 u26 26) u90 90),(R (R (R Z810 u76 76) u78 78) u96 96),(R (R (R Z810 u76 76) u78 78) u96 96)⟩,⟨Z1923,(R (R Z5514 u26 26) u90 90),Z1923,Z1923⟩,⟨(R u63 Z2826 63),(R (R Z6754 u34 34) u98 98),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3699⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4072 u76 76),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u86 Z1121 86),(R Z4985 u76 76),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u44 Z2149 44),(R Z5734 u96 96),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u127 Z3151 127),Z7176,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z379,(R (R Z4405 u26 26) u90 90),Z379,Z379⟩,⟨Z1376,(R (R Z5147 u78 78) u96 96),Z1376,Z1376⟩,⟨Z2361,(R (R Z5991 u34 34) u98 98),Z2361,Z2361⟩,⟨(R u127 Z3258 127),(R (R (R Z7502 u34 34) u88 88) u98 98),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4700 u120 120),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5296,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u116 (R u113 Z2568 113) 116),Z6507,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3510,(R (R Z7733 u34 34) u98 98),Z3510,Z3510⟩⟩,⟨⟨(R Z914 u90 90),(R Z4857 u96 96),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1990,(R (R (R Z5537 u26 26) u90 90) u96 96),Z1990,Z1990⟩,⟨Z2912,Z6818,Z2912,Z2912⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3858,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z970,Z4900,Z970,Z970⟩,⟨(R u38 Z2034 38),(R (R (R Z5574 u26 26) u90 90) u120 120),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R Z2990 u26 26),(R (R Z6936 u34 34) u98 98),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4140 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1176 u88 88),(R Z5035 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2237 u108 108),Z5823,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3201,(R (R Z7248 u34 34) u98 98),Z3201,Z3201⟩⟩,⟨⟨(R u65 Z446 65),Z4488,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1414,(R Z5189 u78 78),Z1414,Z1414⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6178 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3317,(R Z7563 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z735 15),(R Z4749 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1787 u36 36),(R (R (R Z5428 u26 26) u90 90) u120 120),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u116 (R u100 Z2687 100) 116),(R (R Z6562 u34 34) u98 98),(R u116 (R u100 Z2687 100) 116),(R u116 (R u100 Z2687 100) 116)⟩,⟨Z3595,Z7799,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3883,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1004,(R Z4931 u76 76),Z1004,Z1004⟩,⟨Z2096,(R Z5607 u96 96),Z2096,Z2096⟩,⟨(R u63 Z3024 63),(R (R Z7000 u34 34) u98 98),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4210 u96 96),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1204 u22 22),(R Z5066 u78 78),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨(R u44 (R Z2266 u36 36) 44),(R Z5840 u120 120),(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨Z3221,Z7336,Z3221,Z3221⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4626,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1468,(R (R Z5231 u26 26) u90 90),Z1468,Z1468⟩,⟨(R Z2505 u108 108),(R (R Z6311 u34 34) u98 98),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3399,(R (R Z7643 u34 34) u98 98),Z3399,Z3399⟩⟩,⟨⟨Z758,Z4782,Z758,Z758⟩,⟨(R (R u100 (R Z1866 u98 98) 100) u108 108),(R Z5491 u120 120),(R (R u100 (R Z1866 u98 98) 100) u108 108),(R (R u100 (R Z1866 u98 98) 100) u108 108)⟩,⟨(R u113 Z2745 113),Z6719,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4028,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u86 Z1059 86),(R (R (R (R Z4968 u26 26) u76 76) u90 90) u96 96),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2131,Z5692,Z2131,Z2131⟩,⟨(R u44 Z3090 44),Z7111,(R u44 Z3090 44),(R u44 Z3090 44)⟩⟩,⟨⟨Z349,Z4364,Z349,Z349⟩,⟨Z1341,(R (R (R Z5110 u26 26) u78 78) u90 90),Z1341,Z1341⟩,⟨Z2344,(R Z5861 u120 120),Z2344,Z2344⟩,⟨(R u63 Z3242 63),Z7427,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u44 Z581 44),Z4672,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1500,(R Z5266 u96 96),Z1500,Z1500⟩,⟨(R u113 Z2532 113),(R (R Z6411 u34 34) u98 98),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3465,(R (R Z7693 u34 34) u98 98),Z3465,Z3465⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4822 u26 26) u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1932 38),(R (R (R Z5518 u26 26) u90 90) u120 120),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u127 Z2850 127),Z6767,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3725⟩⟩,⟨⟨⟨Z173,(R Z4090 u76 76),Z173,Z173⟩,⟨(R (R u86 Z1125 86) u88 88),(R (R Z4991 u76 76) u96 96),(R (R u86 Z1125 86) u88 88),(R (R u86 Z1125 86) u88 88)⟩,⟨Z2169,(R Z5738 u96 96),Z2169,Z2169⟩,⟨(R u127 Z3162 127),(R Z7188 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z392,(R (R (R Z4410 u26 26) u90 90) u120 120),Z392,Z392⟩,⟨Z1387,(R Z5168 u78 78),Z1387,Z1387⟩,⟨(R u38 Z2365 38),Z6034,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u127 Z3263 127),(R Z7508 u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z683,(R Z4712 u120 120),Z683,Z683⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5301,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2574 113),(R (R Z6535 u34 34) u98 98),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3524,(R (R Z7741 u34 34) u98 98),Z3524,Z3524⟩⟩,⟨⟨Z935,Z4878,Z935,Z935⟩,⟨Z2004,(R (R (R Z5541 u26 26) u90 90) u96 96),Z2004,Z2004⟩,⟨(R u49 Z2930 49),Z6827,(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3863,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z975,(R (R Z4909 u76 76) u78 78),Z975,Z975⟩,⟨(R u38 Z2044 38),(R (R Z5579 u26 26) u90 90),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2997,(R Z6952 u88 88),Z2997,Z2997⟩⟩,⟨⟨(R u65 Z237 65),(R Z4160 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1181,(R Z5040 u76 76),Z1181,Z1181⟩,⟨(R u44 Z2243 44),Z5827,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3209,(R (R Z7253 u34 34) u98 98),Z3209,Z3209⟩⟩,⟨⟨(R u65 Z452 65),(R Z4502 u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z5209,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6190,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3324,(R (R Z7578 u34 34) u98 98),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z744 79),(R Z4760 u78 78),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u100 Z1796 100),(R Z5456 u96 96),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R (R u116 Z2695 116) u120 120),(R (R Z6567 u34 34) u98 98),(R (R u116 Z2695 116) u120 120),(R (R u116 Z2695 116) u120 120)⟩,⟨Z3615,Z7829,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3976 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u116 Z1012 116),(R Z4935 u76 76),(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨Z2109,Z5643,Z2109,Z2109⟩,⟨(R u127 Z3045 127),Z7032,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4316 u26 26) u90 90),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1256 u26 26),(R Z5071 u78 78),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2317,(R Z5847 u120 120),Z2317,Z2317⟩,⟨Z3225,(R (R Z7354 u34 34) u98 98),Z3225,Z3225⟩⟩,⟨⟨(R u15 Z519 15),Z4636,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1479,(R Z5236 u96 96),Z1479,Z1479⟩,⟨(R u49 Z2514 49),(R Z6354 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3418,(R (R Z7648 u34 34) u98 98),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z762 15),Z4806,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1911,(R Z5496 u120 120),Z1911,Z1911⟩,⟨(R Z2775 u22 22),(R Z6734 u88 88),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4038 u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u86 Z1107 86),(R (R (R Z4974 u26 26) u76 76) u90 90),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z2136,(R Z5726 u96 96),Z2136,Z2136⟩,⟨(R u116 Z3108 116),(R (R Z7129 u34 34) u98 98),(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨Z366,(R (R (R Z4378 u26 26) u90 90) u96 96),Z366,Z366⟩,⟨Z1362,(R (R (R Z5114 u26 26) u78 78) u90 90),Z1362,Z1362⟩,⟨(R u38 Z2350 38),Z5865,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3249 127),(R (R Z7446 u34 34) u98 98),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z618,(R Z4682 u120 120),Z618,Z618⟩,⟨Z1516,Z5288,Z1516,Z1516⟩,⟨(R u113 Z2536 113),(R (R Z6454 u34 34) u98 98),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3491,Z7698,Z3491,Z3491⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4831,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1939 38),(R (R Z5525 u26 26) u90 90),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z2874,(R Z6794 u88 88),Z2874,Z2874⟩,Z3733⟩⟩,⟨⟨⟨(R u100 Z180 100),(R Z4100 u76 76),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1130,(R (R Z5006 u76 76) u96 96),Z1130,Z1130⟩,⟨(R (R Z2184 u98 98) u108 108),(R (R Z5747 u96 96) u120 120),(R (R Z2184 u98 98) u108 108),(R (R Z2184 u98 98) u108 108)⟩,⟨(R u127 Z3166 127),(R (R (R Z7205 u34 34) u88 88) u98 98),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4426 u96 96),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1392,(R Z5172 u78 78),Z1392,Z1392⟩,⟨Z2375,Z6058,Z2375,Z2375⟩,⟨(R u63 Z3267 63),(R Z7518 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z691,(R Z4722 u120 120),Z691,Z691⟩,⟨Z1628,Z5306,Z1628,Z1628⟩,⟨(R u49 Z2610 49),(R (R Z6540 u34 34) u98 98),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3546,(R (R Z7747 u34 34) u98 98),Z3546,Z3546⟩⟩,⟨⟨Z948,Z4882,Z948,Z948⟩,⟨Z2015,(R (R Z5562 u26 26) u90 90),Z2015,Z2015⟩,⟨(R u113 Z2946 113),(R (R Z6840 u34 34) u98 98),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3813⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31582 ok31582)
