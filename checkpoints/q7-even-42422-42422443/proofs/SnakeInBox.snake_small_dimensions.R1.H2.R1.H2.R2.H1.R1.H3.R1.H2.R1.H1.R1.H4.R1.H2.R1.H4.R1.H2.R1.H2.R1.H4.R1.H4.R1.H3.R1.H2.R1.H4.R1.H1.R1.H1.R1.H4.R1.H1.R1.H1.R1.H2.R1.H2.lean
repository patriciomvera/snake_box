import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s27751 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008908582051905594) (lf 57349) (lf 57349)) (node (lf 22542605918217) (lf 109963645550650) (lf 22542605918217) (lf 22542605918217)) (node (lf 12618104422856248573974) (lf 1044946171204460618) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2056439) (lf 7305757421183091310630) (lf 2056439) (lf 2056439))) (node (node (lf 110511187370119) (lf 8264952072126085890064) (lf 110511187370119) (lf 110511187370119)) (node (lf 33538661834789) (lf 1135043458961997944) (lf 33538661834789) (lf 33538661834789)) (node (lf 942187) (lf 846751503984590856) (lf 942187) (lf 942187)) (node (lf 3359023) (lf 12348702788) (lf 3359023) (lf 3359023))) (node (node (lf 10182836931262867980292) (lf 8265123213309972791320) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9224227824150620029082) (lf 6375899148) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9150666052579048063176) (lf 127555697704972) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3440993)) (node (node (lf 1319055) (lf 100059853537320) (lf 1319055) (lf 1319055)) (node (lf 127007083520135) (lf 1044957720237375526) (lf 127007083520135) (lf 127007083520135)) (node (lf 2023543) (lf 7785512980) (lf 2023543) (lf 2023543)) (lf 89620398735384))) (node (node (node (lf 1204359) (lf 138551888470140) (lf 1204359) (lf 1204359)) (node (lf 1053937981793255562) (lf 13691846720) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 2040009) (lf 765686706262343688) (lf 2040009) (lf 2040009)) (node (lf 8657969249) (lf 891813892698193962) (lf 8657969249) (lf 8657969249))) (node (node (lf 5033287691) (lf 963882480107700240) (lf 5033287691) (lf 5033287691)) (node (lf 101167217918116) (lf 8265105228598277226574) (lf 101167217918116) (lf 101167217918116)) (node (lf 1990819) (lf 4563566604) (lf 1990819) (lf 1990819)) (node (lf 3440955) (lf 891816085010546748) (lf 3440955) (lf 3440955))) (node (node (lf 18143619751945) (lf 900818891990007836) (lf 18143619751945) (lf 18143619751945)) (node (lf 68723839311901) (lf 122606955347988) (lf 68723839311901) (lf 68723839311901)) (node (lf 15772246187) (lf 1044943972181000204) (lf 15772246187) (lf 15772246187)) (lf 3211631)) (node (node (lf 4362346525) (lf 119860189937704) (lf 4362346525) (lf 4362346525)) (node (lf 12175328513094792527882) (lf 122607895986226) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1693423836756623476) (lf 828760198977306660) (lf 1693423836756623476) (lf 1693423836756623476)) (lf 878304192388087836))) (node (node (node (lf 4630618117) (lf 1008919579315667022) (lf 4630618117) (lf 4630618117)) (node (lf 11142328850567594852390) (lf 1008923970718318656) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 15101288653) (lf 828752500516749320) (lf 15101288653) (lf 15101288653)) (node (lf 3326211) (lf 909820590465564714) (lf 3326211) (lf 3326211))) (node (node (lf 5301985295) (lf 8855139800492854706200) (lf 5301985295) (lf 5301985295)) (node (lf 135801968418983) (lf 1004392885984198664) (lf 135801968418983) (lf 135801968418983)) (node (lf 7449944167) (lf 90167738400780) (lf 7449944167) (lf 7449944167)) (node (lf 3162439) (lf 108858899480644) (lf 3162439) (lf 3162439))) (node (node (lf 6107144219) (lf 963856087936139292) (lf 6107144219) (lf 6107144219)) (node (lf 516151) (lf 765702102982148132) (lf 516151) (lf 516151)) (node (lf 16040943791) (lf 90167201529876) (lf 16040943791) (lf 16040943791)) (lf 3539321)) (node (node (lf 417827) (lf 1080987063388209192) (lf 417827) (lf 417827)) (node (lf 7449731143) (lf 14966784108) (lf 7449731143) (lf 7449731143)) (node (lf 8255266875) (lf 846766897147379748) (lf 8255266875) (lf 8255266875)) (lf 131952334995496))) (node (node (node (lf 11208351879) (lf 684626312492679184) (lf 11208351879) (lf 11208351879)) (node (lf 1466419) (lf 963883583377424462) (lf 1466419) (lf 1466419)) (node (lf 1135030266031079580) (lf 765686710691774472) (lf 1135030266031079580) (lf 1135030266031079580)) (node (lf 3391773) (lf 97863783186482) (lf 3391773) (lf 3391773))) (node (node (lf 10805715081) (lf 1080947480969347096) (lf 10805715081) (lf 10805715081)) (node (lf 136351858458776) (lf 12817956876) (lf 136351858458776) (lf 136351858458776)) (node (lf 9076870068535266164902) (lf 1044928579017981964) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3227987)) (node (node (lf 33537319477269) (lf 1135019266753396764) (lf 33537319477269) (lf 33537319477269)) (node (lf 1663171) (lf 90167202013220) (lf 1663171) (lf 1663171)) (node (lf 8255348851) (lf 12348588052) (lf 8255348851) (lf 8255348851)) (lf 89619861667856)) (node (node (lf 1368103) (lf 1080973873812209716) (lf 1368103) (lf 1368103)) (node (lf 184725470445646) (lf 111055641018431) (lf 184725470445646) (lf 184725470445646)) (node (lf 70926889558077) (lf 828755801064947750) (lf 70926889558077) (lf 70926889558077)) (lf 100066497396790)))) (node (node (node (node (lf 548869) (lf 113260637044800) (lf 548869) (lf 548869)) (node (lf 1333122667058085896) (lf 1080966172667019322) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 1108007568553853078) (lf 127558314950738) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2023647) (lf 1044926379994939430) (lf 2023647) (lf 2023647))) (node (node (lf 110511187435657) (lf 112159850233872) (lf 110511187435657) (lf 110511187435657)) (node (lf 64324987412517) (lf 1117005970976735310) (lf 64324987412517) (lf 64324987412517)) (node (lf 1925349) (lf 74774575874056) (lf 1925349) (lf 1925349)) (node (lf 3506479) (lf 909835988728627270) (lf 3506479) (lf 3506479))) (node (node (lf 5838675991) (lf 9298239960631389061144) (lf 5838675991) (lf 5838675991)) (node (lf 4362575931) (lf 12818464780) (lf 4362575931) (lf 4362575931)) (node (lf 1117024664621465800) (lf 891816085010481164) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3162467)) (node (node (lf 1269903) (lf 13422297128) (lf 1269903) (lf 1269903)) (node (lf 8486430125394151096454) (lf 122606687518758) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7986667575) (lf 747687702660694052) (lf 7986667575) (lf 7986667575)) (lf 963859940656201752))) (node (node (node (lf 1335435) (lf 123158993305635) (lf 1335435) (lf 1335435)) (node (lf 2885984269) (lf 136352864600128) (lf 2885984269) (lf 2885984269)) (node (lf 15101141145) (lf 74771354189832) (lf 15101141145) (lf 15101141145)) (node (lf 17249050865) (lf 101166479212586) (lf 17249050865) (lf 17249050865))) (node (node (lf 13624369291) (lf 1135019265948090384) (lf 13624369291) (lf 13624369291)) (node (lf 30239992635415) (lf 8855446079352376918102) (lf 30239992635415) (lf 30239992635415)) (node (lf 7852597349) (lf 7247921164) (lf 7852597349) (lf 7852597349)) (node (lf 3375425) (lf 103361341325372) (lf 3375425) (lf 3375425))) (node (node (lf 1261025489527685128) (lf 8264961085922410414108) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 8389107741) (lf 122608163454996) (lf 8389107741) (lf 8389107741)) (node (lf 13429788193594314408036) (lf 111057922768908) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3539313)) (node (node (lf 6509830169) (lf 138551887888424) (lf 6509830169) (lf 6509830169)) (node (lf 113813212455051) (lf 1004411580500721714) (lf 113813212455051) (lf 113813212455051)) (node (lf 16712130745) (lf 801730900873592868) (lf 16712130745) (lf 16712130745)) (lf 963877533110681628))) (node (node (node (lf 11074084997) (lf 981902379597906006) (lf 11074084997) (lf 11074084997)) (node (lf 11745452199) (lf 1117015860944044096) (lf 11745452199) (lf 11745452199)) (node (lf 2072795) (lf 7453223270889304653832) (lf 2072795) (lf 2072795)) (node (lf 3326217) (lf 891813893235064882) (lf 3326217) (lf 3326217))) (node (node (lf 13892722831) (lf 112160386908184) (lf 13892722831) (lf 13892722831)) (node (lf 9076653869361651925142) (lf 122607895642120) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7449927751) (lf 91264028819468) (lf 7449927751) (lf 7449927751)) (node (lf 3342663) (lf 7785513028) (lf 3342663) (lf 3342663))) (node (node (lf 10537361547) (lf 1134992876326354972) (lf 10537361547) (lf 10537361547)) (node (lf 1564847) (lf 105015709827108) (lf 1564847) (lf 1564847)) (node (lf 8855513644349823500462) (lf 91266713174036) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3391869)) (node (node (lf 1466531) (lf 1135043453861691432) (lf 1466531) (lf 1466531)) (node (lf 61028197556239) (lf 122608163520572) (lf 61028197556239) (lf 61028197556239)) (node (lf 16980599003) (lf 1044925280483311652) (lf 16980599003) (lf 16980599003)) (lf 109962841055278))) (node (node (node (lf 13356032135) (lf 702640711002193936) (lf 13356032135) (lf 13356032135)) (node (lf 102816619602099) (lf 1117005970708299854) (lf 102816619602099) (lf 102816619602099)) (node (lf 778327) (lf 801715507710803976) (lf 778327) (lf 778327)) (node (lf 3408159) (lf 97863783301170) (lf 3408159) (lf 3408159))) (node (node (lf 3422724115) (lf 1008916277895102488) (lf 3422724115) (lf 3422724115)) (node (lf 94905178124557991190806554) (lf 122606552645644) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 13282196226605860044900) (lf 846774590507466764) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3359063)) (node (node (lf 12684861595) (lf 8265105201110486532124) (lf 12684861595) (lf 12684861595)) (node (lf 1459221259480481796) (lf 860285396503117862) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 8255332403) (lf 127555697704980) (lf 8255332403) (lf 8255332403)) (lf 112159849996304)) (node (node (lf 56628540203047) (lf 1080976072835465268) (lf 56628540203047) (lf 56628540203047)) (node (lf 184725470445584) (lf 14965948484) (lf 184725470445584) (lf 184725470445584)) (node (lf 16980598973) (lf 8560054953404329705510) (lf 16980598973) (lf 16980598973)) (lf 927841589735833654)))) (node (node (node (node (lf 155659) (lf 136350381572160) (lf 155659) (lf 155659)) (node (lf 3154468875) (lf 1008916280176803898) (lf 3154468875) (lf 3154468875)) (node (lf 1761433) (lf 14966227026) (lf 1761433) (lf 1761433)) (node (lf 2105473) (lf 1044926380263669798) (lf 2105473) (lf 2105473))) (node (node (lf 900803498022609030) (lf 112163608985616) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 64325524299797) (lf 1080981572004216918) (lf 64325524299797) (lf 64325524299797)) (node (lf 1925351) (lf 1044909887589253128) (lf 1925351) (lf 1925351)) (node (lf 3424565) (lf 1044946176573243466) (lf 3424565) (lf 3424565))) (node (node (lf 12282175639) (lf 1008892084880736284) (lf 12282175639) (lf 12282175639)) (node (lf 4094124061) (lf 7248535564) (lf 4094124061) (lf 4094124061)) (node (lf 7315742795) (lf 103361341259788) (lf 7315742795) (lf 7315742795)) (lf 3342691)) (node (node (lf 1564823) (lf 119852807749672) (lf 1564823) (lf 1564823)) (node (lf 13490512009) (lf 1004406082405629994) (lf 13490512009) (lf 13490512009)) (node (lf 16577880279) (lf 6567806592340562624548) (lf 16577880279) (lf 16577880279)) (lf 1008913529116033048))) (node (node (node (lf 7158066364012550996100) (lf 131955086876784) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7315218445) (lf 123158993305664) (lf 7315218445) (lf 7315218445)) (node (lf 12765696389844703002650) (lf 74774038544392) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 1157563659344281824) (lf 846770193937432618) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 1140957195) (lf 9150593946049359642640) (lf 1140957195) (lf 1140957195)) (node (lf 11437512784544503480342) (lf 122606552866852) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 7315693637) (lf 801730896981164044) (lf 7315693637) (lf 7315693637)) (node (lf 3522881) (lf 891816088097570876) (lf 3522881) (lf 3522881))) (node (node (lf 12416393367) (lf 7600896313666168111132) (lf 12416393367) (lf 12416393367)) (node (lf 139100906021021) (lf 14965948436) (lf 139100906021021) (lf 139100906021021)) (node (lf 7449927759) (lf 7785512972) (lf 7449927759) (lf 7449927759)) (lf 3277173)) (node (node (lf 10805813401) (lf 131955086458920) (lf 10805813401) (lf 10805813401)) (node (lf 8634004080183119200394) (lf 122608164470844) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16712016057) (lf 891813892295540772) (lf 16712016057) (lf 16712016057)) (lf 1134992876326117404))) (node (node (node (lf 2617319431) (lf 1008926176385433690) (lf 2617319431) (lf 2617319431)) (node (lf 16040452263) (lf 1135043453861691456) (lf 16040452263) (lf 16040452263)) (node (lf 1843405) (lf 6936723444023752441864) (lf 1843405) (lf 1843405)) (node (lf 3195157) (lf 101167016083506) (lf 3195157) (lf 3195157))) (node (node (lf 13892706439) (lf 837753097870065688) (lf 13892706439) (lf 13892706439)) (node (lf 136901614297269) (lf 74773166587912) (lf 136901614297269) (lf 136901614297269)) (node (lf 16577798375) (lf 91266713174028) (lf 16577798375) (lf 16577798375)) (node (lf 3293515) (lf 1044946171472969802) (lf 3293515) (lf 3293515))) (node (node (lf 14698111123) (lf 1080973872201596956) (lf 14698111123) (lf 14698111123)) (node (lf 11806492703664705601568) (lf 90166329376804) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7584211049) (lf 93465736462356) (lf 7584211049) (lf 7584211049)) (lf 3359103)) (node (node (lf 6778331173) (lf 9297996781644673400884) (lf 6778331173) (lf 6778331173)) (node (lf 999912930287337614) (lf 122608163635260) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16846250203) (lf 8560181053094384680996) (lf 16846250203) (lf 16846250203)) (lf 819754099167117364))) (node (node (node (lf 22541666230281) (lf 9150287701274697891856) (lf 22541666230281) (lf 22541666230281)) (node (lf 102816619585683) (lf 1080981571735781462) (lf 102816619585683) (lf 102816619585683)) (node (lf 1827031) (lf 1044936277747367944) (lf 1827031) (lf 1827031)) (node (lf 3195173) (lf 891816092660973628) (lf 3195173) (lf 3195173))) (node (node (lf 12013756563) (lf 963882480644571160) (lf 12013756563) (lf 12013756563)) (node (lf 103916399583387) (lf 122606955347980) (lf 103916399583387) (lf 103916399583387)) (node (lf 13282196226605860028456) (lf 97862038208524) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3539287)) (node (node (lf 270359) (lf 9298275991627431346204) (lf 270359) (lf 270359)) (node (lf 47834057990151) (lf 860290894061338662) (lf 47834057990151) (lf 47834057990151)) (node (lf 137455464243378) (lf 1044938474622779412) (lf 137455464243378) (lf 137455464243378)) (lf 1008895936393117712)) (node (node (lf 88859811120682653817520134) (lf 963880283634581558) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12470512453668972421186) (lf 14966161476) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 1007735) (lf 801732000922091558) (lf 1007735) (lf 1007735)) (lf 1008906383028650038)))) (node (node (node (node (lf 1204357) (lf 113263120769102) (lf 1204357) (lf 1204357)) (node (lf 129205167055019) (lf 1135019268766662714) (lf 129205167055019) (lf 129205167055019)) (node (lf 14430052505) (lf 14966227052) (lf 14430052505) (lf 14430052505)) (node (lf 8658067521) (lf 801734199408476202) (lf 8658067521) (lf 8658067521))) (node (node (lf 1812045835) (lf 1080973871396290576) (lf 1812045835) (lf 1812045835)) (node (lf 101716973740197) (lf 1117015866581385312) (lf 101716973740197) (lf 101716973740197)) (node (lf 1990891) (lf 93461307097100) (lf 1990891) (lf 1990891)) (node (lf 3506487) (lf 12348981330) (lf 3506487) (lf 3506487))) (node (node (lf 14429905047) (lf 783712101364776988) (lf 14429905047) (lf 14429905047)) (node (lf 35738221977629) (lf 90166329114644) (lf 35738221977629) (lf 35738221977629)) (node (lf 16040943819) (lf 127550328700940) (lf 16040943819) (lf 16040943819)) (lf 3309929)) (node (node (lf 8191210140627507527822) (lf 138546787123240) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1663051) (lf 122606955675690) (lf 1663051) (lf 1663051)) (node (lf 9150697582724241866934) (lf 7305676355290286866468) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 85764591607836))) (node (node (node (lf 2483101701) (lf 138552156643452) (lf 2483101701) (lf 2483101701)) (node (lf 7315365901) (lf 963883575726948416) (lf 7315365901) (lf 7315365901)) (node (lf 16846119067) (lf 846751500763037704) (lf 16846119067) (lf 16846119067)) (node (lf 3227907) (lf 93465736675370) (lf 3227907) (lf 3227907))) (node (node (lf 3154255887) (lf 702645109048705048) (lf 3154255887) (lf 3154255887)) (node (lf 101717107859607) (lf 122608834625599) (lf 101717107859607) (lf 101717107859607)) (node (lf 6778560549) (lf 891802890870751244) (lf 6778560549) (lf 6778560549)) (node (lf 3227973) (lf 1044938474622959676) (lf 3227973) (lf 3227973))) (node (node (lf 12416393353) (lf 9297996768450533867548) (lf 12416393353) (lf 12416393353)) (node (lf 138551150198940) (lf 14966226964) (lf 138551150198940) (lf 138551150198940)) (node (lf 16175194343) (lf 846766893925957652) (lf 16175194343) (lf 16175194343)) (lf 3408249)) (node (node (lf 1008894837687255184) (lf 1135020364117164072) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 1695823) (lf 14966784082) (lf 1695823) (lf 1695823)) (node (lf 8389615723) (lf 101166076559396) (lf 8389615723) (lf 8389615723)) (lf 13422100515))) (node (node (node (lf 9597689991) (lf 1135030262339436640) (lf 9597689991) (lf 9597689991)) (node (lf 1425552) (lf 123158994157664) (lf 1425552) (lf 1425552)) (node (lf 2072781) (lf 765686708007419912) (lf 2072781) (lf 2072781)) (node (lf 3375385) (lf 8560136024794692288562) (lf 3375385) (lf 3375385))) (node (node (lf 1140973577) (lf 112160387104792) (lf 1140973577) (lf 1140973577)) (node (lf 136351858475188) (lf 122604673974280) (lf 136351858475188) (lf 136351858475188)) (node (lf 16040911015) (lf 846770192460890124) (lf 16040911015) (lf 16040911015)) (lf 3260753)) (node (node (lf 8043618171440365453450) (lf 963882480913006620) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 581699) (lf 1004413778584485924) (lf 581699) (lf 581699)) (node (lf 16175194345) (lf 97861098684436) (lf 16175194345) (lf 16175194345)) (lf 3506559)) (node (node (lf 125356406513826) (lf 1135006070465888308) (lf 125356406513826) (lf 125356406513826)) (node (lf 7584096335) (lf 122608163848252) (lf 7584096335) (lf 7584096335)) (node (lf 2072701) (lf 909817291930681380) (lf 2072701) (lf 2072701)) (lf 1008905283517022260))) (node (node (node (lf 9740061028098951421958) (lf 1008885487810969616) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 8929043885775664726162) (lf 1117015866312949856) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1843361) (lf 7305757404690416893960) (lf 1843361) (lf 1843361)) (node (lf 3309863) (lf 103366441926716) (lf 3309863) (lf 3309863))) (node (node (lf 29139004497941) (lf 1135019266484961304) (lf 29139004497941) (lf 29139004497941)) (node (lf 138001260109995) (lf 14966784012) (lf 138001260109995) (lf 138001260109995)) (node (lf 136905372803301) (lf 12348588044) (lf 136905372803301) (lf 136905372803301)) (lf 3539291)) (node (node (lf 516119) (lf 819754091852234792) (lf 516119) (lf 516119)) (node (lf 12027736550504384708614) (lf 122606687125542) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13724936103172250681444) (lf 7785185300) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 878287699444989976)) (node (node (lf 819750800901554310) (lf 963882482657837110) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1761367) (lf 1044957722384859206) (lf 1761367) (lf 1761367)) (node (lf 2105591) (lf 909828290939273254) (lf 2105591) (lf 2105591)) (lf 102265520652346))))) (node (node (node (node (node (lf 90117) (lf 1116994973108994106) (lf 90117) (lf 90117)) (node (lf 57727112241189) (lf 112162668806202) (lf 57727112241189) (lf 57727112241189)) (node (lf 16577650887) (lf 1044957722653294666) (lf 16577650887) (lf 16577650887)) (node (lf 2056431) (lf 8560136018197622521894) (lf 2056431) (lf 2056431))) (node (node (lf 84122371432581) (lf 900819990696345616) (lf 84122371432581) (lf 84122371432581)) (node (lf 33538661834773) (lf 963883583645859918) (lf 33538661834773) (lf 33538661834773)) (node (lf 876579) (lf 846751504521461768) (lf 876579) (lf 876579)) (node (lf 3408175) (lf 127555697705028) (lf 3408175) (lf 3408175))) (node (node (lf 10182836931263069331460) (lf 8855446045267516456984) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 9224227824150619963546) (lf 14965833740) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1117024664621465828) (lf 12348915724) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3490145)) (node (node (lf 1564833) (lf 109963377033256) (lf 1564833) (lf 1564833)) (node (lf 127008023109831) (lf 105014501408806) (lf 127008023109831) (lf 127008023109831)) (node (lf 8121147479) (lf 6272640672762163413028) (lf 8121147479) (lf 8121147479)) (lf 112161126023192))) (node (node (node (lf 1335431) (lf 113263389204558) (lf 1335431) (lf 1335431)) (node (lf 1053944578863022218) (lf 113263120072768) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1646745) (lf 801715503818178568) (lf 1646745) (lf 1646745)) (node (lf 8657969217) (lf 909828291207708714) (lf 8657969217) (lf 8657969217))) (node (node (lf 11476787339) (lf 1008918476381487120) (lf 11476787339) (lf 11476787339)) (node (lf 103366241173668) (lf 8855401038958056620110) (lf 103366241173668) (lf 103366241173668)) (node (lf 8929278100447367282850) (lf 108856348934156) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3506491) (lf 909830483788464188) (lf 3506491) (lf 3506491))) (node (node (lf 10330320810210796666888) (lf 9297969746852769595420) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 4094074909) (lf 122607492284436) (lf 4094074909) (lf 4094074909)) (node (lf 1126030764498567338) (lf 108858899480588) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3285391)) (node (node (lf 6509830173) (lf 123158724870184) (lf 6509830173) (lf 6509830173)) (node (lf 12175328519691862294538) (lf 846774590708875314) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1693423836756623464) (lf 6936777502612443775012) (lf 1693423836756623464) (lf 1693423836756623464)) (lf 89620667170844))) (node (node (node (lf 2483200005) (lf 1080977167783411747) (lf 2483200005) (lf 2483200005)) (node (lf 11142328850567594852366) (lf 1135024762163740736) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16980386011) (lf 6936714436824497684488) (lf 16980386011) (lf 16980386011)) (node (lf 3178761) (lf 1044928579286925354) (lf 3178761) (lf 3178761))) (node (node (lf 9731956875) (lf 9297861658262689251352) (lf 9731956875) (lf 9731956875)) (node (lf 135801968320663) (lf 1004393985495842824) (lf 135801968320663) (lf 135801968320663)) (node (lf 7986815079) (lf 765703198936973324) (lf 7986815079) (lf 7986815079)) (node (lf 3211591) (lf 111057922768964) (lf 3211591) (lf 3211591))) (node (node (lf 3959644171) (lf 1008892084880932892) (lf 3959644171) (lf 3959644171)) (node (lf 516143) (lf 1004396186398179364) (lf 516143) (lf 516143)) (node (lf 16040911055) (lf 90167738400788) (lf 16040911055) (lf 16040911055)) (lf 3187075)) (node (node (lf 1351843) (lf 1117015860944044072) (lf 1351843) (lf 1351843)) (node (lf 5302181903) (lf 14966784116) (lf 5302181903) (lf 5302181903)) (node (lf 8255135803) (lf 846766897684250660) (lf 8255135803) (lf 8255135803)) (lf 810743601377476654))) (node (node (node (lf 13355835527) (lf 918817896531165200) (lf 13355835527) (lf 13355835527)) (node (lf 92487031319406406334308386) (lf 981897981886939214) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1826911) (lf 828760197098258440) (lf 1826911) (lf 1826911)) (node (lf 3490077) (lf 97864320057394) (lf 3490077) (lf 3490077))) (node (node (lf 87970662170760) (lf 1134990677303099416) (lf 87970662170760) (lf 87970662170760)) (node (lf 1531963) (lf 14965440524) (lf 1531963) (lf 1531963)) (node (lf 1908841) (lf 93465736462348) (lf 1908841) (lf 1908841)) (lf 3277139)) (node (node (lf 33537050976269) (lf 8265069172313467502620) (lf 33537050976269) (lf 33537050976269)) (node (lf 178127595151426) (lf 122606553235492) (lf 178127595151426) (lf 178127595151426)) (node (lf 7852679251) (lf 108863999754260) (lf 7852679251) (lf 7852679251)) (lf 819744752043212816)) (node (node (lf 30239724216359) (lf 1135017069340753972) (lf 30239724216359) (lf 30239724216359)) (node (lf 184724396556304) (lf 111057050353732) (lf 184724396556304) (lf 184724396556304)) (node (lf 68727329366077) (lf 6936741474914936373286) (lf 68727329366077) (lf 68727329366077)) (lf 109963377926198)))) (node (node (node (node (lf 90119) (lf 117658683621440) (lf 90119) (lf 90119)) (node (lf 1333122667058069512) (lf 1116994970222854202) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 1843415) (lf 7248535634) (lf 1843415) (lf 1843415)) (node (lf 1958111) (lf 91266713419814) (lf 1958111) (lf 1958111))) (node (node (lf 684626317392527492) (lf 963849490866372624) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 64324987412501) (lf 1135020369486250062) (lf 64324987412501) (lf 64324987412501)) (node (lf 1990885) (lf 891787500258377736) (lf 1990885) (lf 1990885)) (node (lf 3162419) (lf 1044943977549987910) (lf 3162419) (lf 3162419))) (node (node (lf 5838921751) (lf 85766202261532) (lf 5838921751) (lf 5838921751)) (node (lf 35738222026781) (lf 14965948428) (lf 35738222026781) (lf 35738222026781)) (node (lf 1117024664621449416) (lf 909830483788398604) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3195235)) (node (node (lf 1564827) (lf 13690732584) (lf 1564827) (lf 1564827)) (node (lf 8486466154191170060422) (lf 1004400584847409194) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16712130791) (lf 7305658340891777351716) (lf 16712130791) (lf 16712130791)) (lf 963877532842246168))) (node (node (node (lf 1597579) (lf 123158993854560) (lf 1597579) (lf 1597579)) (node (lf 7315218469) (lf 138551887888448) (lf 7315218469) (lf 7315218469)) (node (lf 1117015867253129368) (lf 891787497707765768) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 17249050849) (lf 846770192997908522) (lf 17249050849) (lf 17249050849))) (node (node (lf 13624500363) (lf 7896134284241535614992) (lf 13624500363) (lf 13624500363)) (node (lf 65424633258023) (lf 9150593984532266614870) (lf 65424633258023) (lf 65424633258023)) (node (lf 7047258181) (lf 7784792076) (lf 7047258181) (lf 7047258181)) (node (lf 3408193) (lf 103361878196284) (lf 3408193) (lf 3408193))) (node (node (lf 1261025489527668744) (lf 837755296893321244) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 95509714830349899919687708) (lf 14965833748) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 1957999) (lf 111058459639820) (lf 1957999) (lf 1957999)) (lf 3178869)) (node (node (lf 4362346513) (lf 113263388508200) (lf 4362346513) (lf 4362346513)) (node (lf 120410416439435) (lf 122607492546610) (lf 120410416439435) (lf 120410416439435)) (node (lf 17249018089) (lf 801730901410463780) (lf 17249018089) (lf 17249018089)) (lf 1008892084880695324))) (node (node (node (lf 11006967941) (lf 1008923977362178134) (lf 11006967941) (lf 11006967941)) (node (lf 11745452175) (lf 1135030259721961536) (lf 11745452175) (lf 11745452175)) (node (lf 1794205) (lf 738665112927502344) (lf 1794205) (lf 1794205)) (node (lf 3326221) (lf 101167015804978) (lf 3326221) (lf 3326221))) (node (node (lf 11745222795) (lf 927825091356852248) (lf 11745222795) (lf 11745222795)) (node (lf 9076653869361651826838) (lf 846751500964691976) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7986798663) (lf 891803990382395404) (lf 7986798663) (lf 7986798663)) (node (lf 3162443) (lf 909835983628353606) (lf 3162443) (lf 3162443))) (node (node (lf 12550643867) (lf 112163609083932) (lf 12550643867) (lf 12550643867)) (node (lf 1441187619047702560) (lf 122607895871524) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1974385) (lf 91267250044948) (lf 1974385) (lf 1974385)) (lf 3416479)) (node (node (lf 1351717) (lf 112163609231406) (lf 1351717) (lf 1351717)) (node (lf 131405532717255) (lf 1004411581171810364) (lf 131405532717255) (lf 131405532717255)) (node (lf 16980598971) (lf 90167201792036) (lf 16980598971) (lf 16980598971)) (lf 1008901984982138926))) (node (node (node (lf 7305658333200028598407) (lf 900805697044971536) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 100617462112403) (lf 1135020369217814606) (lf 100617462112403) (lf 100617462112403)) (node (lf 778319) (lf 801715508247674888) (lf 778319) (lf 778319)) (node (lf 3440927) (lf 1044932977870307378) (lf 3440927) (lf 3440927))) (node (node (lf 5570207763) (lf 1080973871933161496) (lf 5570207763) (lf 5570207763)) (node (lf 103916399648939) (lf 105014500835340) (lf 103916399648939) (lf 103916399648939)) (node (lf 13282160193960349040680) (lf 97861098684428) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3408215)) (node (node (lf 12684894365) (lf 9150593952646429409308) (lf 12684894365) (lf 12684894365)) (node (lf 1459221259480481796) (lf 1004400584578973734) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7718199347) (lf 12348915732) (lf 7718199347) (lf 7718199347)) (lf 112159850258448)) (node (node (lf 56628540137479) (lf 109963377115190) (lf 56628540137479) (lf 56628540137479)) (node (lf 63228026216531) (lf 127550328922180) (lf 63228026216531) (lf 63228026216531)) (node (lf 17249050813) (lf 765703203366191142) (lf 17249050813) (lf 17249050813)) (lf 963870386754863158)))) (node (node (node (node (lf 77978150488493595035746308) (lf 138549404860480) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3959775243) (lf 1135017069743407162) (lf 3959775243) (lf 3959775243)) (node (lf 15101255881) (lf 127550597431391) (lf 15101255881) (lf 15101255881)) (node (lf 8658067577) (lf 828760199379959850) (lf 8658067577) (lf 8658067577))) (node (node (lf 900803498022609028) (lf 927851484065415184) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 64324987297813) (lf 1117010369023246422) (lf 64324987297813) (lf 64324987297813)) (node (lf 1990887) (lf 74774576201736) (lf 1990887) (lf 1990887)) (node (lf 3359031) (lf 111063023321162) (lf 3359031) (lf 3359031))) (node (node (lf 14429659287) (lf 1080949679992406044) (lf 14429659287) (lf 14429659287)) (node (lf 8389107771) (lf 14966161420) (lf 8389107771) (lf 8389107771)) (node (lf 7315742763) (lf 103361878130700) (lf 7315742763) (lf 7315742763)) (lf 3178857)) (node (node (lf 1826967) (lf 123151745286184) (lf 1826967) (lf 1826967)) (node (lf 128106595147913) (lf 93464864260138) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577880247) (lf 828755800930730020) (lf 16577880247) (lf 16577880247)) (lf 1116999920173121560))) (node (node (node (lf 1089541) (lf 131955086458947) (lf 1089541) (lf 1089541)) (node (lf 4093943821) (lf 131955086458944) (lf 4093943821) (lf 4093943821)) (node (lf 12765696389844702937114) (lf 74774575415304) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3162371) (lf 8560136020396645777450) (lf 3162371) (lf 3162371))) (node (node (lf 1946263563) (lf 9150666003643397701648) (lf 1946263563) (lf 1946263563)) (node (lf 101717107957927) (lf 122606687084582) (lf 101717107957927) (lf 101717107957927)) (node (lf 7315693605) (lf 101166075904012) (lf 7315693605) (lf 7315693605)) (node (lf 3547567) (lf 8560199080687033729084) (lf 3547567) (lf 3547567))) (node (node (lf 101715631349897) (lf 8264979100320919928860) (lf 101715631349897) (lf 101715631349897)) (node (lf 139100905971869) (lf 127558314950676) (lf 139100905971869) (lf 139100905971869)) (node (lf 7449731119) (lf 765702099425329172) (lf 7449731119) (lf 7449731119)) (lf 3309941)) (node (node (lf 10805813393) (lf 136353133035560) (lf 10805813393) (lf 10805813393)) (node (lf 8634058123378647646346) (lf 12348809284) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1153058410315186360) (lf 909828290805055524) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 1135014318951071772))) (node (node (node (lf 4764803079) (lf 1080987068958376032) (lf 4764803079) (lf 4764803079)) (node (lf 131403384971407) (lf 113263389507662) (lf 131403384971407) (lf 131403384971407)) (node (lf 2072801) (lf 747672312182259720) (lf 2072801) (lf 2072801)) (node (lf 3277077) (lf 846774591044419634) (lf 3277077) (lf 3277077))) (node (node (lf 13892968591) (lf 8264979098121896673304) (lf 13892968591) (lf 13892968591)) (node (lf 136901614297241) (lf 122604673859592) (lf 136901614297241) (lf 136901614297241)) (node (lf 15638257863) (lf 91267250044940) (lf 15638257863) (lf 15638257863)) (node (lf 3178833) (lf 127551134335080) (lf 3178833) (lf 3178833))) (node (node (lf 12550627467) (lf 1117002669220626460) (lf 12550627467) (lf 12550627467)) (node (lf 1441222253865320480) (lf 122606552907812) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 7584194665) (lf 93466273333268) (lf 7584194665) (lf 7584194665)) (lf 3383707)) (node (node (lf 88255274414891845003001860) (lf 109963242897460) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1071978770998050958) (lf 1044938474622804028) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16846250171) (lf 891802893421166628) (lf 16846250171) (lf 16846250171)) (lf 109964250480692))) (node (node (node (lf 9739988966106397196292) (lf 79169132494864) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 133603213631667) (lf 1135024767264325718) (lf 133603213631667) (lf 133603213631667)) (node (lf 1827023) (lf 101164197445640) (lf 1827023) (lf 1827023)) (node (lf 3309861) (lf 909830491170488380) (lf 3309861) (lf 3309861))) (node (node (lf 97866870866067) (lf 1008918476918358040) (lf 97866870866067) (lf 97866870866067)) (node (lf 138001394393259) (lf 97860763140108) (lf 138001394393259) (lf 138001394393259)) (node (lf 136905372803303) (lf 97863783038988) (lf 136905372803303) (lf 136905372803303)) (lf 3359067)) (node (node (lf 221207) (lf 95661806960680) (lf 221207) (lf 221207)) (node (lf 12027736550504854511682) (lf 1004406082137194534) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 68727597867123) (lf 103361341259796) (lf 68727597867123) (lf 68727597867123)) (lf 1008913528579162128)) (node (node (lf 88859811120685952352403462) (lf 1008916279908368438) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12470404365078690807826) (lf 7785406532) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 974959) (lf 846777896155971622) (lf 974959) (lf 974959)) (lf 1008913531129298998)))) (node (node (node (node (lf 1335429) (lf 119860190797914) (lf 1335429) (lf 1335429)) (node (lf 129204361715851) (lf 9298167921729048674362) (lf 129204361715851) (lf 129204361715851)) (node (lf 1843401) (lf 74768132964360) (lf 1843401) (lf 1843401)) (node (lf 8658034801) (lf 801734199945347114) (lf 8658034801) (lf 8658034801))) (node (node (lf 2885787659) (lf 1117002668415320080) (lf 2885787659) (lf 2885787659)) (node (lf 103915996995749) (lf 1135030265090900064) (lf 103915996995749) (lf 103915996995749)) (node (lf 1925315) (lf 97859890479116) (lf 1925315) (lf 1925315)) (node (lf 3522871) (lf 127555697737832) (lf 3522871) (lf 3522871))) (node (node (lf 7896026202252887867526) (lf 8264925057125391384604) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 68723839311925) (lf 122606552645652) (lf 68723839311925) (lf 68723839311925)) (node (lf 16040943787) (lf 7248314380) (lf 16040943787) (lf 16040943787)) (lf 3342697)) (node (node (lf 1318945) (lf 13691846696) (lf 1318945) (lf 1318945)) (node (lf 50033081278475) (lf 1044957720505810986) (lf 50033081278475) (lf 50033081278475)) (node (lf 2039929) (lf 8560054952304818077732) (lf 2039929) (lf 2039929)) (lf 819744752848519196))) (node (node (node (lf 4630585349) (lf 138552156905596) (lf 4630585349) (lf 4630585349)) (node (lf 1351139265865924644) (lf 1117005965339246656) (lf 1351139265865924644) (lf 1351139265865924644)) (node (lf 138003407790235) (lf 74774038609928) (lf 138003407790235) (lf 138003407790235)) (node (lf 3285391) (lf 8560181056392919564330) (lf 3285391) (lf 3285391))) (node (node (lf 5301739535) (lf 900805697581842456) (lf 5301739535) (lf 5301739535)) (node (lf 135802102669479) (lf 127558314950719) (lf 135802102669479) (lf 135802102669479)) (node (lf 15638241445) (lf 909817289648668684) (lf 15638241445) (lf 15638241445)) (node (lf 3260741) (lf 1044938474891575356) (lf 3260741) (lf 3260741))) (node (node (lf 828750302635278472) (lf 109961632284700) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 138551150149788) (lf 860278799299035172) (lf 138551150149788) (lf 138551150149788)) (node (lf 16175194319) (lf 90164517175316) (lf 16175194319) (lf 16175194319)) (lf 3424633)) (node (node (lf 303139) (lf 1008923970718318632) (lf 303139) (lf 303139)) (node (lf 5302214727) (lf 127555697705023) (lf 5302214727) (lf 5302214727)) (node (lf 8389615707) (lf 7305757420083579682852) (lf 8389615707) (lf 8389615707)) (lf 13423108136))) (node (node (node (lf 10134560903) (lf 1135030264486920288) (lf 10134560903) (lf 10134560903)) (node (lf 1966254) (lf 131955087179888) (lf 1966254) (lf 1966254)) (node (lf 1679517) (lf 7305676339897124077576) (lf 1679517) (lf 1679517)) (node (lf 3424537) (lf 846774593728774194) (lf 3424537) (lf 3424537))) (node (node (lf 1140957193) (lf 927825091357048856) (lf 1140957193) (lf 1140957193)) (node (lf 1116994424628740248) (lf 1044957718224109576) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 16577781959) (lf 93463052107788) (lf 16577781959) (lf 16577781959)) (lf 3293521)) (node (node (lf 1286173) (lf 1008918477186793500) (lf 1286173) (lf 1286173)) (node (lf 614467) (lf 122606553022500) (lf 614467) (lf 614467)) (node (lf 17248952553) (lf 97863783038996) (lf 17248952553) (lf 17248952553)) (lf 3539327)) (node (node (lf 125355399856260) (lf 112163609280564) (lf 125355399856260) (lf 125355399856260)) (node (lf 6510206993) (lf 122608163913788) (lf 6510206993) (lf 6510206993)) (node (lf 68727732084845) (lf 909817292467552292) (lf 68727732084845) (lf 68727732084845)) (lf 1008913530995081268))) (node (node (node (lf 9740061028098951421956) (lf 1116971880478474256) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 8929061900174174208146) (lf 1135030264822464608) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 843877) (lf 7453331357280361742344) (lf 843877) (lf 843877)) (node (lf 3424553) (lf 103366441992252) (lf 3424553) (lf 3424553))) (node (node (lf 10182728842672787832836) (lf 7896134288639582126104) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 138001260109979) (lf 105015977410572) (lf 138001260109979) (lf 138001260109979)) (node (lf 132506789388489) (lf 108863999754252) (lf 132506789388489) (lf 132506789388489)) (lf 3318163)) (node (node (lf 86441664369572614215221262) (lf 98960341893160) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 118211393167559) (lf 1004411579695415334) (lf 118211393167559) (lf 118211393167559)) (node (lf 13724918087124272316468) (lf 108858899480596) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 878300893584719896)) (node (node (lf 1035927981531652258) (lf 1008918478931623990) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 65426781003847) (lf 122608834936902) (lf 65426781003847) (lf 65426781003847)) (node (lf 2105583) (lf 1044936279760633894) (lf 2105583) (lf 2105583)) (lf 109963646361658))))) (node (node (node (node (node (lf 155653) (lf 13691543616) (lf 155653) (lf 155653)) (node (lf 57727112241161) (lf 927843783054721082) (lf 57727112241161) (lf 57727112241161)) (node (lf 14430036119) (lf 122609103437898) (lf 14430036119) (lf 14430036119)) (node (lf 2056415) (lf 846767996659007526) (lf 2056415) (lf 2056415))) (node (node (lf 110510650499205) (lf 918834389205827600) (lf 110510650499205) (lf 110510650499205)) (node (lf 64325524299827) (lf 1008919579919646798) (lf 64325524299827) (lf 64325524299827)) (node (lf 106994141370981130044981282) (lf 74772294172680) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440943) (lf 12348915780) (lf 3440943) (lf 3440943))) (node (node (lf 1237015) (lf 9150593950447406153752) (lf 1237015) (lf 1237015)) (node (lf 9224227823600260169882) (lf 122608834625548) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1080992019110461640) (lf 12348981260) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3514795)) (node (node (lf 1826977) (lf 112162400288808) (lf 1826977) (lf 1826977)) (node (lf 8486466157489772093634) (lf 122606687453222) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 8121147447) (lf 828753601907441700) (lf 8121147447) (lf 8121147447)) (lf 112163273506840))) (node (node (node (lf 1597575) (lf 117661435715670) (lf 1597575) (lf 1597575)) (node (lf 8633913991695749628042) (lf 123158724870208) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 2039961) (lf 101164196659208) (lf 2039961) (lf 2039961)) (node (lf 8657838145) (lf 1044936280029069354) (lf 8657838145) (lf 8657838145))) (node (node (lf 13624270987) (lf 1080976070419546128) (lf 13624270987) (lf 13624270987)) (node (lf 103366442524836) (lf 9150593980134220103758) (lf 103366442524836) (lf 103366442524836)) (node (lf 1876069) (lf 111055640625164) (lf 1876069) (lf 1876069)) (node (lf 3326269) (lf 103359596494908) (lf 3326269) (lf 3326269))) (node (node (lf 1261025489527685140) (lf 819740898383806492) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 8389107765) (lf 14966784020) (lf 8389107765) (lf 8389107765)) (node (lf 8389501035) (lf 108859436351500) (lf 8389501035) (lf 8389501035)) (lf 3441009)) (node (node (lf 2214797329) (lf 131954818023464) (lf 2214797329) (lf 2214797329)) (node (lf 120410416455883) (lf 846774592856358962) (lf 120410416455883) (lf 120410416455883)) (node (lf 16712130793) (lf 7305712384087305895972) (lf 16712130793) (lf 16712130793)) (lf 109964250284060))) (node (node (node (lf 4630683653) (lf 1117005968225271886) (lf 4630683653) (lf 4630683653)) (node (lf 11142328850567594819598) (lf 1008926169741606976) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 15101288605) (lf 738665110243147784) (lf 15101288605) (lf 15101288605)) (node (lf 3211529) (lf 93466273873962) (lf 3211529) (lf 3211529))) (node (node (lf 9731956871) (lf 83567179005976) (lf 9731956871) (lf 9731956871)) (node (lf 7010591510958326464662) (lf 1004396184519131144) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7047274567) (lf 101166210138124) (lf 7047274567) (lf 7047274567)) (node (lf 3227975) (lf 127550597431364) (lf 3227975) (lf 3227975))) (node (node (lf 6107389979) (lf 1080949679992602652) (lf 6107389979) (lf 6107389979)) (node (lf 1564859) (lf 801730900001177636) (lf 1564859) (lf 1564859)) (node (lf 16040911023) (lf 101166210138132) (lf 16040911023) (lf 16040911023)) (lf 3219847)) (node (node (lf 1368227) (lf 1135030259721961512) (lf 1368227) (lf 1368227)) (node (lf 61028197556295) (lf 103358656929852) (lf 61028197556295) (lf 61028197556295)) (node (lf 16980599027) (lf 891802890871013412) (lf 16980599027) (lf 16980599027)) (lf 837765199141748782))) (node (node (node (lf 11208417415) (lf 8264825971336519286800) (lf 11208417415) (lf 11208417415)) (node (lf 92487031301390908245950482) (lf 1008919579651211342) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 794719) (lf 6936777487219280986120) (lf 794719) (lf 794719)) (node (lf 3522845) (lf 891810590002561074) (lf 3522845) (lf 3522845))) (node (node (lf 1204243) (lf 112163609051160) (lf 1204243) (lf 1204243)) (node (lf 33539064487979) (lf 105014366601228) (lf 33539064487979) (lf 33539064487979)) (node (lf 66527500754985) (lf 93466273333260) (lf 66527500754985) (lf 66527500754985)) (lf 3293523)) (node (node (lf 10478020867438799962132) (lf 9150512887853136592924) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 178125514752004) (lf 122606553301028) (lf 178125514752004) (lf 178125514752004)) (node (lf 7852679219) (lf 111063023042580) (lf 7852679219) (lf 7852679219)) (lf 89619861864464)) (node (node (lf 30239321546759) (lf 927853685504589876) (lf 30239321546759) (lf 30239321546759)) (node (lf 184725470298128) (lf 122609103093828) (lf 184725470298128) (lf 184725470298128)) (node (lf 14020102025499227619388) (lf 765703200681836582) (lf 14020102025499227619388) (lf 14020102025499227619388)) (lf 109964250497078)))) (node (node (node (node (lf 155655) (lf 119857706909760) (lf 155655) (lf 155655)) (node (lf 1400875) (lf 1135009369000771642) (lf 1400875) (lf 1400875)) (node (lf 1761481) (lf 14966161490) (lf 1761481) (lf 1761481)) (node (lf 1958079) (lf 891803992932794406) (lf 1958079) (lf 1958079))) (node (node (lf 900799099506311300) (lf 1008885487811166224) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 33538661720085) (lf 981902380201885782) (lf 33538661720085) (lf 33538661720085)) (node (lf 1876163) (lf 909801898767892488) (lf 1876163) (lf 1876163)) (node (lf 3309875) (lf 108864000065606) (lf 3309875) (lf 3309875))) (node (node (lf 10268893331) (lf 109961632088092) (lf 10268893331) (lf 10268893331)) (node (lf 68723839311931) (lf 127558314950668) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925227) (lf 103359596429324) (lf 1925227) (lf 1925227)) (lf 3260771)) (node (node (lf 1826971) (lf 113254932676648) (lf 1826971) (lf 1826971)) (node (lf 8486466157489704943750) (lf 101166478778410) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16712130775) (lf 7453232293481722200100) (lf 16712130775) (lf 16712130775)) (lf 981874339165716504))) (node (node (node (lf 1335443) (lf 123158993305667) (lf 1335443) (lf 1335443)) (node (lf 4093992973) (lf 113263388508224) (lf 4093992973) (lf 4093992973)) (node (lf 1794139) (lf 909801896485683208) (lf 1794139) (lf 1794139)) (node (lf 17249018097) (lf 7305757423382114566186) (lf 17249018097) (lf 17249018097))) (node (node (lf 909820593553129611) (lf 8265105194513416765456) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 11437512784544503578662) (lf 9298167937122211463254) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 7047258149) (lf 747687700647411724) (lf 7047258149) (lf 7047258149)) (node (lf 3440961) (lf 8560181066288524214332) (lf 3440961) (lf 3440961))) (node (node (lf 101715094462601) (lf 900822190524940316) (lf 101715094462601) (lf 101715094462601)) (node (lf 103916399665309) (lf 122608834625556) (lf 103916399665309) (lf 103916399665309)) (node (lf 7449960527) (lf 127550597431308) (lf 7449960527) (lf 7449960527)) (lf 3195253)) (node (node (lf 6509830161) (lf 117661435084840) (lf 6509830161) (lf 6509830161)) (node (lf 8634058124478226456770) (lf 122607492759602) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 141303956185273) (lf 846777896021753892) (lf 141303956185273) (lf 141303956185273)) (lf 1008913529384468508))) (node (node (node (lf 1105927) (lf 1117010366271782998) (lf 1105927) (lf 1105927)) (node (lf 16040452267) (lf 1117024657037197376) (lf 16040452267) (lf 16040452267)) (node (lf 16980336845) (lf 6272640657369000624136) (lf 16980336845) (lf 16980336845)) (node (lf 3490065) (lf 1044936280565940274) (lf 3490065) (lf 3490065))) (node (node (lf 13892706443) (lf 1008889885857480728) (lf 13892706443) (lf 13892706443)) (node (lf 9076653868811560468630) (lf 846751503112175624) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6912794663) (lf 909818389160312844) (lf 6912794663) (lf 6912794663)) (node (lf 3195211) (lf 1044943972449714246) (lf 3195211) (lf 3195211))) (node (node (lf 14698127515) (lf 927851484870721564) (lf 14698127515) (lf 14698127515)) (node (lf 1441222253865320508) (lf 846766896274964516) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 62129856946281) (lf 101166478606356) (lf 62129856946281) (lf 62129856946281)) (lf 3506557)) (node (node (lf 3557105701) (lf 1008918478394753070) (lf 3557105701) (lf 3557105701)) (node (lf 113813078204559) (lf 1004413780195098684) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846315739) (lf 90167738662948) (lf 16846315739) (lf 16846315739)) (lf 1008913530592428078))) (node (node (node (lf 1122313) (lf 918820095554453520) (lf 1122313) (lf 1122313)) (node (lf 133602945179827) (lf 981902379933450326) (lf 133602945179827) (lf 133602945179827)) (node (lf 1843423) (lf 846777894142705672) (lf 1843423) (lf 1843423)) (node (lf 3490079) (lf 97864320385074) (lf 3490079) (lf 3490079))) (node (node (lf 5570453523) (lf 1135017067461705752) (lf 5570453523) (lf 5570453523)) (node (lf 103916399648923) (lf 122606686879756) (lf 103916399648923) (lf 103916399648923)) (node (lf 13282196222757368004648) (lf 891810587452260364) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3424599)) (node (node (lf 103364831715482) (lf 9298167905236374257692) (lf 103364831715482) (lf 103364831715482)) (node (lf 1630279) (lf 105015709843494) (lf 1630279) (lf 1630279)) (node (lf 16577880243) (lf 12348981268) (lf 16577880243) (lf 16577880243)) (lf 927820693310300176)) (node (node (lf 88858040197222780681601030) (lf 112163609296950) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 50033618214931) (lf 127558314950724) (lf 50033618214931) (lf 50033618214931)) (node (lf 140754468946108) (lf 828760199111524390) (lf 140754468946108) (lf 140754468946108)) (lf 963877534855512118)))) (node (node (node (node (lf 1106053) (lf 13691846819) (lf 1106053) (lf 1106053)) (node (lf 7181131819) (lf 1008918479200059450) (lf 7181131819) (lf 7181131819)) (node (lf 15101255833) (lf 127558314983528) (lf 15101255833) (lf 15101255833)) (node (lf 8658067569) (lf 6936777505910978658346) (lf 8658067569) (lf 8658067569))) (node (node (lf 1138699) (lf 981894679593959440) (lf 1138699) (lf 1138699)) (node (lf 11363716799950764785700) (lf 1008926176989413466) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 1892547) (lf 90162369560588) (lf 1892547) (lf 1892547)) (node (lf 3424567) (lf 111063023386698) (lf 3424567) (lf 3424567))) (node (node (lf 12282159251) (lf 1116978477548240924) (lf 12282159251) (lf 12282159251)) (node (lf 68723570860061) (lf 12818743308) (lf 68723570860061) (lf 68723570860061)) (node (lf 7449960523) (lf 108856349327372) (lf 7449960523) (lf 7449960523)) (lf 3211625)) (node (node (lf 1564815) (lf 131948912050216) (lf 1564815) (lf 1564815)) (node (lf 15638012041) (lf 122606955561002) (lf 15638012041) (lf 15638012041)) (node (lf 16577781943) (lf 6936741473815424745508) (lf 16577781943) (lf 16577781943)) (lf 1134996726496591896))) (node (node (node (lf 872488965) (lf 136353133387896) (lf 872488965) (lf 872488965)) (node (lf 7315365925) (lf 136353133035584) (lf 7315365925) (lf 7315365925)) (node (lf 16846119115) (lf 738665108095533064) (lf 16846119115) (lf 16846119115)) (node (lf 3187075) (lf 846770195682263082) (lf 3187075) (lf 3187075))) (node (node (lf 1946296333) (lf 702645107438092312) (lf 1946296333) (lf 1946296333)) (node (lf 101717107957911) (lf 14966784063) (lf 101717107957911) (lf 101717107957911)) (node (lf 7852564549) (lf 846766893925957644) (lf 7852564549) (lf 7852564549)) (node (lf 3178821) (lf 909830486070214716) (lf 3178821) (lf 3178821))) (node (node (lf 10805780617) (lf 8855274910680699322396) (lf 10805780617) (lf 10805780617)) (node (lf 103916332548252) (lf 14966161428) (lf 103916332548252) (lf 103916332548252)) (node (lf 110620845065368920025317422) (lf 801730896981164052) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3252619)) (node (node (lf 10805780625) (lf 138552156323880) (lf 10805780625) (lf 10805780625)) (node (lf 8634058124478159274122) (lf 14966784068) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2056315) (lf 1044936279626416164) (lf 2056315) (lf 2056315)) (lf 4295295011))) (node (node (node (lf 4764852231) (lf 1117015863829921888) (lf 4764852231) (lf 4764852231)) (node (lf 8781505959233624260750) (lf 117661436018774) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1843357) (lf 828755799051681800) (lf 1843357) (lf 1843357)) (node (lf 3293461) (lf 7305757427780161077298) (lf 3293461) (lf 3293461))) (node (node (lf 1187857) (lf 9297996766251510611992) (lf 1187857) (lf 1187857)) (node (lf 136901614280857) (lf 1004411577682149384) (lf 136901614280857) (lf 136901614280857)) (node (lf 15638257831) (lf 801734195516096524) (lf 15638257831) (lf 15638257831)) (lf 3211601)) (node (node (lf 14698111115) (lf 1135017067730141212) (lf 14698111115) (lf 14698111115)) (node (lf 1597507) (lf 1004411579561197604) (lf 1597507) (lf 1597507)) (node (lf 8657969261) (lf 101167015542804) (lf 8657969261) (lf 8657969261)) (lf 3408255)) (node (node (lf 125906229436549) (lf 112162266153012) (lf 125906229436549) (lf 125906229436549)) (node (lf 1071978770998018190) (lf 103361341284412) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16846119099) (lf 891802893958037540) (lf 16846119099) (lf 16846119099)) (lf 927840484519739427))) (node (node (node (lf 9740061023700435124228) (lf 109960826781712) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 6863008549520194945170) (lf 1008926176720978010) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1843297) (lf 101164197511176) (lf 1843297) (lf 1843297)) (node (lf 3326245) (lf 103366441713724) (lf 3326245) (lf 3326245))) (node (node (lf 15944596496403) (lf 1080976070956417048) (lf 15944596496403) (lf 15944596496403)) (node (lf 138001394393243) (lf 105015306240012) (lf 138001394393243) (lf 138001394393243)) (node (lf 132506789404873) (lf 97864319909900) (lf 132506789404873) (lf 132506789404873)) (lf 3391835)) (node (node (lf 516123) (lf 109962840096808) (lf 516123) (lf 516123)) (node (lf 12027664488512300269574) (lf 105014501081126) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 68727597867109) (lf 103361878130708) (lf 68727597867109) (lf 68727597867109)) (lf 1116982327450206224)) (node (node (lf 100617059360903) (lf 1080973873946427446) (lf 100617059360903) (lf 100617059360903)) (node (lf 12470512451469747699730) (lf 14966227012) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 115457138689183988937637950) (lf 101166210383910) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 1116992774085738550)))) (node (node (node (node (lf 1597573) (lf 123158725419104) (lf 1597573) (lf 1597573)) (node (lf 837765199679471754) (lf 9298239979323086733370) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 2040033) (lf 738665108095467528) (lf 2040033) (lf 2040033)) (node (lf 8658034785) (lf 846777896424407082) (lf 8658034785) (lf 8658034785))) (node (node (lf 5033271307) (lf 1135017066924834832) (lf 5033271307) (lf 5033271307)) (node (lf 103916265447589) (lf 1117024662674407536) (lf 103916265447589) (lf 103916265447589)) (node (lf 1925283) (lf 12348194828) (lf 1925283) (lf 1925283)) (node (lf 3359035) (lf 127555697803368) (lf 3359035) (lf 3359035))) (node (node (lf 1253401) (lf 6862999529118679597084) (lf 1253401) (lf 1253401)) (node (lf 4362575901) (lf 105014500835348) (lf 4362575901) (lf 4362575901)) (node (lf 16846250187) (lf 7785185292) (lf 16846250187) (lf 16846250187)) (lf 3244397)) (node (node (lf 2214830105) (lf 113263120072744) (lf 2214830105) (lf 2214830105)) (node (lf 58829174300683) (lf 105014769844266) (lf 58829174300683) (lf 58829174300683)) (node (lf 66528440393833) (lf 765702103854563364) (lf 66528440393833) (lf 66528440393833)) (lf 878301993364799516))) (node (node (node (lf 1409392645) (lf 963883580894396494) (lf 1409392645) (lf 1409392645)) (node (lf 1433647) (lf 1135020364117164096) (lf 1433647) (lf 1433647)) (node (lf 1126021967331803290) (lf 74774575480840) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3293443) (lf 891806191956049962) (lf 3293443) (lf 3293443))) (node (node (lf 5301723147) (lf 918820096091324440) (lf 5301723147) (lf 5301723147)) (node (lf 135802102669463) (lf 122604673400840) (lf 135802102669463) (lf 135802102669463)) (node (lf 15571132580) (lf 1044925280483049484) (lf 15571132580) (lf 15571132580)) (node (lf 3293509) (lf 1044938475428446268) (lf 3293509) (lf 3293509))) (node (node (lf 1269787) (lf 112160655540252) (lf 1269787) (lf 1269787)) (node (lf 532543) (lf 1004393987374891044) (lf 532543) (lf 532543)) (node (lf 16175194287) (lf 891802890870751252) (lf 16175194287) (lf 16175194287)) (lf 3449251)) (node (node (lf 319523) (lf 1008926169741606952) (lf 319523) (lf 319523)) (node (lf 7449731147) (lf 127556168122472) (lf 7449731147) (lf 7449731147)) (node (lf 8389615675) (lf 7453331372673524531236) (lf 8389615675) (lf 8389615675)) (lf 113260637044776))) (node (node (node (lf 11208302727) (lf 1135043458626453624) (lf 11208302727) (lf 11208302727)) (node (lf 16107552912) (lf 136353133691000) (lf 16107552912) (lf 16107552912)) (node (lf 2072733) (lf 7453250292487068925960) (lf 2072733) (lf 2072733)) (node (lf 3490073) (lf 846774594265645106) (lf 3490073) (lf 3490073))) (node (node (lf 10035172900632860393480) (lf 981868287690801176) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1116994424628740248) (lf 122604674187272) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 16577781927) (lf 891806189405683724) (lf 16577781927) (lf 16577781927)) (lf 3342673)) (node (node (lf 15944730714125) (lf 1080976071224852508) (lf 15944730714125) (lf 15944730714125)) (node (lf 680003) (lf 90167201751076) (lf 680003) (lf 680003)) (node (lf 140753663541480) (lf 97864319909908) (lf 140753663541480) (lf 140753663541480)) (lf 107212852977692)) (node (node (lf 1026919682161262724) (lf 927851486481334324) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 7583948817) (lf 108858027065412) (lf 7583948817) (lf 7583948817)) (node (lf 68727732084797) (lf 1044925280752042020) (lf 68727732084797) (lf 68727732084797)) (lf 1135014320561684532))) (node (node (node (lf 84122371432583) (lf 1134986279256391696) (lf 84122371432583) (lf 84122371432583)) (node (lf 8929061901273685835922) (lf 1117024662405972080) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 876647) (lf 846751502239760392) (lf 876647) (lf 876647)) (node (lf 3375405) (lf 108863999754308) (lf 3375405) (lf 3375405))) (node (node (lf 10182836931263069331474) (lf 8265105198911463276568) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 7010609527555859234970) (lf 122608163454988) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 136904835899593) (lf 111063023042572) (lf 136904835899593) (lf 136904835899593)) (lf 3375457)) (node (node (lf 1319067) (lf 109963242799144) (lf 1319067) (lf 1319067)) (node (lf 127007486189767) (lf 1004413778718703654) (lf 127007486189767) (lf 127007486189767)) (node (lf 13724936101522781798452) (lf 127550597431316) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 878301993096364056)) (node (node (lf 1035923583015338118) (lf 1080976072969682998) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 47834326425623) (lf 122608835002438) (lf 47834326425623) (lf 47834326425623)) (node (lf 2105567) (lf 101166210711590) (lf 2105567) (lf 2105567)) (lf 112162669617210))))) (node (node (node (node (node (lf 286725) (lf 13691805760) (lf 286725) (lf 286725)) (node (lf 57727112224777) (lf 1008908577555349562) (lf 57727112224777) (lf 57727112224777)) (node (lf 135804116066455) (lf 127550328922194) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023663) (lf 846767997195878438) (lf 2023663) (lf 2023663))) (node (node (lf 110511187370117) (lf 109960826978320) (lf 110511187370117) (lf 110511187370117)) (node (lf 29140480991253) (lf 1080977173957705806) (lf 29140480991253) (lf 29140480991253)) (node (lf 1892581) (lf 74774039003144) (lf 1892581) (lf 1892581)) (node (lf 3457327) (lf 12348981316) (lf 3457327) (lf 3457327))) (node (node (lf 3691192343) (lf 9298167903037351002136) (lf 3691192343) (lf 3691192343)) (node (lf 1548349) (lf 111063492804620) (lf 1548349) (lf 1548349)) (node (lf 1117020816129425608) (lf 103358656905228) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3539297)) (node (node (lf 1269911) (lf 102258876825640) (lf 1269911) (lf 1269911)) (node (lf 7896134315035445444742) (lf 105014501474342) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7986798679) (lf 6936723459416915230756) (lf 7986798679) (lf 7986798679)) (lf 927831143637172248))) (node (node (node (lf 1204363) (lf 117661435977814) (lf 1204363) (lf 1204363)) (node (lf 4093992997) (lf 131954818023488) (lf 4093992997) (lf 4093992997)) (node (lf 16711950537) (lf 846751500762972168) (lf 16711950537) (lf 16711950537)) (node (lf 17249050873) (lf 101166479147050) (lf 17249050873) (lf 17249050873))) (node (node (lf 11476885643) (lf 1117004867438575632) (lf 11476885643) (lf 11476885643)) (node (lf 1499191) (lf 8265123247394833252438) (lf 1499191) (lf 1499191)) (node (lf 7315726437) (lf 127550328307724) (lf 7315726437) (lf 7315726437)) (node (lf 3350935) (lf 1044938474622844988) (lf 3350935) (lf 3350935))) (node (node (lf 1261021641035644936) (lf 900819991501651996) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 68723570810909) (lf 105015977410580) (lf 68723570810909) (lf 68723570810909)) (node (lf 8389533805) (lf 1044946171204288524) (lf 8389533805) (lf 8389533805)) (lf 3482023)) (node (node (lf 4362346521) (lf 136352864600104) (lf 4362346521) (lf 4362346521)) (node (lf 129206509478091) (lf 1004406082942500914) (lf 129206509478091) (lf 129206509478091)) (node (lf 136905775456441) (lf 7453286336677250744356) (lf 136905775456441) (lf 136905775456441)) (lf 112163273539612))) (node (node (node (lf 4630814725) (lf 981902377450422358) (lf 4630814725) (lf 4630814725)) (node (lf 91277957943849737030778894) (lf 1080987063388209216) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1794253) (lf 7305649318299359805448) (lf 1794253) (lf 1794253)) (node (lf 3293449) (lf 101167015690290) (lf 3293449) (lf 3293449))) (node (node (lf 11745239183) (lf 109961363652632) (lf 11745239183) (lf 11745239183)) (node (lf 9076653869361651925158) (lf 101164197077000) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7047274535) (lf 846767993437601804) (lf 7047274535) (lf 7047274535)) (node (lf 3293511) (lf 127551134302276) (lf 3293511) (lf 3293511))) (node (node (lf 10537361555) (lf 1116978477548437532) (lf 10537361555) (lf 10537361555)) (node (lf 1564855) (lf 1004400584444756004) (lf 1564855) (lf 1564855)) (node (lf 16040714415) (lf 846767993437601812) (lf 16040714415) (lf 16040714415)) (lf 3375485)) (node (node (lf 1400995) (lf 1117024657037197352) (lf 1400995) (lf 1400995)) (node (lf 43435743043599) (lf 103360468910140) (lf 43435743043599) (lf 43435743043599)) (node (lf 16980599019) (lf 909817289648930852) (lf 16980599019) (lf 16980599019)) (lf 95668450885678))) (node (node (node (lf 13355901063) (lf 702640709391581200) (lf 13355901063) (lf 13355901063)) (node (lf 92487031319405306755432466) (lf 1080977173689270350) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 778331) (lf 801715505965973512) (lf 778331) (lf 778331)) (node (lf 3359007) (lf 1044932977064820786) (lf 3359007) (lf 3359007))) (node (node (lf 1812111379) (lf 927851484602286104) (lf 1812111379) (lf 1812111379)) (node (lf 94905178124558541550600218) (lf 90166329114636) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 66528037642281) (lf 101167015542796) (lf 66528037642281) (lf 66528037642281)) (lf 3342675)) (node (node (lf 10478020867438799962124) (lf 9298086840443081441308) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1459221259480481796) (lf 1004396186532397094) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7986896979) (lf 12348702740) (lf 7986896979) (lf 7986896979)) (lf 109962102702096)) (node (node (lf 56628540153895) (lf 1008918478797406260) (lf 56628540153895) (lf 56628540153895)) (node (lf 1513271053890732048) (lf 6376013892) (lf 1513271053890732048) (lf 1513271053890732048)) (node (lf 14020102025499227553852) (lf 7305676356389798494246) (lf 14020102025499227553852) (lf 14020102025499227553852)) (lf 112163273752630)))) (node (node (node (node (lf 286727) (lf 123156241842240) (lf 286727) (lf 286727)) (node (lf 3959808043) (lf 112163609329722) (lf 3959808043) (lf 3959808043)) (node (lf 2040023) (lf 7785406546) (lf 2040023) (lf 2040023)) (node (lf 9445859000902036996286) (lf 909818391442309158) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 900803497552822404) (lf 1116971880478670864) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 64325524299813) (lf 1008923977966157910) (lf 64325524299813) (lf 64325524299813)) (node (lf 1876131) (lf 74774575988744) (lf 1876131) (lf 1876131)) (node (lf 3326259) (lf 108864000131142) (lf 3326259) (lf 3326259))) (node (node (lf 10268893319) (lf 112160655343644) (lf 10268893319) (lf 10268893319)) (node (lf 4094124085) (lf 12818677772) (lf 4094124085) (lf 4094124085)) (node (lf 7449976939) (lf 1044938474622779404) (lf 7449976939) (lf 7449976939)) (lf 3309923)) (node (node (lf 1237135) (lf 117653516058664) (lf 1237135) (lf 1237135)) (node (lf 15638012103) (lf 122607895920682) (lf 15638012103) (lf 15638012103)) (node (lf 16712130743) (lf 747687705345048612) (lf 16712130743) (lf 16712130743)) (lf 1008895936929988632))) (node (node (node (lf 1597587) (lf 123158994116704) (lf 1597587) (lf 1597587)) (node (lf 7315365931) (lf 117661435084864) (lf 7315365931) (lf 7315365931)) (node (lf 50033349713947) (lf 1044909887320064008) (lf 50033349713947) (lf 50033349713947)) (node (lf 17248952545) (lf 7453331375972059414570) (lf 17248952545) (lf 17248952545))) (node (node (lf 15944059559947) (lf 8855401004873196158992) (lf 15944059559947) (lf 15944059559947)) (node (lf 11437512784544503578646) (lf 122604673818632) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 7852630117) (lf 765702099425329164) (lf 7852630117) (lf 7852630117)) (node (lf 3506497) (lf 891816087560699964) (lf 3506497) (lf 3506497))) (node (node (lf 10268893321) (lf 918836589034422300) (lf 10268893321) (lf 10268893321)) (node (lf 139100906021045) (lf 122609103093780) (lf 139100906021045) (lf 139100906021045)) (node (lf 7449960495) (lf 127551134302220) (lf 7449960495) (lf 7449960495)) (lf 3228021)) (node (node (lf 6510092321) (lf 123158993305640) (lf 6510092321) (lf 6510092321)) (node (lf 8043708269824413548682) (lf 122607492825138) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 17249018041) (lf 101166076166180) (lf 17249018041) (lf 17249018041)) (lf 1116999920441557020))) (node (node (node (lf 1006706695) (lf 1135024764781297750) (lf 1006706695) (lf 1006706695)) (node (lf 11745419407) (lf 1135039055815114816) (lf 11745419407) (lf 11745419407)) (node (lf 14698520733) (lf 828753600028393480) (lf 14698520733) (lf 14698520733)) (node (lf 3178773) (lf 101167016017970) (lf 3178773) (lf 3178773))) (node (node (lf 11745222791) (lf 8264925054926368129048) (lf 11745222791) (lf 11745222791)) (node (lf 101717107974297) (lf 1004406080123928584) (lf 101717107974297) (lf 101717107974297)) (node (lf 16040927463) (lf 1044926379994693644) (lf 16040927463) (lf 16040927463)) (node (lf 3244363) (lf 108859436662854) (lf 3244363) (lf 3244363))) (node (node (lf 12550627475) (lf 1008916278163537948) (lf 12550627475) (lf 12550627475)) (node (lf 11806492703664705601568) (lf 1004406082002976804) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7584211053) (lf 846770192460890132) (lf 7584211053) (lf 7584211053)) (lf 3539325)) (node (node (lf 2751766533) (lf 837768491032854580) (lf 2751766533) (lf 2751766533)) (node (lf 1071978770998051014) (lf 103360469024828) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16846315707) (lf 7453376408669798318116) (lf 16846315707) (lf 16846315707)) (lf 1135002774548742190))) (node (node (node (lf 13745036271623) (lf 8264843985735028801552) (lf 13745036271623) (lf 13745036271623)) (node (lf 133603213615283) (lf 1008923977697722454) (lf 133603213615283) (lf 133603213615283)) (node (lf 1827035) (lf 101164197117960) (lf 1827035) (lf 1827035)) (node (lf 3522847) (lf 103366441599036) (lf 3522847) (lf 3522847))) (node (node (lf 12013723795) (lf 927853683625541656) (lf 12013723795) (lf 12013723795)) (node (lf 138001394393267) (lf 105014769303564) (lf 138001394393267) (lf 138001394393267)) (node (lf 13282196226605860044840) (lf 909824986230177804) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3490135)) (node (node (lf 270363) (lf 9298239962830412316700) (lf 270363) (lf 270363)) (node (lf 56630687948871) (lf 122607895887910) (lf 56630687948871) (lf 56630687948871)) (node (lf 16846315699) (lf 103358656905236) (lf 16846315699) (lf 16846315699)) (lf 963859940119330832)) (node (node (lf 88859811084653856798556166) (lf 927851486615552054) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 63228026183699) (lf 7248535620) (lf 63228026183699) (lf 63228026183699)) (node (lf 1056891) (lf 6936777503711955402790) (lf 1056891) (lf 1056891)) (lf 981884785264377910)))) (node (node (node (node (lf 1138821) (lf 13691846851) (lf 1138821) (lf 1138821)) (node (lf 102816082649227) (lf 1080976073238118458) (lf 102816082649227) (lf 102816082649227)) (node (lf 16711868617) (lf 127558315049064) (lf 16711868617) (lf 16711868617)) (node (lf 8658067553) (lf 801734197663645738) (lf 8658067553) (lf 8658067553))) (node (node (lf 1006739467) (lf 1008916277358231568) (lf 1006739467) (lf 1006739467)) (node (lf 103916265447603) (lf 1080987069562355808) (lf 103916265447603) (lf 103916265447603)) (node (lf 1892515) (lf 91262015406092) (lf 1892515) (lf 1892515)) (node (lf 3473719) (lf 12348915794) (lf 3473719) (lf 3473719))) (node (node (lf 12282159239) (lf 1134992876326158364) (lf 12282159239) (lf 12282159239)) (node (lf 4362575925) (lf 14966226956) (lf 4362575925) (lf 4362575925)) (node (lf 7181262891) (lf 111055641018380) (lf 7181262891) (lf 7181262891)) (lf 3228009)) (node (node (lf 1826959) (lf 136347495432232) (lf 1826959) (lf 1826959)) (node (lf 127556839325832) (lf 1004411579963850794) (lf 127556839325832) (lf 127556839325832)) (node (lf 16577650871) (lf 765702101170208804) (lf 16577650871) (lf 16577650871)) (lf 1135014318682636312))) (node (node (node (lf 1409359877) (lf 136353133650040) (lf 1409359877) (lf 1409359877)) (node (lf 7315169293) (lf 138552156323904) (lf 7315169293) (lf 7315169293)) (node (lf 14698504347) (lf 101164196724744) (lf 14698504347) (lf 14698504347)) (node (lf 3219847) (lf 846770196219133994) (lf 3219847) (lf 3219847))) (node (node (lf 9887580933094851559428) (lf 6862891440528599253016) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 135802102669491) (lf 122608163479612) (lf 135802102669491) (lf 135802102669491)) (node (lf 7852564517) (lf 90164517175308) (lf 7852564517) (lf 7852564517)) (node (lf 3195205) (lf 909830486607085628) (lf 3195205) (lf 3195205))) (node (node (lf 12416458905) (lf 9150422815860589019164) (lf 12416458905) (lf 12416458905)) (node (lf 138551150198964) (lf 7785406484) (lf 138551150198964) (lf 138551150198964)) (node (lf 16175194347) (lf 101166075904020) (lf 16175194347) (lf 16175194347)) (lf 3375481)) (node (node (lf 15100813457) (lf 1117005965339246632) (lf 15100813457) (lf 15100813457)) (node (lf 1679562) (lf 122608835559494) (lf 1679562) (lf 1679562)) (node (lf 8389615731) (lf 101166076493860) (lf 8389615731) (lf 8389615731)) (lf 4496818216))) (node (node (node (lf 4765048839) (lf 1117015865977405536) (lf 4765048839) (lf 4765048839)) (node (lf 16174669969) (lf 119860459274330) (lf 16174669969) (lf 16174669969)) (node (lf 16980385949) (lf 6936741458422261956616) (lf 16980385949) (lf 16980385949)) (node (lf 3326229) (lf 846774591983943730) (lf 3326229) (lf 3326229))) (node (node (lf 9346855575561) (lf 109961363849240) (lf 9346855575561) (lf 9346855575561)) (node (lf 101717040857240) (lf 1004413776705437704) (lf 101717040857240) (lf 101717040857240)) (node (lf 16040911047) (lf 101166478606348) (lf 16040911047) (lf 16040911047)) (lf 3244369)) (node (node (lf 14698373275) (lf 927853683893977116) (lf 14698373275) (lf 14698373275)) (node (lf 565315) (lf 909817291058266148) (lf 565315) (lf 565315)) (node (lf 13577380161132323242088) (lf 846774590507466772) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3441023)) (node (node (lf 98967120789636) (lf 1080962874132135988) (lf 98967120789636) (lf 98967120789636)) (node (lf 8781650092016033906830) (lf 103361341546556) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9298289549712696230074) (lf 8560199067492894195748) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 963869282075574307))) (node (node (node (lf 9740061028098481635332) (lf 112159850037264) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 8929061901273753084066) (lf 1080987069293920352) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1585337444088922144) (lf 846751501300236296) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3162407) (lf 1044938479991849020) (lf 3162407) (lf 3162407))) (node (node (lf 29139004465171) (lf 1117004867975446552) (lf 29139004465171) (lf 29139004465171)) (node (lf 102816351084699) (lf 12819300364) (lf 102816351084699) (lf 102816351084699)) (node (lf 136904835915977) (lf 103366441533452) (lf 136904835915977) (lf 136904835915977)) (lf 3490139)) (node (node (lf 188431) (lf 112161863352360) (lf 188431) (lf 188431)) (node (lf 12027736546106338197510) (lf 91265841004582) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 68727597867061) (lf 7248314388) (lf 68727597867061) (lf 68727597867061)) (lf 734172511369134104)) (node (node (lf 127005875364007) (lf 927853685638807606) (lf 127005875364007) (lf 127005875364007)) (node (lf 12470512453668770955282) (lf 122608834723910) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 2105595) (lf 891813892429758502) (lf 2105595) (lf 2105595)) (lf 1135007172595253302)))) (node (node (node (node (lf 1138823) (lf 123158725681248) (lf 1138823) (lf 1138823)) (node (lf 1053944579064422562) (lf 9298276008120105762874) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1843353) (lf 747672307484426248) (lf 1843353) (lf 1843353)) (node (lf 8658034753) (lf 101166478819370) (lf 8658034753) (lf 8658034753))) (node (node (lf 2885804043) (lf 927853683088670736) (lf 2885804043) (lf 2885804043)) (node (lf 103366442524850) (lf 1135039061183922288) (lf 103366442524850) (lf 103366442524850)) (node (lf 1990851) (lf 103358119706636) (lf 1990851) (lf 1990851)) (node (lf 3391803) (lf 12348981356) (lf 3391803) (lf 3391803))) (node (node (lf 13745439023113) (lf 810733699129049116) (lf 13745439023113) (lf 13745439023113)) (node (lf 8389140541) (lf 122606686879764) (lf 8389140541) (lf 8389140541)) (node (lf 16846250155) (lf 909835981346619404) (lf 16846250155) (lf 16846250155)) (lf 3309933)) (node (node (lf 2214830097) (lf 117661166649384) (lf 2214830097) (lf 2214830097)) (node (lf 12175328519692063694914) (lf 122606955954218) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 70926621122665) (lf 765702104391434276) (lf 70926621122665) (lf 70926621122665)) (lf 837759151358033948))) (node (node (node (lf 2483134469) (lf 1008919577168183374) (lf 2483134469) (lf 2483134469)) (node (lf 61026049777679) (lf 981902372551442496) (lf 61026049777679) (lf 61026049777679)) (node (lf 1843419) (lf 6272631650169745866760) (lf 1843419) (lf 1843419)) (node (lf 3318163) (lf 8560199070791429079082) (lf 3318163) (lf 3318163))) (node (node (lf 5301723143) (lf 8264843990133075312664) (lf 5301723143) (lf 5301723143)) (node (lf 100617327796375) (lf 122604673466376) (lf 100617327796375) (lf 100617327796375)) (node (lf 1892455) (lf 90167201529868) (lf 1892455) (lf 1892455)) (node (lf 3342661) (lf 103361878523964) (lf 3342661) (lf 3342661))) (node (node (lf 3959660571) (lf 927827290380304412) (lf 3959660571) (lf 3959660571)) (node (lf 516155) (lf 860280998322323492) (lf 516155) (lf 516155)) (node (lf 16040943823) (lf 909817289648668692) (lf 16040943823) (lf 16040943823)) (lf 3506553)) (node (node (lf 352291) (lf 1117012562409111592) (lf 352291) (lf 352291)) (node (lf 5302214671) (lf 12348915775) (lf 5302214671) (lf 5302214671)) (node (lf 8255332411) (lf 8560136017098110894116) (lf 8255332411) (lf 8255332411)) (lf 123156241842216))) (node (node (node (lf 13355786375) (lf 5756068777307456864272) (lf 13355786375) (lf 13355786375)) (node (lf 1966224) (lf 138552156946556) (lf 1966224) (lf 1966224)) (node (lf 16980222109) (lf 8560054936911655288840) (lf 16980222109) (lf 16980222109)) (node (lf 3522841) (lf 97862038356018) (lf 3522841) (lf 3522841))) (node (node (lf 9731956873) (lf 1008889885857677336) (lf 9731956873) (lf 9731956873)) (node (lf 136351858475160) (lf 122604674252808) (lf 136351858475160) (lf 136351858475160)) (node (lf 15503777959) (lf 909820588183601164) (lf 15503777959) (lf 15503777959)) (lf 3162451)) (node (node (lf 18143888187405) (lf 1117004868243882012) (lf 18143888187405) (lf 18143888187405)) (node (lf 1630403) (lf 105014367191076) (lf 1630403) (lf 1630403)) (node (lf 1990771) (lf 103366441533460) (lf 1990771) (lf 1990771)) (lf 13691805731)) (node (node (lf 1026919682161262724) (lf 1008916279774150708) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 7584096273) (lf 122608834625604) (lf 7584096273) (lf 7584096273)) (node (lf 70926889558125) (lf 90167738990628) (lf 70926889558125) (lf 70926889558125)) (lf 837769597188259894))) (node (node (node (lf 110510650499207) (lf 900818891184701456) (lf 110510650499207) (lf 110510650499207)) (node (lf 1482805) (lf 1135039060915486832) (lf 1482805) (lf 1482805)) (node (lf 942183) (lf 8560136001704948105224) (lf 942183) (lf 942183)) (node (lf 3506477) (lf 111063023042628) (lf 3506477) (lf 3506477))) (node (node (lf 10182836929063844724740) (lf 8855401009271242670104) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9224227824150620029098) (lf 12818350092) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 136905372803273) (lf 12348702732) (lf 136905372803273) (lf 136905372803273)) (lf 3408225)) (node (node (lf 1319063) (lf 981883680853491752) (lf 1319063) (lf 1319063)) (node (lf 113812943986823) (lf 122606687240230) (lf 113812943986823) (lf 113812943986823)) (node (lf 13724936103172250566708) (lf 127551134302228) (lf 13724936103172250566708) (lf 13724936103172250566708)) (lf 837759151089598488)) (node (node (lf 1035927981061849222) (lf 8855446061760190873654) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12618104422856248672278) (lf 122609103159370) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2105535) (lf 846767993974652966) (lf 2105535) (lf 2105535)) (lf 963872585778118714))))))
set_option maxRecDepth 524288 in
private def p27751 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a9233ac6a70ce9192e353864a8c931a9c324468f8d4e1a3a31ec6fb0c791b6e37d86da8dcb1bec37246878e4e1a1a348c73d0d211bb639e86ec8e631d2c3a446f58e961bd234fc74b0d3d1c363a9870c8c831d4c32046f38ea61bca374c7530dd11a763a9869c8d271d4c34947238e461cc236bc7350dad1b3e39a86ce8a6b1d1429a46d58e8a1b52384c7430e1118ce3a186328dbf1d0c36f45f58eb617d2390c7550be91c463ac85f48e1f1d5c2fa470d8ea217d229ac7210a69121638684848e171c2c24247098e121212337c711090919b6387848482f719b40bd466b8cde05ea333c66b02f51906333817a80271904009463d8c7a004a31cc639002518ce319801285d30cfc17442e7867e0b9a218c46708610ffe23483fe880311a420043a386b60e8a1cfc35b073d0fde1ae83f688ef119423b4fa1838e3e827cbc1af1f2d3e361a28f8c9ee707147b94f7f838e3dfa7b7c3451edd3ce626f8f389f7718947954f0986ae3c22049c1c301253c7e1ac8f1e9dcf0d147734255869209520ecc1c303b10f5e23983d6843b071c10e4221838e088210fc1c7043d0ed61b083b4875f0d841d743ad86c20eb21e8c47307a10f3e23983ce87ab11cc1ea42c7868e0b1a165c34705950b361a382cc860b0d1418242ff868a0bfa17ec34505f907fe0e281fe83f707140fd4223838e088a13ac1c904e909e60e4827883f307140fc438b86be0e2a204c47108110b161a382c485930d1c164427d839209f213bc1c904ed09ee0e4827a844b071c112438d86be0e321c4c35f07110e161af8384870f0d7c1c343b186c20ec21d9c361076510f6237843c9db70d8476d4f9d86be3e727b2c1c71ec93c361a38f0c9def071477b4fb981d209947a681009f6f04947dac7010cb71cf432d41fd89be07f2334c66902f53ece022836a9f6304047d7cf5706d53eb607583688cf71cf433d4fab8d321bbe38286ee8d2b1cf434a41dd83f207ec00a848703b93ea62bd8fa786d63e9635e87329f4703a41b44fa18496028c1104f9f8caa1cca7cec06909be0e322e2c1c90b96171413e40cf819e032c0184f9b803a12340ed4f99892a00947994f9788ca189423b4f95838601247b9848703b53e4e0e184d50da200540ff4f9182aa030c0cc46658d661992797c1af1e5d3e3e0da813a9f1b172c17f4f8b89aa141a7c4c5390a6e128a7c3c34702220b1239dc73d0e753e1626a85029f0709947c0c68b0d690da61ab804501fe3d5c1b444dd8c523c9c26e84a29e5f119431284771e5e3b7a7bfc3610a42128a180c34506013df60be818702753dee024805d01153de60c2819302753dde26e8f729eeb00840454f7380ba07fa26ec4dd09b2183a132c1c104c93dc60d8813a9edf172c1804f278c523c9a7b6c7190c8f1bec3234f6b86be0e3c26983889ed334941dd8d2a9ecf071426a81fa86070d141814f658a4202ac1114f63837a01440f94f61895613b27afc5450a82128a7aec891016a252a7adc4ab06d10d9e02083668d7b1bec35e46558df619527acc55b0ab2183a7abc6bf0caf1a9c32b4f558c0617dc25d855c9ea7122424585d69dc3137c77043518c2e0cf40d7831f06a10d3e30c834e9ea30d5c1b3c4b106cd3d3e2b280e901fe09947a6c68b0c9d3d2e79a86270c1d3d261af847308e20e322d6c5a70b5a183a345c7430d153d1e0da8f458192038a7a1cdf5040236ba6e6cdcd096e12cc7644dcd9b9612bc6e642af86820aba7a0c03b06ce01cc79fc6450d6d3cae19e8f2a9e7b00ec1b34f3b86be018c069838c83fb0714034825103f93ce61598ee09e6f1aa4340c7530d0106560c1819501c519863a586609e6b171c2e284a29e6707140fe4ee1838a3b82798c14108650f4e23980d307a53cbe35787038e0a1c0a796c3411e5706bc1a94f29868a174c793c5370c1d3c9623783450baa183a791c28b01d20402790c4ad03a53c7e266805706f13c760538497092a1244112814f00613c6e03a86710c8b1d143224f198b96183a78bc6e90ea6196278ac6350d690d8e1ab836286d70d5c1b54f138d721c7639a871c9e23123c24482209e1f178c2be463b8c761cc42be4f0d8b2e04641644f0b891e122c14d82eb04f51b2e36587430d693c2625a804506d53c1e07581009e0b068c0bd84770cce1d4c37e4f0386ba158c07583f68ca71c8c3294f018212160c09485a31dff1974382873e9dfb0e540484efb8682041c2c282b10b461a4c3a98736812712ec0ec4091812600540484ef98b4a16ac3074ef586c23bd277bc4d5057201940ff4ef58a4202ac1d84eed9aea0a746b64ee78ba60bfa003c007000a3bd233bceed0ced0f4e2a383d2801300240018ee69deb15941324ef388e60f4a363c6fb0d8d1b063a186ca8c6b18d43604ef1800e000426381ee9ddf1b04776c7430e251b0e36186cc9dd7044c0cc46e38c761b8a774c00900021c5626283768c6f18dc38a46c38c6e1b0a773c51107411b4625d81da83af070c0eb463f8c7e1b420edc1c303b53b963a1867683bf070c0ef4ee3898e13b2087c117022a00c2086c10f021a00c2770c06903fd1d1e34e87530e8d3b7e19e83509dbb02d406e4edb829205341d94ed99cee154c73c4ed794b20f7c448436586ae0d9261aced7186a00d401c8c94986b3b5c61a803f18353b5e01b803d0086307276ac1af069d) (q (ReplayFast.packedGroup 6 0x3cca854c22918c1429e2698388a14b09ec851c499044542861758f648dcb1b94346509f8c0e157284ec29102c63c1a84dc5210765426604b817a826304dc0988198a12f09241105095813a14441d0504b898a014c1bb4ff585223c3c0b187330caa3c1a7c1c2b303fd2c56263902e8dcf1b9c587c65701fd2c1e30085f90bd92bfe2cb904a95eb00fc01c8c2895df1c8c570c2670df60c542be427595ca2bfc13a8af515c22c5414380e90972011c1ab8aeb068a0d242b28b0f1fea074c1158aef160e0874288809506d642447c15093a1121682848c1bd03ca079c31e508fa0061904354501183424042846c0ed0ad60fda845cb750e2142263588740a10f099c347866ea10b187c2d087410d620d4a840c61f06a52c2618f892a84ef03a402280ff1e9a099213ac27504ee2b9257dc6330c9d09de1a2834704ee2c5414d8b0f21022bfc570827f16122bec78787330d7a3c22841cee503dd420658a84b515fd09d657b8345068e0d24587823504562bec5778297043a009c13a4f0f8ac63c3a32fc65f02512cee262805309d601d41ee837695d718342ff8aeb167541fe262907d8aa613aa774c0750d873db42754009877600243618ee8960f2bbc8028b06a0f71314275507980760dac79f8074a0ef1b1c336506d802a076a834c34904b141960238ff503a540161a28349044b1484055822496e3144c3844aeb96e22baa5c3c0eb0ac60fd25c1c4ad200a1c9a5bac46b018205ea5b8c34706923d9a1b9c4c506e52db602f838a96770d248344aeb97062bac8368b3a95d72bac5b64b69843e087458ec489002e076a575d065053a0a645b88b8716d22c745758b7502c60d5c37d86530d760d9c5c142db8b360b6a83ac4c520e7014c1bc5071808e414a837c56b01da0fd2836c23715d509de13b8275091600640ef506b8aca15ea834c55d04b53eae7d58400a0cb41941a38b6d20cf109416b5065868e0b645b65063868e0d2402e81f8867f0cfc2de870c8d271a4c35448998d6217d2449c899112629941ee889691270f7c1ec88929133226453383db14ed15b62b7856ca0c316f42f3407780a200ec03b905f9e7e0d9232ec583021218740d481250cb21974374873f0802168c1b6905d89c60e5a0a4c0c3018a00c20a3c149028e416e041807d006141663a58fd19fa20d4a82bc595059941562c4810b05610ffe084858307fd414e25c836a82cf0c540b34a7d821e00c413582c894d329f41ec8a68a0a30f644a8504f820e1614158504d89ce3a6a825c119081141260d48128a08f160c2d05045820e04244fc5043834e410618d834ea07f0d140a58198a02b034429d9014a07b052c181503b87b628ea81cc54701a60f52814c10b20513fae184820f1fd540de173869f0d55090e79b8242a06b29e444d83db14d140c681888a6a067052c7b7503195320f7c54e450b83123e8418145098a12121c2854699821616240bd8699055d40be02881f0a05b147c111502b8b76179a34dc69b0be940a62c482aea04f042c2c48f308ccb05440cc4167827e16f43328166a04b192c35f50239f960daa810c6370d6d407e79e808aa03b0c74808501b8cb61ab41a9501983423e44801501783ae076400b8f10a02b0dfc1ea50138dea1bfa808cedf02ce198c3574ff59fea0daa807c1f504e200c2800c13f200140360a381490061400618a9000a017041c094500983320afc12a456d8ada183a803c5330485401627686718c6e19c2801c321069d40062de82e69dd711c47754fff8c323ff676f85e71ff71cc43554ff98e1e1bb42004ff783a63fd633a86be9fe7063c09d4ff19dbe3f240944fef821e0b2a7f6c5d508791d3e08882c88ccb179c332874e9fd705142e182e69fd304441654fe789aa3f9602e8f3282df05bc1734fe38a7a15727f0c4d51e653f7e09c80909fbb04240944fdb89be0e2a7ecc18901c53f5e0a085bb08651be61d283d28cbf197c37c4fd583423f4e3118ede9fa319343574fcf871e15727e6c13f02cd1bde31286f68e531ac43944fcb8c661ad27adc0491eb53f2632e86ae9f8f3cf40464fc58a6609127e1c6e30d7510c62dd84309f83152c12f4fbf8e621c827dec7310dfd1d6608487589f231abc3818f969eef1af43364f5b8976077a7a7c6410df93d061c683969e7b016402d81988c7b18f43364f3182f61c42796c53b07a93c9e00f808a9e4712d47d444858e461212790c1e31b093c1629d855c9dbb01240eb4ed58c2e11da3adc70308ed1d6632d812889bb071426e475788ca3c123aac1c51eed1d4e0e08f4e8ea30d5c7a0474b833e3b723a4c46f1f211d1601d8f5a8e87171c793434f867a0d3a39ec3571e791cd62338f308e2b0d6438a472783763c82382c6251e591bee0228f2286a70cf41a942438686090a1b9c35906e50de61ac837885630d0415841f1837a07c20f7c1bd03dd07b60de81ec83e706f40f94245868609121d0c35b07410ab61a082ac848f0d0c1234241868609020e9c1bb03a5099e0e0826684c7070413146f7867a3b521a6c33d06990d2e19e834a8d6701141b243f586ba0fd21bac35906e90dde1ac837687e30d741f843f386ba0fca219c467086519ae359866a8d631acc358469b8d661a6a32fc6b30cbd05ee382817a8cc71c1433146a78e0a1bda326c7050c991976382865c80271a9c00946a58d4e) (ReplayFast.packedGroup 6 0x138c33985dc91fb11c423988fc8ce7130c5618039040e12b45b581d30ce61af45cd8b72975315ac13283f520aa16247d54b9b88e611c47ce84c315862b541ae874517bd2dce2618ac3040e00e425681d30ce61af41b58b7896d70a4c3534b0585660b6256dc47108e62dca4bcc23717f5259e2a98bfa8e1f03ac56a44c38d4e182447f84c28c13158c56a44c389c617745b78b7b00ba1a9c3048b550e1e1a2c14984c312f207e2387c4a90d6a259c021836b17bd182630484870d1b01240ed46098c121c3c2bd460995b62dec02e81930c12098434682c903fd2ae634581c10e12099c28690b08d1b2b6c5bd8f7312ce1a9c14586a709522dec2b284c30d1a1af47d98bde92f32c141248229172d259e27185dc8e1f2dbc56d90ce855b131426384e3055a177655d8b04855b131426386a717ee0ab413f84bf05260a2c5cd857b0bba00540eb45dd9e923e0c5bd457b88e211cc5b542ad855a259a272c0eb07ea03fc1fb857b0afa04242cf85bb1ff10ab626284c7055a1a9a261c2a705662ea40748264855b43440228ff7173613142638bf70986130423d847f097e3ea42cf84e5055a2dec7a488ff009a2b0c83c80db16090ab6022836b0d761c8c2be8fa9156611c423184731f3a1774387869512fe2ea41568299056625e24bfc04506d61ad434580e904ca413c1b445dd88e611c47ce846f0b7617744bf829d17952ace238847315723e745594ff788f611fc7fb50d189c63dd27fbcfa906d613947fb50cf96f601747c150cd808603fa5b9cbcb1f3a2dca865c6b90e3a14a25b5cba91f3a2daa5fbc4c7098a2dba56ac47108e62dfc7ce8bf6958711c42398ad51f3a2b0a5b7c47108e62edc7ce8b6e960b11c42398b04a1933b9432150c18afa011c7d34b9b88e211cc5cd4b71837e129c5b84fb784f20c127c8cfc91dbd3dd655d8ae29e9f0a740eb4b2181da15ac8434abb9576430c59082311669305e810836a982b08c45ca4c098ac615ea601c3bb01ad2fe62638051040a07ba5f6c4ab06d52e6e26384c516672cf47ce8b54965f06bc3128f9106a52aee0508b2f15762cac255804106d61ad436083bb212a2cd21f7c63307de1c22586c3b708c12aee050847308e22cb47ce8b1f11fe2afc5958b3909520144102803506d61afc32480db00e90fb61f683710c6523fe238847311fd2a8e255820709d929c603880b692cf11c423984c7098a23f65bc8f9d17bd1ec61b683968f57017404746e1970a3e745fd46a788e211cc5c48f9d17f9145632580b6886718dc274442f80323dd21eec73b0e1d0f2653783d914e1035e02b84cd06ed02865f688fd182e12d41ee836b0d761c8c3708c090ac62ccc07583c90af215ec07c82910142177c60a40a186d61ad436f83f50d7e16ec1ab80d708b610bc5518c03161a0f74084864b157611b42318473014202743d5896b12c618cc210837121922fe2217c42f1546300a06bc5bb07ba04243258abb08c62c3406b81a908ee028437f842f0e62300c5cd85e681af11b454c842114b102860d484770e021bf432d86f30c8204a421980a101ae02da1e4c3dd182e30242b184b506d61ad436f8b3301d60fd408486e106ae2aec2368583079215dc07c8aa3180610bc28a86a70dc706a486046a7953611744ad451588da118c239845908b625b44b387b10352187423b80bd1e9d0f261ee8563096a0dac35a86df01d60fd42c181090d761c8c35f86570d822aec2318f070afa06742dd86130b46050439f87370d4e05ec386873501420f2428a83a08dc3302460b84b506d61ad436f856307ee03ac59946cf821206a430b8fb708ed0fae2cd842a8007144437086e30d9e1aec1d180031ea10f765518c0307ba027458643dd87d61ad43608c151546300c28883a307ba3022864c47108e63e741c38b81009a06f40094adb80be3d221f5cc15219a2fb21eecc1517da0f741f683eb21922b6c86586b5219b23f47a850cb982a2fb42588aa3180614441ad847108e61b041d083bb17f23e7402f8b811e9206f425f8708a19330545f684b11546300c288835b08e211cc01d873d0d6a1b041d083bb17f23e745c081bd218f014431950c58c761aea5cdd0c317352c3e58786be95472c348618aa2973708c45cd50c388de11cc534c0ab0a420ed21feca6914f10f161fe83fb078e0f1479840bf87b223d205ec0bd017e18ca860c61d08ee1c0439d85a2a17f0bac19b500785d60cd203bc20100ed3e7e07f8f2b9f3e15f2551cb9b046230524fcc0c1200d23fe1c890b691fb011459948fb853a0cea457cf5701f50f7685f83dc915b18947958243818214cc12148ab8b0a27e21eec8fb032e11c40c2847307ba22ac55183db14e223f445748ab832e11c40c2847307b20f7c53088fd11550f760cb846d08e206142398aa115520f7453788ad11fb022407148fb88da11c423988fb11fa42fc1ec88fea17f182c2fe855c9ff73fec2f250bd85660b5a85dc0eb16152bbe2b280e906d61ad435f86bb0d16195c57750b9853a0762582cb051f3a2bb285bc05f070d42d62ea815706052346190831511a1001e25a872b0e661a2c35e800706d53ff630c85bb1ff915a62b485bd04cd3f6e0348fda9edf0cbc7b75051a0a2253278cc6291e313d367a68266a16740842754fd982fa3f62858c2e3044542be02b81eea15b16c428350ab8492))) (q (q (ReplayFast.packedGroup 6 0xc028b5c58521e545a61ef8a3280d70dfc0354a178c26292a473c8e711d127f6519895d142e27f4185810722094486306860b01de44828b3d1051e5e1e3a4b0c943140e0c54525492fa2ce2584186892ea2cf40641858a18921340644845165861a24b28b1c4d70719458606483d08e8b39cc3a28e70a2bf187430f8a46a1e7187c87950f58c3e43d28aec1af034606a445c515b804e09ea8acc4d70709455e5278945062a28224f8c109020e27c28aac8df033a250a8a9ca3314620f645165151896241e28a7c51907612e5e5cb8876a29b018c1c4514b8a3608828a4c4190719451e0538198a27f0a6c1824f6f84d23dbc5bac18705911d1e29b821f04420cbc053913e8d13005c11045c183120c122dfc1c70392203487d87f8890b1d1c8304247803e0e220f4c585068603045ba86890e7e1c4412390e50b4216fc2e081e9095212128a2c51b043d1bbe37786ae91cf0f64473416581f20c640ce8edf0d5a1abc32d866302c9450e30686030c16181c7c484dd038e072489e411785920b1c08b8f32a28342ac18046618c2e03e4330513da27a0b32849d0430aee424a89fc5370c060c0418181c904de08840158f8896430704590513d830e0c120a5c14b065a09a418046ff838a07241634661833a11dc38086ff0cb619840b2c165024944ee30185fb066617b289cc29b0bd944de26785028a7f150c29f513582ae0ce2867c29d219d44ce13682c890d3068c43451318146088278bcf17209144be0848ff09f7f3efc815434f863e0d3a3d8c06d0f61415608c82cc972f11d45cb469b8c3a271a2c4c3410b121a6c82a4ad583662b52896cf17025144ae1348f6ea25309a47b7818705990abe08382ae9f9b0c447e651278b06100239cc7310e711216242857ca24b3e741cb5123872e105c7ce4f6d80a63db483d4f918c323fc2093c1a701f20c647c88126a24303c40cc511f87f210aa88ec0eb07e9446e023803f1a35446608c82caa22f011c0e95115807200fc6185113a0e23b0a857c4cd215d1bd637a86aaa22316c425e510f8b6214220b9c395011d05c617582a08257180c2fd85ec824f04ac0b8812682cb05cc0b2510da1f201a42a38b66a21740841b1510985d60ce2883c4090855441630f8ff084ef159413b510380ca07fa880c3f902353fc60d38ff0a1ff0a7476e48998b76226287ec52714bd43ee0ab8304a1f301a47994f3f9e7e01ea87bc05120f119de2638bf90cee13aa349c61f034e1a4a87ac1a721e73b7c878d0890b4543be0338405071543b630985770b4143ae11090e9802e007c0474f318b0a041c798405b80ba016c166470d8b761c32363c6790d8e3c7a349d04f0d263b7a873c2f104453db67b68074a1cb16142d150e381d618ca853c39300be429a1eec3dd0b451c9639d8724a1c31af45cd50df95f6040286ec03b00a22fe4864d0c900e9436e0d9816ca1b301142b28f22a1af08f45fc50d580be0e22778c4c709d61c4c38c8ee50d7a3bc41b550d38aca03a413350d1a1660daa4ccc9990652242a867c299060142fe07486a6a163007c11050ab814e0882590c35d164141660d590588d3311a434c500f8392403a83ec4a720f942761488f0e9feb12bc7fa4755a0c61d523a9c28b0ea541fe0d18476a08f12ac7d94f19868a3c6280ec03d2139400e020836a9ff3129c83f4b7586862dd20eec1c303b93fde30e8efa9f570c747ea4b15840a2c5257ac04715e93ea60d0900286cf0d5c1b34f4980921b425c0c0c91e59003e0078b8097ef0cdc19d8bbd82960c125d4c01b003a3e225cdc4ab0e792e5e4d583db135d2e1626784d10c1d2df626a90aa855f16141574a6394ea22541ed8a6296f7181c30185711f112dce033838696d714641da4b6789ae0e225a3c06303312cce0d980c503312bc616881fa95d7131c0f74adb95d6080c5de4ad588e603240cc478b834e04923c4c7890f16128a42fc1a10356069c42f453f8a7e128a561c1a30c4a40723a4c0a9086e0eca332c1b50e92416c2378664956706cc7a248fd8c3a411a3a2c3bb150d1c3e60290c3173d1a9e2b282648ce70a4c1458b468c1303ac0748baa8bbb08ac578459d84920bac7f28491043d15ee374873689cb108c045400f970a2dfc2618b7909c61394255836b0d6a2e242b1857b16fa18d41ac82ad0a221c2400783bb0e2915ee2618359055a430c5b38b7117090fae08e83ea89cb01147ba44c3898612a435344c395aa23f42618ac309c63dd438784e50af62ccc35344e591fa0d5c2618ac30e8a1adc36a86bb0e461afc32b86b50dbe138c7ba870f006e2acc23186a70c120fd41fb8b7b0242047c2ee8fa91e0e167c2ce814109ca100437886e90cd61bf42a880d908ee0fa22eec5dd0dc2130c56184e31eea2dbc14c8b6b0c1211cc2388f9d11fa0d5c3a286b5055a0a4456d867316e22dcc5b3845d217d2dee30488fd06ae130c56187450d7e195c2718f750e1e00dc1b480fb04fe0a440ad8adb0ce62dce239847116d63e7447e835709862b0c3a286b5055a2dc48038b6696d723f41ab84c315861d1435a84e30bba1b847ba870f03860ab45bd86a715aa158c599857b16d60da413f8b6f056607743398b7104922e5a5b5cb7b0bba1b8408e8b6f053242f2599c3570e8a1ad436f868b05160da408f8ba88dc311c42398b328ce711c423986e08bbb) (ReplayFast.packedGroup 6 0x24a68cd842a924b12e4832491b995a08b46c1491980ae07ca2bfc4b5008a3e9c2bf47b7905e2cbc4034007800e15f23dad1d913611c968f891e48483477c16f41e988a6287c2ac824103d214f429c8a1b1f1e234c30185fb0c0e441c21585ed08b2443488c8307232623945108b2f139a27ec54c84dd83c61a4a120c453143e14f4120855923c20b3c26c91dd03d2180c2fd84dd060e17b2120ca1f0ab207a450f853d0c0617ec50d91e10bda4774183824109bb46ec8c942418a7a14e4303910d15e2441a0f4c42308ba287c4b18a1b08a6180c303860d0c163d642fd84dd0bda090429e84d911a625c429d85d904fe14ac19791450e4a07a48d6913923aa47b20f4c981132e25cc46287b70f6a261c4c9898d020e1874107813f08ca07a2392c53d065e451418384d91e5e1c9489c91ed23ee47cc22c89ae8e4b14f48a284d908b2478a120c6030bf617b429e88d312e214ec2958307065e467c3928925128e24ac45c89190b0a041c10782408e4b467c79787251236078c49444dd8c06181c306860b1eb214f429c9133022e0b2c26e91390979258e4b191e788420b7a8f1cf2f135e46ee8ed91be92c7180c50f86070c1a182c7ac8a1b23751c96797834b12c6246c35480c10e49477e30185fb0c0e0b3414b85eca377180c2fd86070bda46ec8f1519f92222cbc4855199836e3d124d6c8c9021226b226cc4d903f51ca63948fea9e3709a47c64a1f88a6287c8f08f1b233e46648cb825b23d608f406a91ef23ab47cc8fb519f899e12ec28251999e3604ac1839192a31f14442898e22943f287c8c7919723d647a48ca918d23e1464e4c48f2f1345463e50f91eb232e09fc8c9919501aa463a8c9ca1f23d6479250fca1f232646648cb91eb0b62476a8c9ca1f0b62475430185fb0bda0c1c8cc827f01aa465c8f59193233d476e8ca918d23be37a28ebc23319c5466678d825b0a8e031c07181b7143e46642d891da9e373c6c8eb825b018e47ac8cb91e701c606dc8fa91f723e6108489b51f7984a08c462a51f3a3ee08148f951f79c4a08c468051f584b604ac1838547233e11648ec4f1ba3ce475c06a919723d609fc78d8c41046e309278dd1f11e3647ce6f082311989463e8c791f19b2608c465951e7a3d6479a8f7cc731bfa3a1486e8e9aa26f12ec89b51e7a3ce475c89c919723db340c6398e271bfa3a146b58e4f1d3e408e01a81bf013601441ab80e9096a408a89cc6030bf644e28f3d1e723d7093412d51e99b6e31cc1008dfca3cf475c8f2cdb71a0608a4713518d846e46328c7c237231d478e14b82cca3c3180c2fd829d0bd9477630185fb23b9365611882391b29477e11891c4a3bb451419785eca3b7465c8df5195a3b646528c6c2012319476e1188237187d47664d783d91355475e2108a1fa32e181c50f812aa37f46fc7088ddd040232428dfd1bf1896080c62951bf840e46fa50fca1b052e096c16680c723a20b7a503cc6d1be6081473b424183c60902499c933140d244e18e89128e531ca450f51d5836e096c06380e2a3a7264c18e8910a3a306d407151cf93120c7448648eb91ce23aa511ca2314b5473611982271985472e65e8201199d472616f91aca1930144864463d80ae18f28e3cc1f040630ba8e2ccbd040a32b28dcd1b905bd470e25a8368a383375c1028d8ca37f363c1028ddca37b0a948dcc2b3054546b68dc8c41235a31c28ddc1fd072d46e68dc8d85040a36d28dcc207040237ea8dbc4b1095637728dac4ad096612e476251b389b23cca8d8c4d904a23cca8d7c635180546b61018c4e9707131c1018b82a35700ec79150dd840a4372633c5630aca319a8d4cdfd045637828d3c0530ea146261009188a34b15942be4c5f98be080c62651a38ac615f28d0d1a118fe310c1018c50a34346846df82051b0d468610082071c053e6636583a09e37080478d44dd8c1a180c30586071f3213728cfc9c11e5e26527afc12b052e3d7a8cec12b052e16c47afc29d22de12f47af519b85be0a5c82a5199934a26741ec89a2a32f094412d4de99bd208141038d829bd3366c1008de8a32b30841158c1ca327464c11b82310aa6366a8c9d1910456463c61051918aa632f28c7cf1b231b08ac661518b8452390a854cc312152312a8c4c05103a53c6e02884b303a700e478d81d29e7f1cf401d8f3ea2430724890518780a60144665518580a6014470651838ac646060228f22a2ff12cc0e9517d89623732503ca07128545ee62a822b1881455670f822b1b5d233e797834b0d5a1aa432d869d0252233a496c92d12760c44500497192e24552503c311140d24b618e8309125945e60d0916aa2ef3a6c8aec2371b6927f64fe88f4a2ab45748aa51759a1e08dc6df51739a2238d41148dc0a2e3069c2c190f2a0530c741848934955306bc0d388e893ff2aa481489fe8d0f28943438a26a2df180c30385709fd7188c1a94a2387b2294a4f7c3d913dd1c9634082448d0f0f64511424185621a1c12045578e4a155a499c31d061224ca50fc6230aad234e2fd86070b65233e46789011fd6234a50dc17f031e038a4b8d15d034e068445f496d92da0c34190893292db286c185896c926f25c41868321126d25c64b8830b143d45b61ed8a22942f422487641f180ae07c2242c48520011a5e30f8a168d0f1a1c34b5121a24200c25bac26916ea)) (q (ReplayFast.packedGroup 6 0x2ac5ee84c7212e2dda5eed07d040a2ddc5d9c2491e252d861c8805f16c22eca1b9c3f317de2c642a9846b08ca2f741b98be707c12c662548b1897df0fcc2548bef06c61ad436f83f118152f9e36b86c496c304e45f94b4d80be2d325a2c6d50d992b9e316855c882b2b9c5f78b01082a0edc5a284bd17d611ac2328bef0aa60f84369863506e62f747728489090e2d845688231172602ac110823d04922fe45bb4b6180922d5e02f8391169b2db4208808e9683035406d8ad100922d025a2c4bb046e2d4220acae707e61194235841507c61b4c36f83f117cd10565738bef08d6119406a80db15a210545f584bd0aa601241f086d30c6a0dcc5ee8b41872244ca20ac0db15a2035423484651682295452c841501212d0606d839515a12c66607846b08ca154c1f04a6d88ce11a42328a6d08362a9a588c46b08d21194530841b15412b9e57383f3094a11ac2328b1100823f0c58c836a96232c445734b198d6e1b541f0855318152c46252846b08ca2c442a98c0f07c12b9e1f984a515ce0d8c35a86df07e2301a573c4a515ce1ad41b14ae796c21b041cf84bb094a3f045ab8b1922fe2b9c5a0823916992d0678486bf0cae02d411886fb168242845a24fc1a3e23f048ce4b61894a2d840238fc318152d865b08c12a3e30354252917e9f870dac7e183f096c312ec5b0517f88d611941f18c0f9f8a0d8a5f9c049011d2cde149917e87e3158c233846907e10e7e23584670a220e7a1f9c3f317e50dce235846906e50fce59b8c0f008a0d947e1846708d203ac1f951ed8c5e3c128cec46b08ca4672132c56b04c90e8e28883a2a3d700d403a51e38092017404651e1912229641ed8a52a3bf0d1c2c7860ea13702ac84d51d980d247628eec4f909e6128a8ecc4df071140b6179902ca36f12442448506a33f243403888ba9fbf0e547ef519da0e23f141f05197853a024a8c9c4d503fd449e0ce819f10c53f3e472889100e2266a7e4c3e91f8b1b5c35c4eef8b960c1276dc4ff0ab92e760608fc496bf1ab437684fd07b641ec77787149693160c2d142d385a63fa259fc07120922b967e48fba89fb042489344f789ee13f479a45c786f640e2203cf4901c501ee22f807a84eb103c283407b8a7618a42ae80c917022acc03d853b1de611cc31484d316da09d40d9840721b617b42e38eda880f17a40b4860f080e066213acf49200a2b9413a8b3f046e2e7259fc22904e92b9659f8ae504622d7a56dc1b301c501ee5c0853b0c523f3a03ccadb1691000603d800100f146461c291592317136c3074501970a14028b9c1c504a9018e0318386a2df42241a6515fa2be274c18f89e2a2bf0c5c1928a2aa2ab023402c805f07a944ee1118254a2730e2c0318ef2a267017c04650f1a1e20d4a7fdc31b0c323fec82151198a3a0eb2886c6030bee157287cc4f509f63cd251ec4f909e63cd2121c11105c1040e12186f681fb040c00280fc92df24fc5028315147925b6186896e92c325b44b0509d94f62894190894ea10f12bc84e4ff5807a3fd2819c4b9236d1a5e30e8696a013186c8af4fa78b2644ca7afc59722313c4e26f90f886630cc481943ef86ba0fba1e2c46b07890fb61ac83ec935b070484347b7869240223a3c5470a76096a0f4c45303d2116438fca21165e296228bcf2f14b107a622c81e8848308c471241e983d202143a381db02560cbc24484a504820e441ca85d90f6e152c29d853d228a11241d68517231e14a438f86bd06c6233e67c82311c3d1ede0f4874702560cbc183913b048201fc8d8860722720b1c3db808900da096c2a3841b081a25c446789ad22a63cbc54c89fb09ce45aa4d6c9ad1f4d145e7138e8d1ad63a7c74b8e9b1d0a3a4c0df8359098a3c242b185171eed27f611b8d928e8f11643a349298c3a11da3a3c9290a6e09040f48395097a14f43a3853b0a9627f42ec91e522aa463c8be85291e260d8a494c24103d202241ca807f23621edc036825b23d611642a08545097a17ec30185ed065e0c1c89d892893fb11241d649298c0e24a446791e50aa64432494c6ff058e0b2c136810509461e1441b9105100d233e4fe8a9c8f6f0e544694241919e07a412082d50c0617ec2f6829723c21edc2d8892897530064010808e9253287c3018607097a15c45bd8ba9004a023a467c1e90c0617ec2f681390f6e14f412081e912c624a242acaf122e5090621081e90f6e0e548f084bd0a7a02244b1806d08a6090408286030bf617b414b832f060e44ec29e897108b211244678a3111b2412432d870108ee201c30e885516f524a6303845312511ede12d81e902721edc887845303d21edc8cb86030bf617b4303892922de023c00d801d1ebd45be012802323391ede3db854704b536566ca82370462365a6caccdb045632da3dbc41b0f6d2bc66ca8af0a2cf14641d6510da21a08c411b8d9aa21b46441158ce0a0cb37748c58d2c9f4f26cc4c5910511911ede21087b704b5365611c822f046a32ba578caf1196a08ac66c4af1846e36524c3c55322e91ede22c86030bf607a404482df0bda0c1c2a28541072a478425e806d130e465c120810515e21edc2514af190aa459c8a94a1f8036008c04749cd80be2d9a2a4c12d0331133e2678548930f09b48b7485590aa2cbc4084981881e0b7a4b9c1291f920d2a1e5c4d7079643524b1c05d2365) (ReplayFast.packedGroup 6 0x357442080c10a660aba1aac1ef0ee6184c40383211f521aac398825710a60d54293902a83df48341af81ef055e17cc403832121ea4414271806d072e207a157c2af06ab111c42842af8c260674906921706be119c2dd814102f63cc438887f30b06212a0f7c0bb01720f5a0bcc41b08a2205a0bac4e71691050e90e81432032201a0a1c02f004a00ac00e81430ef2116c3c2414382861ebc22d8836828706a490e86170286196c38084768287487413f835f02862bfc0f7845b089605d42c1882682eb0d7c57f875f0c2e06a423b87010e7616842ba85730b461bb41aa817502f2412409282af07fe209a157c037098203ac783864f0c6a1b7c38483f50a5a412c27e41798212209a0bac617035211dc380873b0b46168437e86f30dda1c0c232817508620abc094817902120e6a218c1a90c2e11dc37e8465024a1b3c0bc839b8e1a21220bac3ff109216ec21881750e210abe01b85730e021bb4381835506c203ac783864f0ca618d436f86bb0b9a0fd45cd85bb09fa1c44029904b17c20e6c31941ef8352185c23a835f24121ea4084904900da10ac0a2c4770e021cec82e85a2828706a430b84770e021cec0a1896d03dd050e0d4861708ca09fc1aa8695028605140f781070b0a0abc872904f024a16840e080e9095208142638051006e3c1c3278ee50d161c2423b8aeb0caa1bf4297833e83df1e7422d87e6828b159c2b985a082871a5437681a904fe0ffc0a18125020e1d720a1c1a90c2e119401b84770dfa1c1c0f780e70202193c34581431036051432a875d8fda10343f246558b0a0abc89685a082870d541b0837308961e843ae879d0286431c82741ef8de600dc1b0843110360dcc22587a124121e7419f85a3055e19ac827823f098203a4027820503de040432a867890372124206881aa43b1e5c42e81a90c3a11dc38386b1243948261af85830b0a4822845c533211548767dd8806a4370c7c40352198642201a607c321181d485e19e880687af21041eb87cca42b11543d752138c320d322f2c5bb0c321792908c18d0c1d445e25c9116a41f163c16346cb8776400c365909481db03b41b286b50d821b7c31983a106e241ba609c269058e0b143008c1283e313340f84d5d86be0d848b042819aba0a028e5c5771b852c361b08b0ca38b471410391caa41b0d7c083810924171fcc425caff109548263ce8aff0f51201e403920786c20eda1ebc54706be0d8406983d6a40b14ec1e7520384d22c624dac9b5135d05c60b882a4a4030dac73751ff836240fa8fec019002e05a40ac4d359a6a0a3c1404d35a3fa350c1428d34a3fb0a0c1488daaa3f70c5424251f99f8a0f924dac90f203226d28fac26905c147ce26d859716d947c622683b4a2af136c2c68b6c943b14ec4e6496d820e4122433d01910cd24d68ab896d126a0c8450e496d861625b2819d1b52066372c2538dc8a33b0d2406580a9033145fe7e29002a2e70e3424883b48187032406183b0a28f12d42558e9ca25b15941334ef189563bc2881c041216312ac26390d09f6301147d85097821244b427e4f1782123c5c27e50558a76458a81bc0c908813ebe26a8faea04b116419d4faf8222440a07ecfaf01f9406e2cb905497df3a7c5f78d04a023005c3684fed8a3a10d41d94fc3815614841104d5d85120a3c1498d5685030a04143828d1cb90a066ba82811ab9048e05d846b0d5a1abc32d864d02f6048c0ae80dc85a7163c16941eb8d1606f42b280e90e1218cc0f586a69f83124c24585069f3315b413e466b8682041c3354ce391e602fe05f88ee9827061c1804c0f8c3205048084c0b8b260b2c166826d05c1301e1858fd5027e40da600c2050b4507ee0fd81f9092242c25f7c2311c512fae75f82311c6d2f8e10e80a3228d2f762b282e504c51e163c2878300612e4e0d3901a84cb03b41324b77997e089c6714b6180820dac81280b694330c7c1848a1896bf12c425584b51da52d4624884890a052d060e39172967f0d24317853d0c1d2c662c782c8960340340b64ad19b2a38e46e582291a352a8626384ea90cb069c0d5886491fb1ab439d86ed0cb60f7c30e84fd02122d2447e8b3f209212a40298b5e952b06fc04d86328c7b06f431e4a8d9f3241c2532d0031f4a468a2e6c56307ed140678980d323b11056269838482a305540a84409879e0fc477943a5874a0f521f9c1570baa0c021c1c54307060f520a8c15100610fc60c483cd08790e960c7840886e7055c7f64003951a119c2328a95081a29d45468a95081a11ac2328a65082a0e945468a9508ca000c1e7835f0b9a111c4154003882a0e9454a840d06e60fcc23384630bf6180c306853b081e14046008c0707e22fac0018c12952b11a42328a8d08ce2a9c2238a8e951b102c21f846708d2114454645cd879e3bcc1c18189087a16462e685d10945110629d8ef287cf03241ea43a588ce11a423283e70b220e942288aa6874b11ac234846508820e9455046cd896a3f0a2c8c3e708ce11a42328a8f087e2a321f3c3e70b220f9c233846508a2103453a459188ce11942058a9487cf111c205840d08ca29621cfc4d10b22128a1b9c3f317de2c64580837307e62fbc58c855308d611945688be3073e1b3436a83e7046e2d045a84ad186e60fcc5f78b190aa611ac23283e1046e1b6c5a8871916c22b441188b930a42)))) (q (q (q (ReplayFast.packedGroup 6 0x160c409880d0f4620242df861302820674157479f8036008c047806d044e0c1c3cf87a9084220423d4c1a712e51e9e1138307109e3e44405479f820e042442682d10fd51c4611383070ffe1dfc3fc8109220a3fc4388862510011e5e3cb87248f3b071401181c300361e748d6840d011d1e760e281c920362602392c1c3038e1c923bac1790863070c0e281c70861082e0f18ff682df1b541f2407b88b601ec1cd801b004605bc3ba808f00da082a3c1d01b05bd082e11383070f0620d440288390c263fc4084820a8f1301041b2439b82de1dd400d802307351dd60b78089039207143ba8f870f111e5e0e281c70f1e08a46f082031c491e3e66282031a011e260bc81c3038a071c3f1843183c610c23bac13902dd0b4e0c5921082df0b4c0b781c3038a071c8dd42d3838607140e382d323751dce18f92128d9712c43654771860e34d23b7c28517b91d9e0218b368ecb0b449014763835e219234cc46d167d1a0e1978f1a819f007411e8179019d19861a08f308bdf0c9c330458988d21622227c3410d3101ae068806a85a7123c24b8507038a07242d8920f0386071c3c991e9231a05e40e181c51e421f8a0b7c16f05a620141c78b81005212741c9c3b70663113c1da42d3844e0c1c797420b881a20920b7c45509c606cc03d822702f207240e28859101e05bc35686a90cf61a04169883f13f22e7410781e310021fc43ce832d0c021f6416681cd143601b410542d389c605e4011848f038a125c00d8b811e8a0e4c036808f0a0e0b4c3f881e3041105be1138307242501ee0bc807b041e0724198845f0ff901ee0bc823d04b20724198845700f61d8c113830702f22004407883f13f21a0c340869f0d520d341a585ef02dd1d8e03d87630ede20123b1c227060e05e437b86a90d0227e422f88228e1b032477942458dee3cdc12242278ec61c340e18227045a08bc65f4763838e070c578870d0386071c8eb8d9c8ec310347a045bf8b6a16ec2de85be8e7311a423388468e231fec21388028e0b05e411e82588d9f106c23044e59bc6361c1158e0482f31b3c0bc84e50e221c141ed87608e231c4412b87bd07b21f02382c7110f7913960bc87390f7d05e636781790a7a095c39c87050ee21d9c3c482570ece139421181c504ae1d943ba8fbb0d5a1cec29e81c30ec6138c8d6855d0ee60b7a3b7c029093a47c41db47638c4a07240e28b490ede439480d87628e0b1b3c3888179038a14f40e38255031e1c1439c881d0f2e1e7c3c780710f251e7e367871102f2071429e81c704aa063c3828739084620723cbc1790d9e139612b802300361392382c3db0e0a20623c3c6290ab91c1640481c9038a1c1480d82cd107a163c7dd884511fa1e1a382c8090fd21c143c3c4230f0d1c1638286ad0cb601c44b647898c5a3b6a0bcc1790e721b3c388882b10460f6441841798d9e1e5c24a879f0f12113c0e181c702f11e2622787888f4b37f474d87a1840636da3cfc44d0f2d1e760e481c717791e5e014849d0d9e1c441da83b68f130c1c3c487970f460c443fc479786120c743cf47938386071c0b2479183563faa3bec1c9038e05f40c0877d06091ce622887388f1307240e382fd05fe06243bec60316811dee8e291c718391de66628cb3040230923b9c1c9038a071c2fc85fb059a1d7e0c782548ebb16c4281473988362052388c0d30a8e2d02367c7c90d9e1f1c20d8f2f0f951c360e381c310a91b3e3e38309063e0c5c3e287cf0d9e1f0a385c4ff1e0912560ab84948d9f07240e3832f1f191aae2a082548cab1874872465395322a241ec8a9c8af72d242bd84fc8c7b092412d461788fa432a2f2cf1506d516e67ed85b7a3e63fa2276c4c7095a080c2764575808a15d22c5c58b09c1168602280eb0aeb22bc1b54567803a173c2e991dc8a5f319c635856b191d127e266863c8937068c0d0819f111912560e481c70baa0c12246c1190b2e441a235c85f0695119625a836a886346a46c243d7a2f631ca1cdc421011d007600e9207102d0d8619e8141211d0076210801c86bf163c16543558b7216dc38542af88d6422a0f7c4e721e505160d38fea8287473448d402b8c2e0c7c7cb8fbd2055007600e814308b220da00ec01d081a00ac0a1401d803a050c22c8826805f12ac82384c51eed00760a1801d084600ae22c8816803b050c00e802b0286114c22c882e805704242c183f906be11d430e81a9085600ac0a2806d209100ae0d480259f6a24a200ec02f004a00ac00e84590f0905968ca90a88287050c0f787dd10ba0abc3cb88070c3e05940d383170f663b7c357870308aa3e5c42d42af86aa07be0a181ef100e0abc3bd81a7069e1abc3818f970fb6106c3e942af83de201c30c921b055e1e4c82186af0e06059490a8f9710ad0abe30c82af06c245bc8764361893e123424d849506be160c2c2878915fe1df2157c5770c32424c2f88ffa83df486c403841f03de111c797882e83df050c79788570fb6214415785770bca1ce487641438286107c0a181ef06ab108c41041ef83de050c211845b102d07be0a181ef08461e920f7d2191f362c34015849b06c20dcc1118179867221520a1c14303de20bc0a181ef02f2116c3d642af86be160c2c2920a83df05e422a84510f4d05e60a1817910b6114441d4179828605e43c88857105e07bc3b983550f9a) (ReplayFast.packedGroup 6 0x1fde596829317f91e6656f8293157d16865fa8293165507760ef827f160903b60ee80ed16ca2f6c1468b3883bb03b40ee8b4f05262ca20eec0ed051e0a4458d40ed84fe024c0ee80ed0b423dd401e8799014230445cf8adf17ea0d7407581bf01361f0c7e58b9a8f3309fc76e45a181da2c5a0eec1dd01da06140c6816d0fee02847ba820d04fe1c3c58b85a11dba2b7a2d0c1630f8600f404e8c1101d60d745fa84ab17361ad435f85a10c66192c538879883bb2f6c076c7f71eea0a4457e87f71eea0a445e8856306ba028425482ad01da2e440df81dd0e121ad45e4836717b107762898bd881db1fdc7ba829117921fdc7ba829121862f3404e803d014212a413f8fb301da3b7456740ed8fee02843e186b503be03b43fb8f7505222f44075835d04fe18cc0de800f056609240ee40ed81da2e9c1488b2283bf2f0c0ef8bb105222c920efcbc30ff21fdc5e187f901da2e845dc8bc3176a2f043fe80a1055a158c1ae827f15f20d9c35a8b71171e0bac0ef8017003242923fecbc301da2e843fc8bc1091202841568bb90ac60d747ba8bb51e121ad45b88b8f05d63c2c01382228ff32d2c1498b2481db03b41428283167103b63fc828b17b61fe41458bc304c203b433947fb86d61ad43e4c7090fb62d8a076d0ff0ff20a2c56f8037051609840e0847108de11cc5fa8b170f920d5c85c8f4f090e122400a8017076a0e346028c1117fa027428880ec8ff309845948b250ce6465c7ba47f784fe024a3fac0151e651fce1458fa28fe33d245b247ef8fde011401d8abe8fdf2cac01b8ad28fdb011458786b285bb0acc16e47eb812a00c23f4c2a704f103f602280fc8fcf2c7c1008abe8fcb01140808f5706c91f8e1ca81390fc11f1e3e38b308fc311b423885b108551f7e2388473071e10523eec56316b51f6e288851316b2430c5a147d98842108c16f47bd8f7a25523e9d06705b116460d785830b211f4659285b11ee91f3e236847323c11f3600f808c8f97108c4a547c9975a0a2c60c47c58f8a279a3e3cc1105262d6a339c67316722c6c1448b228ce719cc5d7828716c91f164f483d913c91f0e028805309851f0625484ad16c91efe2b18be889cb0b2c16682cf04f5050e0a184e48f7b459449d47b391a222dc18688b88f5f34c41148e448a93005c00f80a7011604cc2a447ad89724302121c24305991e9e1498d548f4708c46ef41f1820e04240f8479f80ce2d1a3cec5f70c06159c2ae479b9e5e263a3cbcdc30516368a3cac0d100611b1e83b837689e303ac1fb41f18d8e07c2277c4f108f613ba26bc4d72315164650b9040803b00742c8439f803a0e7a0a8c01d02a11e3600e8b008f0b007480644f7803a13da3c0c01d14791dfe00e8fee8eeb007487c4739803a4772392c01d224114fe00e853e8ccb00743324711803a2dea385c01d20b5051e00e8146829300740a445bf803a29f2251c01d201d128600e8f88893b00747a54495803a3cd2087c01d021d043600e810c806300740184431803a128a1cdc38f0a090d36316870a80f7139c87a401b86ae400c0208fca800f05e403d87050036001c0e181c5038e0d340f18785038a071c016849c869b0b3c16a81b5044e0c1c0bc839b0fea1f8430f834d0d521a044fc87e902723d1203dc1790862001c0e481c51f0e006c03d87390737089c1838179041e1f7c3cb832d092a1e6c3f7879f0fc101ee00381c9038a3e1c00d822702f201ec10782290fbe1e5c19684950f2901ee0e385bf046e335a016c22b046e330a00dc02d039a006c392402d800e07240e2801b1f0e1dd43e8401b838e07241138179047a096412d807b066a0cec777818d0b960d14003848f092e006c2ac85ad0846141a014c4b10ea1006e00e822702f208f412c825b00f60cd419d8629000e1284247855d2286109416c40078052001c01680230036022c388872482e732b41188d828053001c0148179047a089c0e481c704b601ec19a833b1dde05cc7ec4007805205e411e827f0736096c12c807b0f021e340f1822702f207240e181c70efe0b8c10783391b3a36446cf85d9095e15940038ad08eff138c1138307039207140e381730b62286c7ec82df059a160430083050efd1e5e11387df065e1fda3cac7e10f36303c3f7479381d215944d6478d8736070c0e281c70f0b360c6c7823119591e061cd87248eff1dfc3fc90f510051ce60e181c71b251c460e181c5038e47a41158711040246a2388c1c718a916fe0e181c723c912760e281c703250e6e01481c5038e05cc3c98201231a064e6f5822919a105ce011801b02e500b60bc823d04b205e411e819304b60e6c17040298f3a05e411e82270f2e096c12c807b03261c443c6878102f208f4113825904b6006c011808f07222e0403d8193005a00a424e832f092a1ce42df83b5076e1e123c6c1c5038e070c6f48c5f187d064e00e8179047a089c12d84a10392123c0e282d705c20cd419d858f22860b340c98f188f030ce43bbc1e90f0d1c463cb879d038607140e391bb02f2083c11e822704b2096c03d830700da000c388832f092a16fc3bb87950f1a1e043cfc1a1181e08c47fe45bf82f208f412c825b0036008c0478391170201b403d8343039207143cf859b05be16fc0828109059a20f4427880b108e1604299861911321dca2dfc227060e05e41a187a70f52)) (q (ReplayFast.packedGroup 6 0x84424f440791fe003a1e2c0b1096a1adc31b836916aa0f1405082ad12ce13aa1e2cf49001d0da61b480b0832f3d245aa41859512229c1ed8a988163003c47f8bdf08de2f941dd8bf117ea1efc05884af09060f140cb846d030a11cc58183b7046e47842038b52878b182c2fe8473014215741e244838a220eec007860b0bfa11cc1ca80a10aba0ab42a988430cda1b1c31f800b074111be8618b9517e208c458143f78926122c28243ef899a1c221e2c55314cd0da603b892481db158c3d6400f801e03b45a9800f01da2b04574836901421f7c5aa805316360d5c01a8ab100ee065c0c2847316ca2d6c25a87dd08ca03ac7d691810d6a1afc35d8a9502421b7c32b8723168644741fb8f072346430c0a085bb0c262d64071809d078a036c3b6863286d32c6c1ab8035156201dc3e184ab07de04841b58b6516b61ad435f86bb0fba03ac36086df0cae1c8c8c0911d07ee15f40808a950b3e05042dd8b4321862d6404e8633090606f41d083c50dc103b603b846f096e0da40768357007206ec3ef897900a6414c35a86bf046e195c59a849f181a02cc87144c381b61d421b4c46f096e01dc0cb8185124a080457680e316260da42ee44b7960608dc5f8449f80ee3c1c606446f957a08dc56e43ef80ee2d4c2558fad16b50da6124825885b7122c28140ed8142081c49240b9896a1fca007c00f1772003c5e18563159201dc2318bb5164a1fbc25a8f2308ca03ac35a86bf0d760da477286df0cae1c8c09084f1223a04042be81410c2603b41b68b6f0af613f4102805117f22c543789079017219aa076c077001e2f0c2b18bb5096a03b456482db0fde119435d87230afa2c9407586bf0cae040435a86df09e23c8c3098141223a160c1b4811f02421adc36a8bb7072e2ad423184e30b461cfc381817b08ee03641e183e285b72f0c03b846d08e210ac5dc8b250b36158c8c08bb483bf0f6c4c641dd8536024a076cf79001f003c3f78bf101da0284253800f1eea11bc23981dd16062fd485c8f4f090e122400a8017076a2f9404e851117d211cc238838d17be0d740758563093e2de47998249182907760ee8bf4801f03b405084ab1eea01dc0078abd21762c5c5898b0b17360da435d811d0e46421c57e829d03bd003e07680a107de1afc32b82db0732430c07680a106ae0fbc35a84b70f861aec39186bf0cae12ac7ba80450986003c5cc822d17a1130e03b80eb02022a540ad816317221c3c14e91a30bb20cea25bc2ad15be2b6456e8ac50ac62dc21f7cb9b06ce2b7216dc0ed1eea028416d800f01d60a74255804506ae0ab403b847108e6040407f819d02ba0fbc56f8aaf15ba2b5c2b183670a22299435a87090bbe176c0de87d7096e1f521f7c29d1736011407583570f861ad454a807701fe0474080815b03be30145cf809d0c66401c0e08bae83bf01dc2b181df2301003e14e80ed01423dd403b8c1115b22e6c35a8ee50d1642e47a787d3090e00541538b15217e003c7c18baa85b7011403b82db0f862e6c35a86bf0cae0fbc0b1810101d608e460643ef8dbe1b042558045055a01dc55b8bd9179a2f6c5e89095013a14442b180eb14ca3c1c2e6911d07de460407f86130bb606740ae81bd096f0f1426142db959e2b7c56c901d1eae411a0efc59b05c1063607487e481db024c14e82990fbe02c40c2818d02da1fbc03b86050bfa11b423785ed08c20edc86180ed03ba119425a86b50d7e1aec32b872303be18240808211159e2bf45e58b9100a62a52108c1631626421c58541df80ee2ca45988f0f166903b60768bda83bb2f245958b0317e23fd45f440ed983208e458b40b186ae0d645ef407783be03b403b80b1232e0282058c4e300ee03b40ef860b032e17f40c2855d04be43fc071407781da0c1c0ef87c705b601dc5b28b1b0162166c2d880a10f820ab40758ab10fba2d4c82386b50d761adc36f87230c6e13c41fa857909d20fec30a85bb08c615442a98fbe81631f1c03b8b1b01d62d943ee82db06ba19cc2378473016208441ca81dd01422d4c59e82ad0f82011482381bd00ae1ad431987090c6a02542868c03076a2d62108c0770ce6077c13f8b0504222cf216ec11d05c1084616d84cd037a01dc58d8ac1006e1f1c5b287dd06ba2d4c25a87fa81631f1c03b8b1b01d62d9416d80ed03be09fc23684710856047409c87ef16a62b0425a80530aea0dac0ad86bf0c9201cc06a90250f9d01de33981df04fe02c41498f750fa21f8c3cc85a1042201dc3f042118162077c1498f750b4212dc3f187ef05b61e641b586b51dca1f44339827f08460b7458f87e7099a40bc15382d880ef047403b8b05163d02c659c80430f8e03ac0dd82db06ba19cc0ef85a1097208442d887e30f32014c1b586b50c661f2483c80b1162d1f260ef827f04022c145c442118b422ce433981df04fe028482386b50d7e1adc32486370f922b7c09c8211040642f400742118b42028416d8b39208e1ad435b86371dca18d415680430f8e03ac0dd835d0ce63d842cd81dd001e300c02b90af0e1e084431947c98c6a0b6c25c8b390086081c59d42db83be09fc23884730f921fdc7ce87df11fe003c0508799055a16845cd80770d6a1adc08e8ee50c6e2c5455182a705b51f263e3835d16ca1f745aa86e10fbe23fc0508ac10f821f2435a8b9b16a51f2615681bd0f91) (ReplayFast.packedGroup 6 0x20be1db882e909b291c4b881290cb61c0476a48438a3e210a425c5230b2521262ea90fa908f1594658484585de1272408c01f1021210e179821e90830c1419c43a987523bca41fc00f071520f6206838c88f317a423c483b8b260662177c60105de0b2241cc2d10b6520de19c81e9066920d66dc8da1051634da413c827072d20c616582cd052e0b82417c33906e61182415c2f102d20ce2409cdb7102635aa413c41722c52096313849c8fdf075c0ec80150fdd208e0dc82df0572065a410cdb1077636ca40fc5cf086120761ed8a2c8d27229c43188890d26221240dc1a910c1174e2e9843088f317ac0cc416b82d611e40dc459589ae0e222c9c5950b2610c240cc23d02f20d2410b82f1021a065a40bc223093209f240ac51d0331204e1438e4e9023009c08d480f85e2065a067c189031e03cc067480d865e3d922d4c5a90b5e0662405c56f0bad2026278829e900f3d7c21548059e3a065a401c94506222822400c1b102d91ffe79581008ffb00ec2558f6c8ff702d449d47f99ce6300c73847f78aca00ba3f9cc9f1a0e344c67490bf1f0211920c6cc9d19ce063467c47f1803e452a3f7c48703fd1f9e15390be8fc7189c2f647e19ba60eec6ec47df896247e439e47dd8c0217dc2d947bf8fba1efc49d47dd863e0c744aa447b8076014423d47db925229423ebc951063a289a321c999063a0c7c48b447b80ea41e4321847b21051f565f383e48fa747e45cd46398dae18e23e8cfc506c91f3e08d81968f9339ec1498d5e8f8f1adc1dd816e8f87302c16f47c19b7a0eec6dd47bf865228aa3dcc4ab21a11ede25590b320051eb602884c71dd11e7e0978135032d17962f28c028f331e140cb44b3896632fc2538cbc896712b42598d2c8f2f06240c780f28edb007439f475586764424150475182b2065a3a1c0ef02351b8637087431a4608a471e4743845608dc66e473f8a3a0ed224fd069093d1cc621280908e1f0f6c4ce46f1a2da221a2b3c3450ace0662370ccb91ba608c46cc46c793c227741ec89de8d6724b442a467382a619a60a780308cbf02a41d94115822a03ca31fc1811fe5183e1a38111032d182e0d9846285030a043cb8d388c133dfc1db45e7819e09522dec2491f8512160328061032d015625a80410aca0d640748f0901720a2c2dd86b50d760674791815d0d161c8c85f82670afa041c2de86130bce12143988a9500aa19a2302c4a91dc517f681090528bbb0a2c85f45bb8df63d5c23245ad81a63cb22d0c61d21ca3bfc4b6459da1fa296a007c00f0f3d15ee007901e89af003c26b4549801e15222bcc00f233915d600791fe8adb003c77c4131801e04c22a8c00f17c513c60078f98896f003c8c8449f801e3f1a24ec00f23bd120e0078b3288e7003c5c24471801e3d62237c00f1e3111b6007856c88c7003c81f4407801e1eda1f5c00f1e790e86007874286df003c3aa4369801e16b2156c00f09390aa60078f288333003c3074197801e0662050c00f0f3e0e2203bc0e702ba0402007c077032e2c6c007807701423d2455d421188fa0e820cbc077014208dc59a40b19e2a300a050cae300ef01dc050800f18322c5c11b87f080ef065c05884b50142003c03b846d08e2158c7d6839507d646020cbcc0d032e2c2c05884b5008a0dac35d87230d7e195c35a86df0142138c007806d00ee158c78391a31f5a44748c0819d0bbe3c020cbc0a1046e08c41b482110552177c2378196855302c425a804506d61aec39180a1001e01dc156857c832f11cc00790a70162178c5e882a921862ffc36581968553003c5a18b8b05363d6a108c1bd016212d4022836b0d761c8c35f86570d6a1a2c108807708c6159405c80e90d4e1bec15482670afa06741a081e502ba400400d90990d450da605884b5008a0dac35c871d0d761c8c35a868b0142138c0078077072a0da420385df08de0dbc2b280b901d21a9c77d918088df02c425a804506d61afc32b86b50dbe0284271800f00da01dc2b18f071f5a44748c0815f1e010dbe03b80b1096a01141b586bb0e461ae438e80a1001e08c41ca836906de101e29483c5890215f21b7c5e317a2003c5cc8bab0b3a2dfa1b4c0b1046e028400780770a9614242cd9181055b3d243ee40a1855a0e640508c19162e08c438740a1855a430c0508b0b173208c460640a1855a0e64058804501422fb435d87230d7e195c35a86df0956003c036807706d10ab6058804501422fb435d87230d7e195c35a86df0956003c0368077055a30145ff836981d6158c78385cd23463eb488e819d1fae042432f42ad816201140508bed0d6a1b0431a82ad042201dc1b4855309ce0dbc1dd83771832002c8c0848107410dbe00788ff17f50da630585fd0aba02c402280a117da1adc31b84ab055a003c036846d08e213a41b78369078a101c1db8a911e2e2a5a203c3b711e90f16007846d076e296c54b808907b622921b4c60b0bfa1574239836886df182c2fe855d08e60eec1b4c3b7150d084610886b301610846108836904221adc31b80b101420ab425584eb0142154c60c4369801e3d241b48b648423003c1088f4904220da420383c516c61f6c1b487dd016212d435a8357001e11c42398395133a267c3dc836f0e1108461b486b70c6e101c1e280a11ff22d8c35d87230d7e195c0588045001e01245e08f4f17b2))) (q (q (ReplayFast.packedGroup 6 0x2fbc02a8e4e85573d24368803308720aa41ab84bb0126070c27184b11ea21ad435b86bd0c6a1b541f482ab19ae331467d81bf0a26133478f8c030cda0fe467e855f0862267c40a42ab88723d4435a868b04fe08c451e8e211bc2353414d805317de384c0148565217e0aac3718f228fa3141c26984d1220e11d43e84439919e3a12154cc5518e608c461240c58162035421c82a91e8e06d407180c51ed61b84568816500a604743c4c03b20be01ca154c98108723f640ca8a1b0162156c2ac82570f1213d427d838f1702275415481c51fc20aec00f84830332207c3ba801d06721cfc3f088548553275405884390f120e3c27d84f51302156c2ac8a1b18160594568803b0dc2014c1ac81950a9603541b286b50d7e1ae4324871d00ea001c218850d055218047ec82b702ca2b4401d804b10b2038c0d989e712ee367465f8d411b5203a454a49e795e212c429485d9109d275605889fc8f13260405884391fb2286c12b89d509a63c4c4f385971ebe406c418878905c1279e2159199070927564c080b10872152c0b280d515a2261423a803b0fa31f441f44985891a10aa4c0c0b1087217947a381b501c603147b586e1023a059402980d5186a01cc32486bf06ca2b424bbc2010325216608a814885530aa441883a10332215428e87e1876e26623c4c2691302215221cc0b10872195609c89fc88730e545d490e90162179412b8fe701be03842ad85590caa11442ac855b0162038406f82571fce17941ca90e917521954271843908aa114c52e8a55144223943df9170887327f417083470b2e046480d81991062065c13488550872266422b81588cab0d1c21588070b2e046480d81991062065c134885512f2172422e81588bcb0b7c4fe40b184ae02c45b4855b0da2005c11082a90932024c7a48a1b1fb200545be851f0caa17948db465584d244ac0a582c511f60c022f2c40d133d02c632a80b1036a038c7d08423236d082e4f38b2f13a902c632a8fd91436082c1a382571f8640dc0e3855b0ab2138c2a580d5130a13d427d838f076e02c40db80e30aa203147d0881f16fa143428f85810f120b8415b8301060e2b3c56c85e512ee1f823c4cfc3158a2a3455d8ac11356087642c8e8c81633f0c1db838f09f613d41a3820d038e156c2ac84e30a9622b454682e1043a302c218850d0a3e06642c082b70bca25dc6e58cbf1bb2374c6c780b10f1125de56b820119a238344bb8e0e95af30c46458c8d12ef08cc1dd8ad88bcb07442f28ad7197632e44bb8cb695af09fc271823915b22b5c8be8dc71b4e36346ed8dcf06ae1cf40e08565099a3dda56bc03506b6027456b83bb1b4a3714258873d1baa34f456ec1eb0d692b665168a8921ea23ba56bcd890d96362a2f2cc45189230743658c4683a3073c0e882370bca08046658cc912ee33322f2cc29185a307c2f28c2a951b3f0c5628abb15a62df400f82210a1a2b046818e8d1d263a141dd809d15192b0611b8cfd19f633e44bbc3bb0fbd22b64c589af135622b44bb421d89f613d40e3855b0ab22df415d801f103e08724f4c3bb212a2d141f24985a36e087c1109131003e038c5be81b7100e278421546558416095c07080df0caa022430791b72155195612b8395236e43aa105c1c70ab6156412b820b09ea13ec5608a1b032a261432a81b70826038c2a88fa1103e12644cf4985832a13ec27a81c70ab6156412b81b513d2038c40f8fa1093210644cf46559582082c12b8fc3076e3f0c16f8f6709c60e3c55d8ad3131626144d789b31f76422432a4ad3958a47a4100823719892b3e4c588c921ea26ca564cabd196608e46d64ac5984a310411b8c7295830e541054abf8466340a55ec235046e33da55dccb31b6236cc6d786cb1b6d2ade11b8e848417095c7e184e3236e44c455b80e3036e06d41db820a956f095c8db821f0442054c1a29131156b1e7c874497d93be3cbc4e9410392fa26244d1899d12ea0c5c0814ab1814e00c2557ccbd0462366a551c08f21d20fac178821c900f0b844034a878b2e04641658299203529f675f8ea91ae602e472d4a7188222992533c239045e3382532c385070e121c8364a479c0a32041028eba947b28f411c822d1c4d28f673c82311c3928660ec81d70912005c1d84a17875a2c741d74a0995a240cc0b291a70dc11ace19a86b293fb4794504823113f92826659822b19ad27c68d091bf046a08e48e28c1c93d3087c248851f0332087c2a88499022616624f2c29b053a0b22105c9ed1336296452e89cb041623924f0c1190b2e09a4166499f89a2166249cc309063e24e2461c7b31185266650c8a03062628da4c7c31d06520c445064981a1b624b2123c21f043a1244123497992f228ac1898a0092f30c7c1848a1292e711b41514967862e0c8c1928948923727c43d4491794f227cc8bc894e8d871b0c00048ff91b228d427e8a2e8b23295452f89db144229742c88a5891fb164c164474f8b261d3a468c339227e0cea45bc0a721cd22be0d3916a914b164c16641918306064409d484f8676213c19c489983660ce2432c4f30ace0ab419c485f8c36168a2e9c4b5097245f46ef45cf860a173c2e9485d84d20ce242dc305106d21661dd8e92903f0d140cc82a9103d215e2e7830490971804425485384e209ac19a480f901e1542428c2f5087247f2427c2970609) (ReplayFast.packedGroup 6 0x2dc216815b08c11f1e058854b04ae2e042ff86290c5a18bc2fb850d0f8e3f0c3f38ab51dba2af45608acf05320bfc42c87f786b2263c0df8513045e344c64f87f719d1263e6728cd519323364022898f0b752b3e66b822f19ed2b061ac90ff0536335c6828cf919ce32740df85130fed2af65338d0f21fe340255ac7e70162095c7e180df0c5a18a465e8af115a232bc0df8513196615d44bbc977198115d619b833b05c204b42ba497786b20a5c64a87f71961252688584e88fcf095c7e1854b0c22035411882390fce1a3424384a51fca15a471590ff087115a676e82390462000c02090030f761ad435d86b707860f0431a868b0e461b541f48569147a378c71b8299037a015c6a787e11c2915a6020827f21fe0a6c5c68e291bc2384c6a68f1f0aca02e407490bf0b7605742be81a90ad2409a3f3c54b0162095c2ff82311f86037c07080d52066365c578804120061eec35a86b70d161b541f487e71b2625dc31686290bee17e409c85e508b620c40c3884e8fcf18b4314825713ce02242f28d93054e0b8414b827f1b3e34cc85f8d908f8f037c07080d5076e1f1c25387c11dba1a3424384891fca1f9c0048d2b1a2e33f414e8299194a342c67780450b76178c18e8a368013002433d8a8c8fcf035411c87e713d23a8c87f8e7e8fcf08e41188fe51dba035402090030d961eec35a86b70c6a1b541f489e7011201fc3f38e2f21fe388a3f3c5ff0bee17e45b48221004e029c0cb90cf1ce637e414d8f1f022e44023e0c0d50f8232dc65d800912911f0606a87c113d2371a3e0c2390462035402087bb1ea21b2c3e086b50d6e1a2c36a83e913ce022455d82e1052e0b7c13f8ddb1a7e1f9c6d349e79396288452f835193f23cdc1a847c78bfa1a342438fe50f8e2016667867b1a4d1f1e7f282390f8e1b2c33d8e088f8f3acc87f8e908bfb32f46eb86cb1b91143606a81cb020614341cb87730dc23b347e185fc8ee746d488d83970396073c2fe8fc313aa42a22fec3b70ee6081c4cd450d8206446c8da81cb01aa038406f850d0dc2348c7608fc30466400c7658eaf0d7e027432580b702b620ba286d11b236a072c06a81cf098a14347e18ad10f8e20142fe84ea900b080c681897719a11f1e0e58fc315a208a43db820313fa25dc6f5450d81aa072c8da81cf22360edc3e38d1b0a1a34a23e3c0d5046608a44f3807f010a22b410188050f8e3902402c09d07760f945458a2d150a1b7480c85148f8f383c7498fe503f20ae440241cfa0ca34b47628fc320061f1c768410381aa08ac11b81cf072e2ad468a8d211856081c0814ab595ea08dc11a822b236a072c55a8fc302ca27546704ab5876e279c4c049d5840e3db20e7c2370456072c07080df039e3f0c3708ad119c2011c26287b9040627f466189779fca01740fc82b90922065c05483bd886e0ed20e7c0e101be08dc11581cb01aa0edc1de81cf15a225dc66f43bd846e08d411580d51a3e34546848d21008e41c43dd86b50d6e0efc1de868b0daa0fa44ea808919f622b416f82e1039a0a9c7b48297194642fc67649d5939628844ea899a839f08dc11a822b01aa26044f3807f010a22b40e78203151a3f940fc8f1d032e0ae467c894919f92a3666489491999279e52989cb144229644cd83c3078227561018244930334646938977808e25261dd87ba90cb02a40a883b4909334841188e3a908708840538ab48fab466c17047bba3f23d42081c10304fe249225cc4b9040243da3b9cc8b190e143464646859f02099233dcc0307761f52336c33b06720a5c424450d877647e48384209a1d2043c41840c580a208048a840b184ae15642ad80b109fe13cc27c820914360654003850d01261b4400a801700323f8406285a50b6215b440f82cb0eda13c45598865053d0316062850d0da2005412b8fe1016213fc0038209143613e4279855b0ab20edc4e5899b0b4a16c440f82cb141e27b410781e31bc1143605880c50b6227f2155c51d0bad08764678854841302c42d880b1018a13e434689fc800f001c3dd40c58162156c2ac8257018a3d2410440c5816216c412b85590ab602c47e19037018a08260ca81c709f213cc2d2856d103e147c10f40c59f8613cc27f855921aa0edc062821d14a503167e183b709fe13cc86a806d041a138c529899b139628844fc86850d0219ec354882104121dcc55e81e314be210c41289ec8163156c12b854b016203140498f490da209fc50d8fd9002a00cc7f0866d05560a9c286919705320bf486d82cd0c0217b446787f3127238d46408ea91c0a35cc72d90231d7d24e62af82311a9e378c7158e151c6e06f402884b10fc303a42dd80b30035143636880331e923f6450d84bb0126070c16582c50c02164c14d82690bda143486d87e11cf2233e4c7893912560c4c4a447e1947a1f8442ccd07045e336a3f0c4b11ea21ae438e852919ee263c1898b088cdb3d2450d80d5023a3d1c7c7919705323dac33687e110b208b468d8ca919e602e469848599aa2386471c80b91c891f8611c822f19aa339466d80b9193119b653e855f0cda01cc32486bf1ea2341c3e8c2311c5519b602980511c01157e62b8231184d0aae12b80c50da200547f080331e92065450d84bb012602c42ad85590a96035416f800308721f4427a838f05563a346b58d03177e389c51e822d0536)) (q (ReplayFast.packedGroup 6 0x1c5a107c2371a2a34846658117808e131c4c041038162095c060855d00121b845c0854b020602c406f80c10ad1040e3708fc30c1a035408183a3157607a45764009822e107408b8475001202c412b80c10aba258c07086030c0e152c06a820f03863b743468049094a19c43b390ff053204e416f82ff059a043c57a8095086617f41ac82311c56378c6a78e1507d201040de805701d218e23b3cedd0ece2af45608ace8ecf03541f4917f087119c605880df0ad3157429b860d04ae19c2107c0b104ae03042ae811708ea258c2a580d520661d9c6ca850d07d21b4c36a86b7200641c4107856915d91d9e0588257018215743068537022e037c338c41b108515a62628af106b20a5c338822b16e2211c6604117822e166c00480b104ae03042ae896301c2180c2a580d50ece1f040e18edd0d1a012446984a521fe0a642b447c1a066365428684c512911d9e12b811700122e041068fc3076e1084299471789d240848014671995e330c64c8ce504063fe433887668a1b2abc115823719c1045e0588257170203042ae86030012258c07085390a6e152c06a850d03863b743468049094a045c87f829910b215a617f8af5086615a411885fd8fee341a2b4cedd04fe336471b8e2b1c2a01042b485650d2e3c8a219cabd046238ca08bc68d094a258c06f80e101aa045c76e8439086608c41178d01158233da219cde119ae389426690030ad21adc34b8432822f3b744b1860d0c06181c1068fc322962da41db801f014e065c2998089022e2164609840d0e85045e14d8117081a2042299ca5913ce294a286c54b0162095c5c080c10aba1834004850d12c640cc2fe820f15da14cc7e18af11b2a0a5c38b81bf0462144c4bb4717995e360c6cf8d331b2201040de80570fc114ce1db87c0841f095c107400988a602c412b80c10aba07a406f80e11702152c06a8af90b363b742ec89630c0e40cc00485b30a66365455784c509d21c6438b86bd0e3a400c2948513195d14ce30686032296005c2f684210a650026115823700123f0c6ca8ce11986011c262898184061ee2004c3b7130222b4004820319992be630681e91dba2bb4081820e95db3b744b180df01c2183430382e105b2020c044812d0c1e164400382cd15e2051c1768836841f083c55d45fd997a17f41188fc31b35267601d87ac92eb08143fe484185362102086c10f021a0b7a1a8c99d12ea26244d1835113512b5e2548dde8f5b08143d64aa3a3823122507ce8d1b6e31cc74d89d5895a44544ea489985d622642a84a0990aa2ddc4bcc22d046636723e3c6290bee145442a8979207a1efa2c8c1c700fa04b40cb8551014e19a2299c80f025a2a8a28ac0df01c217fc28a83eb032e04b404745158c5a18a42fc80070a2a1794104c7ab0411145603e8147048b19cc19c420f9f8627f2060c0b104ae2e042fc85f70bfe18a4316862f0a9614343e3898f14363f641cb8ad703c6348c74680c11f860cc45768e3c83c70e5c7ec8a1b01aa28240608fc30662436c181892d1a2238d46408ebb1d5235cc0df809b00a600d425590030036130c35f81e181ea1452060c3b71396288452c8a5f1336294c060853313ce0c7c106820f048a283c0f081e3060627b414e883108221642504c39718e6340c74d8e8500a612ac8018a0909852b5e1cb90331b9632fc6e98c4b00a6130c56b8db6931f03844c7868d090e12942448fe515c63f0c5748d231d1a38f487f8aed845a3aba574c0491dba070c0018ae921fe0a6417f8af515da344257ac8cf12f201fc3c64aed9d522f546b98ebf00aa396a574c3591a063a146fe8e27147a0104801805705361ad454a8e4f01d235aa571cedd01aa0edc5718d231d823b3c746804121fe0a646bd8eaf1cca058c2dd4ae39dba2b7c87f829910b20bfc4cc8eb50cf6381256fce930cf637f24c7c0030a1a03548198dcb197e2d746e9804120061afc35b864b0daa0f941dd8dd91f863674116809b1b8202dc0ad833b1b6e0a5c6a08ddf00aa36a23e3c0b104ae2e042fb86290c5a18bc2a587c71fb21f9c7e1898f156a2b6466e8cfb045e0cc46844ad9846208e471083311c592ad67ec87e71f860e5c06a8ab515ba0cc486d8303125a157c56c8d0695bb0d641548d0119ae33e456784a7098a1ff4102873d198a1ad45f787f516e20a6c2b28ce6956b3f0c1cb80d5046208e455a83310abe38ac56cc05300522b5e08e88fb930a0b7a198cf4f217223ec00b848906620ec255ac23118aa389421c8053094e1cf40148a098d6a047431a911f20e91fd60ec81d7090e1fd24c7c0b104ae2e042fb86290c5a18bc3e38fd90fce3f0c1cb80d5141204744c285e48fcf0e5c1db8a5d1396288452c8a5f1336294c060853313ce0c7c1068231041e091450781e3060a27b413489db0aee3da23e3c54b0162095c5c085ff0c5218b431785f70a1a03543e383a30f271e4c7e187e719ba08bc68490ff19f51f9e11882391c5a43fc71047938d1a121c7f284a51dba09fc3f38cfb1a3e34546908d2519960a7414c835b0a22131c6518d0919da01142dd83110f251f9e34684871fca12242528edd046208e43f38e711c5a0a6442cd14116d11f9e13f90ff053639f47478df71d1239246b183570082400c288809d15b90e8e81986e1197237147e1804120060edc6e786b50d7e0274360864b0746) (ReplayFast.packedGroup 6 0x15d630181c301aa0a6c0f4871101e60d440ea87ea8aa30b2c54382e08a671214219854b01aa0b7c21c87df0551145624284331fb2065450d80a10162095c0048f13002a120c0ed81d71eaa2a1c16f83a30eee2102242c0a10012095c7e19037096e1374242838c89bb005400f8f1103b512de24384910d12076a1c3cfd9032a0e1c0714485881a028405882571f860edc81b901716d20834219819503860024789810314ca06dc0d981b5150e1214316879d0aba1fc42ca4485915a288447289cb14ba252c4f6831d09b910ce05080090d1a01242438b56874728f4567435184fe0a6c420815b031a010405b420f8d1a121c00482571f8640dc1c890d4814302c412b80091e26035410786070bf6180c30685390a7610cc1a891db15e202841d19195104e2b44026915087473f6450d853b0c1a181c00483a3036a003c20c916281433f6450d8009096e02840da840f07450d46107853b0012095c8a5801f16ce458c20b84330162095c10785372262038c0da81b70a7600248a28fc3041a286c3038f13025a0b7c1db83508867083c00482dd87222872107c0b104ae0024789854b01aa15742fc85ff0c5a083c50d8fd905ba476c8ca8af10a1a129c1d1811d1e8e06d4361800f097e452405043a384ae002478988310bc90b7610780b10aba18bc31686290bfe17e412b80091f8640dc16e8fc3041a3f6450d8f13076e0d4445689f111320b3416f81b5026210641c3c00f1f4212441c64351a35a22b216ec20d14363c4c081824706a206d409691c8841f083c0048ad107220b72198c339067609a418242dd841e2bc4058855d0012152c06a82dd216e0ee43dd80330a2a27f216ec9fd01be18b431485f904ae002478987c70aea020c8cd420f801202c42ae85ff03c70e4406041d18aa204b616591f50599040e7ec80e3014212447d040c18012017c06f80e104ae3f0c81b90d5070e124411080a71dd643a200dc0471301002605880c10aba14dc3038b8104ae152c06a80091436040c0e88397025a006c7668d2319163b0471e8035095608b43d68eaf1c1a13644f287f480370e5c0968fd90c1a180c30380d5003613648d987f5090a07a441c81b703c5006e107801b19a2346c4ba8c3080370b7400d84ab03c312a4764401b806a014c3d68e0b1bd6130c1b581bf01361afc00d81e11a910b766308c53190e06fc116809b00ae12ac0208c8106d6073c00d8c730d7e11d414e864b187602dc07b897c841f32446968ec51c22390c0298035037a026c5af836b0986006c35f864b016e03d46be41d18162002408180c10aba095c2a580d503a23b346918c8b1ba61b8401a84ad22961eb400f91b31c190746058800902063f6450d80c10aba183430182570a9603540e884d92366007c241914b02ca41944ea8cbf12f2215441b83050566283a0e8d1bf0ee6377462587fd1b95040e00480b10182157429b8b8104ae152c7ec8a1b0c1a180c30380d5072e040c09681d11092083c26c91b30fea279441c8485090607a40db87bf0fce2b64684420f894e083c68a8ccb133a30aa107c4a70462316c1078de683a30e5c0818fd90c1a180c30381d109b246cc3fa8839090a07a40db8ab483a304b406a81d10746129c29982dd00ae19ec2c88513045e10cc19882050f5a454401b8ca08663309c60d8c29066201141b585d9219510ce1db843318591646610899d19b50b7606a8cc9183e330c01d836b0a2608bc54686b905ba331a299c0d515b90e8e06a8c2f14ce343c6708d19100a144c258803b06d61ae456e82dd8e3a14a42ec833083a30354118823913d2074425384c5074615a40eb803305ba166c27487190d7a400c62c87ad1bc90b760eb8019002e07642458fd91436180c30380d505ba14cc17082d9036a183c166827b16d6453c285844d066115a611c829d0532157c01a89388a670edc62e8433840a266a16ecc4d1bca378c0298029053a0b721d1c0d505523784107c0350f59074671f8e331c4a3d3c198801716d611348a7412d841a3f0c8989017076e038c0f481b70a65040e1cb81030dc208347e1914b22620edc00f80e3133628844e58a53236606dc4f889f914b20c1c34086a90ded040e7ec8a1b0c1a180c06a810302ca2bc42868d950ffa476c26c91b313fa0acc241885a82070e5c7e1914b076e007c4cd8a5323660eec0e88aa2801300240588257018215744b1860d0c062e042a580d502063b346918e0d1d82010426384ab06d61ee40e786b7040611d431b8dd309d23b742cd81e9131d040e00480b104ae03042ae896301c214dc301854b02063b7434681e9094a2ba476e81e912c6180c7e18ae282070024058854b2066040c8328ad1098a04b42cd84e90e321af48018cbf2236414a096c1030162002483284c515a240cc12b80c10aba258c30686031702152c06a812d131e11d40e78cbf19a2446c4c041cf9f92400a096c96301be038430381e913fa0b8416c807d01060224096860f000e0b343c2872502a61aca081c0b12066002412b854b01aa3f0c0e784c50206166c27487190d7a1b6c1f283bb22263762081c0d50a9602c412b80c10aba183406f800901c2452c00b8fc312c6180c5c08adf0b220b840f48671131d002600480b104ae03042ae86030f2600240588257018215744b1854b2066040c2cd820f197237446c58dc5098e))))) (q (q (q (ReplayFast.packedGroup 6 0x127416b40478eee3f0a021c04700851e3e1a3883a8f1b124424484990c111dfe24884890a091dde81c8ef48ee70a9442e82a08aeb147c816857504451d9e460890911c106560208194808700fc0218ca08e87184c89747259446296216dc49305b51c6e828894e8e330c84500471787b225ba37fc53f07a91bde4cd8a5d09ce296a372cbf30856165c02d46c392ba255c1ec895a8d6725745198a9720322a7a344c95d09ce257a340c2690602180409646778f52213452745bb82fe05b22b3c62d0acd139608884e486c306841b0456f844e1e32154c3170551119e02285ba80ef00f403b42dd8ade0b721a1c29b05d6122c244915b0445048e0d28122855f0d0c157436188ce0d82339c2050ced16fe37f85be8ce344d4198465f911220745184655972e26ba147ca2d07b622220c6c2df0a921c140248f7b021a0632146c28d051e35b22a4c0171e4d028e0518548877b0ef41db4647876e111c1da4639802e1f32306d08d0dca0992305c2c90dfe043a2fec8fd038a0b122f2ca8f146244bc47945998dfe1dfa2cac0f1032d14e64b0892f0a71164648b8a24824f29ec4748a25129e049c4ef457585f20a8a2b4c30b1425157e0a884608aa306a446c4539940624f418a8a368a6f24844e9832113c514ce05483ae8a2b0cec305833689df06cc06f807f010a1e62275d10d0bd9137673b8dad040e31b21c0c3811b59053e0a7870a824f186409344b78e860a8a259c0c31fd112b63d08dfc86a3183c054870a868b0d141a844859e8631ba122c7850489120e31688d30ab910ce2ae8f0516d5106625487ac874731dc1028dfe871337d41028c6e84e709bc13982d6870f06dc07143819be6080c73b4351811e19cc3cf430392ce247c18f892285eb0c4448f42dd85f609f6078827c85530c2418e891c84af0d1c0878031032e03c4166424782a2197a10fc4ab182e13a2107c1070f51078e17a8339029a3d4a0e9c3eb0f9d074667f826519cd06560228c94832737d46d782031d0505263c78cb2828704243d4411594aa29744728a210207042488240c1936a262a058c26b022902867538ebd1cb243646b84039990631dc61c90d918c900a62538205098e1b0a00dc5ff0c1a1572008ce1d1b5a08ac73c4009801202c400d862d0aba0b74058801b0c5a1574782859b0022030c12b80091e26152c06a8029007216cc050882716cd02867ec8a1b0c1a005424181d71e9e0a640f482fd119e344475d8a471c0a440c7544039a37e41940b284ef0e32191c01c805100cf064c6c74039a3d601d401c8cbe8053452c00f9163082e2d9a00dc01b0052019c7a3842314e20022033c0290036002434680490112121c5a64029803600a40da811d002202c412b80091e26152c06a906500ce06547ec91bf02ca3d1c00780010c921c6c06080a10719030605882570012004400d80291e26019c8df8f47036a038c0b280d5023a0004324871b083241942a5914d014312fc27584ad15ad019e00d8655005306d400482571f8640dc0148195020610641c3402984ae3f0c81b8009011203041a28246803702c4061825700123c4c00d802905be0b8414c8067059900a6014801b002202c412b80091e26152c06a814280cf286c03380a082873a146fe8d031d3612ac02087ad055203ce02f80a187222fca014c01b002202c4061825700123c4c1068fc316d2083c25b84dd206e0edc50d8389071a04b416f841318e637f474d82051159006e00880b10186095c0048f1301aa006c16f82e104fe03cc0508029143646fc0b2883110aa050c4bc80510966074c65f402980be00a2050c0b100360b8413f82df0022030c12b80091e26052450d88310141052600d82df068e078c00440f38162006c170827f05be0044061825700123c4c08c919b14120286058825700123c4c061812d068e03540e8821f01c206cc1d088cf1b823aec7028c81095a4622014d0550aba18bc1c8842a803700446db80b11d36095c0048f131bfa131c2a5801b1d09004605880c304ae002478980a10866121401480110c5a3c142ae85390b6603cc2108a6481e7180c2cd8fd9032a286c20b8389002a120c0eb8f4f04fe07a418188cf0ad2341c6868d132306327a014c433014200247a3802908462992014c1b50866286c05080091fb2065400780e31f1e3d1c08e84850162095c789841907122d9c243855d0c5207647ec8a1b0386035414e829921b60bf407981490066233c2af8939198e341c0288028802310cc50d80a10162030c12b80091e26063400840c38bf2427a008c0a108660024061835114ca12147ec819514360b7c1d18011002a120c1c081db03ae122c7aa8599108207a423c4011890a10cc1548009014210e4258873d0d7e192c35a80b1074600ec7ec80d5071a458c243855d03b217dc314801086a310cc50d80a10162095c0048f1307723c1429985f9031b0b2c166829905c1030e2198a1b0142095c0048f13080615440508433016214542428fd901aa0b7c21c82a9074612c401d873d0d6a1afc32580c30aba17dc314801103b2075c19b848b00323eda008c35704fe0a6c420835102b6002c008818d152a1f946a640c3890a10cc15480a1087212c439e86b90e3a1afc32583a31fb2286c2a586030a6e15d40ec81d70916006413c8305106e0cdc0d9845f0bb2038c061918f0a51) (q (ReplayFast.packedGroup 6 0x1ec7f1903908421c92176c5af00be03cc03d83490d1a122402486d10fe240e4070842121d22fcc1de83ea85732044505831514a1096e59786230bc9096618d8a2b064e24ea02ac0551d5d082677e80c280bf017c08ac34900f7205412c405f80be0b8416f807b0122045422981e90856165c23c82df0122114c21581190b2e0b840f4800904b6037c8de82b9225209542e281279eca0f4a08ac05f05be01ec048800904b6038406f8a1f024e04542cb811908161f5410481970c620944428819885bb40e43924115860e10ac228806d0229049e02f82e105be01ec04880090a12096c06f8a1f024e165c08c840b0c620ae42c985c5033225cc1e983830a3a12f421842b9881623ea093c05f05c20b7c03d809101c2037c5d490e90856115409341d3846634b2093c43f054609a415a875080bf049c02f862703a60b442c7807b0122002412d80e101be0ae422e82ec8573163c23c412780be189c0e9858f00f60244004825b21d2287c2d8840f0bda11643018fed2222150c2c5405f83a60b4403d8091083a002412d80df21d201b402f830706761454082845b08961ff41e9879d0765017e0e982d100f6024420e800904b6037c874806d0b5e103c16e85930572150c02f909b08b6049a16ec41d001213ba0e9c07b0122038406f8ba921d20b5c16e845d0a660cbc2248159081e074a299c07b1752024406f80e10012096c16e82d703d214cc15144efa07215e4392836f8f1a191a16ec2d700f60244004825b01be43a416e8ee10ae90b7616e830700f60244207841d0012096c036903909dd0b7603d809101c2037c5d4840f03a616bc16b800904b643a416e836f0aeb164c2ba436f80f60244004825b20720b5c2d780e101be2ea420781d305ba10743158091083a037c874858d049a15d216ec36f05ba0a8a315c091001201b43df84ee8aeb15d42d445c58b2647cc048800904b6037c87490d523b21244096913a8b8345d475d4435876e10d439f42ed8c06093412885ed05da0cd215cc2d704aa0ae428a85788b271d1c4e6458d8122037c00490e910620e4c39245338c4e1714278836f033209542c682f703a5148e52f8a5d11ca288452a874314be2884190894a89af28a42738a2686370c6c18c895480bf024402f8543071610d426b44ef91d6246c343442791d603e438d430d92c21c5c49a407b843a10341ca807a815b09a440f86010b2608642e086aa80f701ec0568258828728541868a9a827b1574782914e815b02b47f18629221a030c34c83912072108416f807b027a01b40a183070219050e15182691332043209ec421015a44341c88fe30c5214f481c82df00f6152432383b708b6148409e825503120cc42bc413d876e0e6421080ad221a030c34c839100f6152481c86470a42116c2238b1120663f8c314861105be152c036805d049e46f40458823060e00cc09e897115a20dac35b86d50286109c270c7e711bd109e2138109111628e41ed8a40884f25c43ed81291496250c52286590de63f5a0a1c33d08d63cbc35783e907c202ec82c817b117e04244b4410d8cbe061434b85e5021a0f6c4778143150504364318143114102b612f807b843a108416f80ad00f60c1c042807f01c2037c004839100da096c11e903902f2043477a8427032e041415c82550c0607a48b3884f088a1ff2086c00904b6108416f80ad052e021403f80e101be116c22c810c896f19dc3b38902884f0544299407b843a0e44056800900f6096c11e817909de041406f83d1060e00241db841b084d0af62c188f080f7108416f80ad052e037c1c883d1060e021403f80e1001201b412d823d02f204340f48395076e12f4291863d203601ec0cb8105057a043c270821b092a1e3c315915319c64414329407b80da12dc2c0841b00f5148e12d823d02f2095442581f7092a148c2b8843080f7454c67187b50f9a01ec329410d847a05e44128339048a085c086819686c304241b0442780da1ff220bc3d9150502b6042807f01c2037c11380ad082e0b8416b858f0fee12dc0cb810f0156109a25bc187059a092478e8fe4884f01fc05680df01c20214113841705ae1fdc140839107a20b842138009076e1f1220bc0e101be02b4042807f044e105c16f87f70545105e11387710062029c0cb82d1082e12da056c08500fe03842b780ac8af32bc450440ad815a087621082e0815b002412d80df08420b7c05681e9237a0952056c421010a01fc11380df01c21dc4018800904b60b7c2bc80ad02a608722bcc579056a0a8a418c4911ee61aaa412c23d02f20ce41228305032e180c15c82548e2f2cbc38b458b8b160ab23f8c7f104bd2056004825a85db44f415a82ed032d1dc607782a285031dc41404811926e251a402c44d14d1200e84d83d28ffb454c3d48ce28fef0ad40778ab1032d15d62ba8254886710cc1db47f580121fc67f182588fd70df41d384308fb72cbc3f381290cb61c0476a87da8fcf21841ed88da8b77061c2dd47e18aa619ea2cac03101df03bc2ca47cfa052200a3e6ca9d146623d40818a908b1707dc2c547c78bde0eb23e0c5ef0765146628c851d06d22d422d9c6270b651e8646d88e107b2237a2f7c5191029049e0938b2f13a628ac46b85ef127514fe29f83e68f3b146428e85a88a8742dc5b685430e191e4e41282d68eef0ca418e89d8893b) (ReplayFast.packedGroup 6 0x60c0c0818d09761b44283801709a611cc1ea839e88db1d441ea91e0887b108c00dc01b08aa006c20d843d00121e3a21ec451003505560aa843c821f18b43fa401b8036043c241436f8ff6221a1afca6b113a0f6c53d42ad921e02d443b410f803616942ac862d00121c1408a819900f6043c907835f08da061c0bf818f0e72147c203410f803613e4004870509e615642d28115055a159c0878093066e0632087c01b0c5a156400487050b4a159c08a819906de01ec27f810f0da2005c8168683073f10d48f0410f8b4a13e400487050ab213cc08a82ad0ace18b41b7833900f613fc22d89fd1eca092c0874383835a3b521b7c2a50da20064404425990e621e4433887c841f096429b40c180123c148f0401b818210ac7af836f0012006c0618485107601ec3f8853d049618a4408830707063f3c10789ec87070edc223882b02d614840558a69032e0e941c190ee86df0dbc060842b1ebe46dc25d80090e0a3f0421884d308560e7c2ac84e30da2005c1d28fcf13da297447285a114b10e961d2864686f71bc4512436f818200242a5836f235a0dea242c0090a960dee086887486df03040c6836f0ab200248db8115085627f47d086771de60f547b2840305e611c21b7c18d060e138c060800908563d7c24291e909622b4c3018c4100e2220c44388af1135046e84e8590821b046c08680db18de440c627410d984a33e401d810d1989046e63880db1a0104362638d010f7233e2060c54b06de030403d823d0d261f14299877481830dbc1cb8575021a0dfc1bd8673018201ec1e9844b213503060618f050c520ce417582c7067609fc178800903720ee400d854b00f608f412587c50182065c1c4811b01ca1f9a339cf050c520e5c1bd837f0772030c886801b00121c142a583b708b620ac0b58fc31eca0f3419d8197047a0bac13f87c5058e15c408d87eb01ca129433987e78fce1a4a339ce8318de19cc6fa47e780821eec05a80db0fca30da349c5231a02209467c410d80120dbc2ba87db072e030c3f886550c2218a48d68523021a07640eb8487002a20f2086d1ad060e0a6c163840d0cbe1d8c1a586ad0e76061408680db0d2622842c18c008eeb08c43ba45338fce08c4299483ba3aa1f9a41ccd07106338ac1188ea88c2f02a41de457580f608f41b7854b0aea1f148a386170472148c68088259de23312408ca070fce1fe611c85228fb720941db47759c4a387c6f0858b2161185e73b8c6d0ce637ca185c36b0c2e1ee215cc30b12c21b8c15c46b98b5a01ea2e2c3db136d13be43883db12c90dbe08a838f0ab6138c004870506de1dd4408845908e20c1c224c58100f616b4304436f881a13ec22481d904fe1b440198017022a0e3c27a855b0ab2138c00485c5060e0a6c03d85ad06de09540c782c509de2fbc21c85430aca3c8c3048583115513be22d843509dd0dbe18384e3001240b4238858106de182632f81850ec643ca132c5dd04ca359a2e2c1d9022a002403d87050a3a15d41b286b50c6a0a7c23684310c123dfc10c89990ff237ca224c38f00f616b40c680091062112422c8654889317642a591e9090a12c41b186b90e3a14a428987db089229a42e24831906227f4004865508b61d52418c9fd0a9617140238825888e29a2410c82101ad20564dc83db1389204600487050eea17b23fec4b121963d423fbce8318de081c6d747e798e637f41028e9a8f6744e420a430b8f66230c471830b11a91f6e6c98de10402315215cc93705711e3e7ae878e8f9b21d405a890c8f9345dc68047c59d0a3a6c6fe867918e51eae81684728f4701ec1c3c0c7070d0e168ec83848f3b18bc7f1478f9f9e30923b8cd4f193e08c46b947678c5615e20fac1f500f51d46269883e8e871d0c6124603890a1de411b8d850c06310210dc21b04a91d0e680820719651cfe1028dfc8e2f404c7eb470f87aa03447f043859ebe0e145b984db059519e65fc90e10cf11b962a3868381a6095233bc8750e1e268a334c897016a253a315c24900f5189e03888a28c07014426145c58ef247a411b8c411b6636c406d89e887130e2474141fb849207ea006c00d0fd916be03d825f018e09522c9ccc10f46367a2c6d03904b9162e01d8045186d15d667c8e6f04723a122b7cd6b1a9a08c464e45439c9e384c1188ce68a67389462a82051bc1148e6808c25040a331228eca3d159e340a0c6cac9031a2afc6db44ef908201ec0c48254896f0bdc0ac43eb8a4e29ea1a4c07b018e2b6a18dc4bb1f090c3631e89fc860309348a542ed801221fa13dc7c91b59096e077827a831b33dc6d682371cf1043e77991e080bf0bfc18082170cd1016e02f8edd053201247a7806d05da0b7c087818d08362fcc3d5805b150e2c1c22a8522831b043c0c680e105da0b7c02f80f300f640e476e829900923d3c372807f0ade0c34206800900da1f3412d9152861b002403d9039061a2c1c18d8933165e454a18dc6830c7a44a2186c46107e614e2087c45100be06341db80e101be002417682df01e601ec81c83491dba0a64346848900921b447a781c300da1b9403f856f10ca065c0828119021e2c44055845905fa0c3425b80550aa6082671982311a1d015672d8d731d7e3aa45ea80551a210636176805f04be08240c642ed80be03cc02486d10b5e0bb420e831a841f23941078a208637))) (q (q (ReplayFast.packedGroup 6 0xb7403d407d84ae108c8e8808301e2089c03e8345035a04543cf82a50d1a0a7c245827c84af474404181d701e206b40c642478ee60cea078c26d01e2037c0dac1150f3d05e600482a8829f268c12b8a7881e3107c1d7841100123f6404480f104fe070c041807d03b6121c2448b6d116e091c0d681c3023a0edc054870b01ca2fbc21c91c30add03c60d683af1fb2020c03e818b0312061c0da807b047a05e40a78665048a20dc15080f10bd611e413785e7058213c21d7cfd9066a01ec0a7823d02f10dfe004850886e73f6c12a86e522b10d4625a90c485533d14392428d85520a32123c2470e490d1e135835085fb104485b42b9929e29dc53a8a251422170c60342ad822a065a147c179047a01ea137c0a7096d09b60da81d583aa038a12bc4e714ed06b60d681d5818e01ea0d6c1b50272038a0b7c239197905662bc81fb13e1054e2869064829f054c0a741558cb61bb47ee87b109f905463b181ac80ab1d8c02a81a5111904ee1158ce4801f003c211821c82473c9415b83f2815b3aac729828b1add01563b181ad11bd003e007841b0842108c206870508b601541c784f509f61f642ad855900f60dcc2d6845d0896032c05686970309032e1a387c7075e0eb415d80ca80ab108c2108669072e4434007845b083610343ec807b02963f8c30886290246266402a89ae82470db459781ad08ee1c0437688fe815b0f4c4cc8655015a015645185e511e5003e02a855b001d033e4448b2f114502b6597828e80bf01c4091400f884601542108669072e18a42fb85f9081a1c140078447076e017c25e80ad052e0ce42b887eb1f3a29a489e87d8815b19a425e83970e0a0a8c056826f0fd629a42bc40ad9eca15e202fc00f076e111c2118055084219a41cb86290bf617dc2fc840d04fe152c3828299053a15c43ec807b054e02b424384a503aa033c17f805f202a29a2067c3970e0a3d9433983b90a8e039446787710e3e00f441883651f621adc05a816e815b076c3f58015002e45ca007c42300aa10843348397083606e431485ff0bee17e438280ad053a0a5c19c804b0fb201ec06782f1049618ac10b800f04ad033e19c884f227a01a42af40ad884601542108669072e106c31485ff0bf617dc20680ad090e122425e81d5053201ec067846107e604ec7b28155044504ee382867304aa40540a88822815b108c02a84210cd20e5c31485ff0bf609fc05691b905461f64134807b047a0ab2056c41b0842108c206829903b61f6403d8015002e006405683f308c102b6056838d1e760f4c7b286e5104610dc0ac40ad892207dc82b82230ebd015609d87f509f613d41c7841b0842108c206870508b2111c1db8a6d0fb209b403d85ad00aa02b419c405594d2015413482fd1dce185a02aca6904da01ec1a382a709c609fc1bf8581056e0aec15c851b0ee200cc02a871f106208c41b28e310d0a38521bfc4710bde1db42eb80170da225ca136c4a104da1c4209dc7f509f613d41c784e30836108421187050fb20d1c09d8307052e0dfc388844908f10dfe38283390ab20dce03d80ad903e0aec056413b8fea108c210841b09ea13ec3ec8347071e138c382813b00f611842d6801d06e611c429c85810c110ab646791a1055a0dfa38fc7f3008a341a38cce390136346a2f2c0710bc91bc60208c1a86071ddc18141ad835a206a33cc31f1ffd077e59781de8c0714f48d940dd83563f4406e451b84aa1e5c2f3437d86fa1bfa10dc3971e26006a065c0cb0435094e28d825283d70a2c0f54351836a0d42017c359005d151e2a3830f07510dfe33c8d06861f0dfc30142a986460aa4187892a8ddf0c040cc4325862e0c3c1928a0c8cf324946218d870cf236fa349c8030dc90bee8b4888885eb151c06982fa851b0aa417a89ce84a7094c898427b84f60a346dc82911a6d1a0e0d6886881db36b40768e748aaf139c2ab46739e763e7412a4669821a0b7a123c189048e0f42068c3d31e260342301c0cd07a90ea601880cd075117b62c185568b23058c3f240d187a20f3c06891b289d706240c0816c85f70bec1698196862b1ef4275871905c60c543de457594fe29ec1ec8a6a819b03343ca45699dae296a278c0ef09e1090e12182d88aaf186c2ab885e85f7065c17d825a8a6f036c65a45338dde13f2275c5691455121681c8ee10dc90436167805a80370434212801a88df15642b341138c5213aa086c10d0226006c00487f10c5e108c38f410d88b60432236c74908810dce85a8ef506e510f64a783db12990436086807b0c52044c7f1439f9fae29121b7c8a3016a256a0c8c9fb13ee0f6c442410d80f6064408980090a961e7408682588323044c03d879d0226148c004843d06de2cbc33441838c521fd20b8c045007630e209dc4950bd9044e00d841f0012006c2ac843d02e2060c09d8f7d0c7e0644089846c8307116c1cf801b0ab210f40b8846f076e060c81285788307006c7e18f650496060c0c6439f8036156421e839f08df12ec3688507002e46dc31f84d307aa191a1cfc3b713fa05c400d8fc31eca092c1528183809620620b8c01b0362060421e855900f63f0412a817103060cd419d900708de3e1c208899e830705c4049818c82e315640c0807b04aa10f40c1855b00120e7c0b884bb0da2141c00b87aa82e301ec00481711eca0f4c1db91e0873f) (ReplayFast.packedGroup 6 0x30f41028d4b04a701ec124823b8476354a10ac2531a8608546c042539dba36047768239195508ee6c082311955085611b8caa8423036c20c4203887e10aa0fdc451085507c6360863500a60eec108837680c73f6c372806306e5072e7ce82c683931a3400d41c784be01ec29e825481df0c9407789d906122742077c313063e273a076c3cf04a60f42072c5a508dd03860c3818b101d02ce00382e080ff03b473d4079896a15f2012c00700b6009202bc2dd1aed00fe20d8652805f00bc11b8235198d00be702823319a1009627b81fb007e00946738cf91a02340c2a98cc5022e32cc0e08edd04fe34141c8856519f632742558fb3005e1aec292863a807f00940fd84f7007e27f421c8edd06ae451c020827f17de0dac35a86bb0d161c8c02b8e271c9e37f46b5809b091e08540f5405786ae08c47128de11c2606f4263856501c21c2201fc02503f613dc106805700f200fc8a3804106d61ad435f86bb0d1619d4391807f046e149c0428edd04fe154c72691a51d3902162a98db480ff13dc8a38e9b1c9e37f403f81cb0406204c88b407f860e36dc11d8edd0cfa09fc74f8d6b0d3a15942478467200215f203cc057060e083401281fb09ee002406a8079228e01041b586b70c6e01fc74d8e4f1bfa073c263811709d208ec74f8d6b0c3a19fc233815f0eb501fe00484f703f6009402b80790082035411b807f04fe3b743dd83b9010a02ac2908ef5076a0e4c226833a810b13dc6da80d507221a5a03fc00909ee021403f81fb004a015c03c914700820dac35a868b038e01b406a80ef076e02ac7b2803105c603940598267225a03de2b58e98816701041b586bb0e461ad436f8e511bda355472581cf0f7606f43f68fb1170e173460481a901660fb484b40ef8012010418380d5039e1eec23a83b9064501e67428e471d0637d427d84a7098e36bc76e827f1d0e358401e80e901de0edc73f809d00f103be6b080e91d0e15947b282e3225a3a043458b210e560386292857c80f309fc4d8883300f214442928e7f101a2a7a03cc56503824244337868f0d4d015e012818d053e3b72012c391004900fe74285531d0500962b781fb01c2037c03f808509ee035407784f7004a3a6c252915c804b001c06f80e10392458427b80d5095a3a346fe8e9306b212940de8057013a300c1dd80790d2e1b243628635119600fc325867500261b5c38981f1016e1c9c07b83e3004a13b2256c0df01c2072406a84a5095907260e4900501561652256c2370d2d03be0e48d0119f62bdc6818cc50aa603bc33d8031015633f2252c1c901c2037c27b80d5095a04540ed80ef094a00c404a80ab22c20edc2f58d0119f6340c66287e119f917ae00480d50c6217ac7458e830d963a42318ce851cf235ac0b18b608bd7154c11c874480f3072403c814901de00c405587a5046e1a5c6da456f93fa1474256c29b1db909962a984ac83f7002431e851d04ca07ec7ca89fc84cb002431e82651dba27f2132c009084209942f5841b0c61099603d81f7054e01fc8d89063038a021427b856f0bb2099425e849503320b04150426584fe002431e81db053612945f7843906c61ad435d868b0e4609948d18e4a8adf09fc03d80090c7a0a9c03f80e12362071406f8085048a101c15081db094a15bc5f7843906c61ad434581d10bba384c1188e4e8d2f36dc6598db11b66154c4f44685800e00243d046738c3e43c203ac20500e919a614c82b30fdd1996003805a8c3714247c5801a8bcb17946d58cf5046e39b230bc4f704bd182611e8fc28bff13dc7ef408f85a22c62046c08d000e023a2f2c5e51ca10c0e06d83028bf701448a8400d801a1e222f2c5fb1cba17948cb8e6a8bcb39b467a85e518d6129c731807b0e7a08f435a8ee504622fe470d862b1be117f611e820515d517ee67a82391cd917e625d84d3071e42b22f2ce6d00923d3c72e823919e9175e2fc82428ba70dac39e86f089eb1d8c1a94227844e13d22e1c2e122560b7a2dcc5fd03fe006a2d6cc6918ca178c6354571809244ca28dc9870aa6146c0b7400f8012003a2afc00704bd15462b280e90ffd151e0d38583210914e653b8b2f144d146e11a89868a1b1434310869a8a1b270430d89c2804b06a401281248a0b36bc27dcab719f113de003839521d2002428485a50b56045427b84fb1e92443c4fe44fba05a1bba27bcf4900120e54887818c89eb13dc3f144f1993232a41158c94832b010c0ca44b7a07201ea24bc4971462069c4794497835e1542247c28b21a5112609c805a88770064010808c884f101421543c98792298217bc7cf05ee24ca1d9c0070012109a1d7c05123d50d1e18e9152868b289418e894e82db06cc7ec816c86473cbc8a943038aa61eb20cbc2b500fa065a17bc3d905ee24c4184893e85ef0c4418e8a0485bb058c68d42d3a036415c1c6425784ae2922053c0a9014e0b4a154c90d12a6139c4a8427d892e123c2824127824e1212137c5d31b9909b63738f0284af28ec1ec8a4c828f08e462140a788760eca044c0a701de0bdc40b407d814e0bdc851825a800f09b408a80df00fa02243cf8007028d07861458ebc835b2d7c0d68ec7095e3b120d6c4a703c103c64b3830281070c5c191893a80fb06b403e818f01be3e3a03ed1d101e2089c03e8257084606b420885b90012107c14f8347076e)) (q (ReplayFast.packedGroup 6 0x1a8c34f86950e7605ec390897f21ca02f4260854d0a1e08fc29a432982360c4c5af80051f661aec39186b50d160fbc022835708920a7414c827f06522f5c72d8bd5190229f407484670aca123c835819d023e01e43098493827e41840b391fb0e9a2a54027817a8653046c1898b5f000a3ecc35d87230d7e195c35a868b07de0a7414c827f089a12347d986bb0e461afc32b86b50d1611340228f071cd10c4e08d829d06260ca475380050236058c68c432986260ca42494151806e054227dc2a71dc10ca60028163053233ac19483ef095209fc256449386260ca41f78449000a0a740c58c770926341a194c29d00ae3aa2189c313000a0a74683811b1d4e3aa42248c770316124c1f74313800a11240c5811b035a0fbc14c827f062633ac1948d1a8627001422483ef02360a6413f823906263982276c05321bd0c4e074818b035a1544080864f06261386345848e87df0a74270829d000a046c1f784ed006e13ec75f8d1308f7154c118831108f513ee13f829d000a046c14c85e501d20fbc276859104cf00dc2f280e904ce34c2276cebd1da608e4697426784ce1f921f7c449053a320c002829904fe32242f280e907de1f92270cec91d56134611c8d1c8653178c2a84311840a42c2133cb9b0d6a1a2c2a983290ffa12041888266878b0f143fe447b9c6e18ac70340f581b6003408f80f502ba3ecc35d87230d6a01141ab8553046208443e981cf08f61a2c0e085dd20d602f41a0859f0ead0fbe02283ee895b178c2b284a58afa1cac3458311091d128614e8d06842707041ac8053098a18ac71585130cde26b410980128927154c1088dff0c5620e2246ce5b02c633ca23dcdef0c56385219fc4c1067d0e96729823919d50b6e093807a84db03ac13642638aca3ee20c5c03d0315046e2fc811a831700dc0228c2882370b6c22884bb038616c4007850709a23f0425091b708b2062c004811b085640441d2411b82b6138c16782dd0936046c23b87010e760b741318b2f21ca28a2131c9f3165e27aa0c5c451053a062c16d85b10012138c13182cf1002003c49d886b12a6249c0d585850ce5098e14c84bb05b616c4004800f09c610ac7c5845b2036249c4a988bb129e098c2d042db8b62157c16d437d8cd61d0487242db8a1212ec7c2850305b62d4414c81c305be22940c7837d2022191a232cc23047231a21dec4af096a3aa20c5d011031212ec0c5849309320ef41ea853b0eb9062e25d818b076e10dc0c481c30dfe2dac21a8369077a1244283800f0a310b960b1803d01d215941728f4d0201113625a80e90aca2b82045c02501150fce0748fb087df058c1948c29184630cc2b282d486a3320c63b846718c90b561a8846484c7467c43541fb9a4a17e46974005842a001414c8d5b0aca07ec16a805b1876166c13f91ab1aed07ee0028ca9042a07ec6be84a9089230ec6bb826307de18ac6a484c7040a174c3db86b50a963b9486b825c87df001414e8d51045a35ca131c44903f600146bb8ca9042a35f42548c3b053a35cc14c8d5b000e400c35a8263054e0b7a131c68b1dca2c543b78d490c5635420fdc0051aee001410a84b50bf212ec14c81fb195209fc2ff8215096a174c35a86350b62138c61d8d5b1af607042b28053098604740078f850a06352426880a301ae3c7c296826314360b3416f42639876036c25a85d30d6e1b5402082630bda3c8a131c3e90cba22ca0fdc5f90b6217fc25d85091f16002465485d30d6a18d461d8d7b1a92461406d8f1f098622441fc811d03f50886257857d1f4a0d9a0f3d09b07e63d92051c35907dd001610a829d053209fc22680a31aae18ac6a38d6f091a35c47a486d1097630e40b88c9f002e0c04252822304420b8c11e856506ae070425780db1ea211ec35a868b04c6079c38485250009129659384910a3e0da4283800f0a051236051829d1ade327c1b380a3053a09fc10a844d0532355c0e085650c56351c2638d6f06ae12bc35a86bb0e121c8c2928078814708e46508239042a0a6405185651935028e11c8299193608542f184af04fe028c246857d1f4a2e6a246c239194e1b4400b8239089a18ac64b82150bc609fc00284cd0bf2328a051c2390146329c7a48c1a814711343158115042a178c11c827f1836325c02484c7000a007c051846f804a0232002c357095e15f4395873315721af40028f50889b0a743b8822f0472326221fcc3b18d2324c2338c8688331c9422b894a828f30740a38c4a87db1084508430f8b7a054a0a8c0e90aca3e7a070c18901c1008e011830e80ab015423a815087c713dc04843d189ee3bf21e4c1af08ea25c4003868287771d94340430b894e0c2a187c015061d0ed626987b287671a1427042ed93be277436383db05d90e1600382d686e71e6c4dd4325800e016c184c309081e0c240128007064a0e142464325804a01b400483fd000e23ac3439009034e0d4c356865b201627d44f789f286470ecc3634309804a001c004868700da23ac0d383c91fba196c35681451f7629da03bc0e715f601da16ec2dd0c3a187c51242dd94f2189451442c7858e188c30c8a9e858f28cc30a8a3684a70f4c03d423b90fe02d44904215847635e41298d81042a30f43158cab1a96036c2fd42539ada0b1c6bf8d81042a30f41298d4b0402350c25d8cab217208e46ba42c7842a) (ReplayFast.packedGroup 6 0x178c2b28037094a1542014c0291d9200140008d3102c6039c074827f0fc900a614e809f053201e40f38028813f00040028039006e0a6413f80290c56134411c8d2b19a63d4413386b5235e07ea014c001002708bc11c8ce48003000414e8d13053a0004755803900263af475f8005006e11ea009c29d00023afc75580790532344c2fc8eb104621b2c71b81e71d6d000614e827f000a01e407380390442041c000829903ce20e2000c27f053a0014073803903d608840838001006e03a40e08ea306b6027400984ed1d41004e14e827f000a039c01c8221020e027c000827f053a0014073803903d60ef411081070aca00dc0748553042237fc10980f51d41000613f829d000a01e4073803903d60ef411081070aca00dc07481c1053200042be872b00263a9c2fc8ea106b2014c11886331c5602740f38ea28027000414e83bd01ce159413f8005002615f4397871d0e5a18dc39986db00f200e40f58221020e047c0ae8553014614a42cf811a8027000414e827f000a039c01c83bd02a1000613f829d000a039c01c81eb0442041c0148ea7002600dc07480db01fe1d4c32882a70c8a000403981e5009a464c6ff40298026176414e827f000a01e4073803903d60ef4110810702b6159401b80e9014211d406d855300520fa46ff86d304261a2c75084fb0bb90286230842d04da3a92009c2210bbe0a7413f800500f2039c01c81eb020e057408f80a10da6004c75380a3978a036c2a9823107d20f94715875707720efc77a8ea28027001414e83bd04fe039c050872b20d601e401c81eb0442041c2ef85d902ba057c0ad8bc7006e03a40e084e3097617e4750835900a6028c364868f0026177404b837c8147166c06d80a306fe2242051c41b09c6166c5e38461001e10b47528f850c1a37fc1be83c301ad028614e827f00f2039c1de8299014641ac3968637017a02842fc85b114ba003c20d913720620f9c32940bd800a039c34585dd054e18d411085db0bbe09fc14e8039077a041c2b281c1017a37fc7708ea106b241d426287090a1e162205ec2050c09028e00280e70d16123c17185dd054e1b04772829d04fe00e40f583bd0442041c08f85db0bbe05740af8bc70aca00dc07481c10b0a028c75380bd1d423b846ff8bf9047a0abc84a8ea3044a1f4205ec63506b2412c26280bd0e12143c33040a3800a039c34585dd0b0a0a7413f8039077a088408385db0bbe2f145e385650382138c2fc8efb07ba3a8428780a2844300e40738005053a09fc754835717aa2f5c1de8565006e03a478491c31f621ad4090811f23020b5434586130926123a0f5c29d1a22039c002803904fe1284027c003009d041e01b804f0d9a2f3a027c4af0aca00dc16a8f092302177c2ed86b5009e1ada07ac005007200dc07380e908920a7413f8fb902020a9c3288ee10c6e37fc1d18aa0813f17e47534045808a0d5c2b280e904420d9c8e18fb10bbe176c35a86bb033a057434587230bba123c83581072002161435086a30d3e1a540bd87210562025c28781ea80730a7422480391902001414c843f02c630c201cc449053a03d464184af01ce15945668005053209fc63b835100723c2405c813f0d6a1afc35d86b7033a177c36f86570e46027c2718f0120de31f209fc04505a9046e23e84e881eb112414c852f000a09fc08d85e301e9046e00280e701d2112413f8c8909623ec40b18c3281eb12bc2be87330d7a3c246428ff51851039e224829d0532039c2328c6481cf039c08d8299053a0e92073c0050532179408d80f5053a09fc073813f0bf22e8c5d28037095e0dac35a863509c63954029837520e614c423f84cb23020b542ef85db07b904fe00282990bca00dc08d84af06d61ad4073863504fe178c16a847f027e41cc11c8cec827f17e407a40e781ea17e423482990bca001401b811b01ea09fc073813f0bc6058c2bf85830bc60b542b084af06d61aec39184e3078a15542a78af307b904fe23482990bca001401b811b095e0dac35d87230d6a18d407a84e3053a09fc5d18e5500a6395c8d18c0907f6177c2ed83dd09920f041bb40e7800a00dc08d80f509c60a642f2827f01ce0a642f28005023612bc13f803706d61afc32b8f07053a395a073c4af1f62039c07e836b0d7e195c78386a50bc615fc16a858307fe158437586e90d3e1cdc2d1861f045e0ba4195411b853217942248005053a396c63480371cc212d41b586bf0cae33cc80e8e6881eb0a6407a8e610532179407a829d1ca6001472f8ff519d503d6002829908922d7c14e827f023603ac7d8848d0bca158c0758b5f008a3ec416a85ad0bc6396407a8ce882370a642f28005008a0a7413f8e671cd2395c2f1855305aa12043fe407984fe0a64002811b07de0c4c5af8329053a112409f833f008a178c7d986bb0e4601e424087fd210e154c733433f853a0a6413f80050892046c1f7831316be0ca409f8c651cb201142a983111bde18ac173ce15046233a211fc3f9170d04fe7d986bb0e461afc32b86b50d6e000c04fc56500f2176c83586130d1617742c280b9020e119c0ce848f027e11341ab804f18fe08fc09482e70cb20cfc5b8404f88ce02e40ce868b091e04fc2ee856501d207040228357047e0b9c2898709009e0df42608660809f013c04f8632847f16141a0810701d2070402283570d42)))) (q (q (q (ReplayFast.packedGroup 6 0x23d447982e9092e07bc20688f083df236415e88f50606069418e842111ee160c0f788c88607115c18181b302bd0c0e47982bd017d09ce139885685d30f7c43142bd85d2002431787f105d2107415e42e991e62cbc46c42bd89c6002443188d9035623dc4728413057a19ca161c41b11c908ce0a483e70ad1051e1748147046e08cc640425389ee1cc20cac3cd04a5010e0ca8042857f0f9c1924043808632dc01e8d3a84c729ec5978a2a82bf00947a240b98ad248148f0404f8516013a020c2311c2612d41458262800715940208357051603a409f8f0908ce0cc405c86b502be184c08f868b0006123a131c231171a0114709425d9e2613641ea4235864a224a0e9c229000e478a0b7c5c102de074c6ee416f846a05ba12bc4d304b9022e045808c845301247bd805d08dd063e372914c82ff0f2424d894281ef1a4c1248484806b00d4253830280cb095c0328ef7030e13540e2817f03fe0a9c16182bf045212ec04986d100662df40d085cf092a015c080833902b6150c7dc826301ed05fe7d783d1031e05fc071825e862310840a4425d871e43ba12bcef700ca3f8413f8093049227f2114c0651fc2092477b89fc832716ac2d28192842b09742788d41045235420f8ca5311ca069452b8a211122295452f80bb06c1079e44e8897110e406443541c18f260b82085c5cf067102f61e7840f076900b6016806680eb0edc0d240579ac235ac03a8c3709621cf435a80570aa635a42a583411a6e1b4425d8017193a0cfc1188d631a9a07c40768d65008e1484323407580ae154c6b4854b0c2d015e64e80571a9a08c46b5405780ae0d0469b4057817a30dc06d80751ad212ec31586d11a8a006c00b8051067e0c046b180ed099a19ec6b28f651f8629a411e85d502a214242818215038212d4308873d039e130c35a84750c6a3b941bc8f630216197402b8256817b01d46b48f491ad608dc69b40759ad608c46a68075062218ac6a24075846235343158d610aa612ac6a280bd1a6e012464e90030d6e1b5403a823103b635342448fa10472357c45b81b502d6079a188cc370b160c421a0c3411ad5096e175825a868308dc64e433f89a60e6a198c56505164602195cae51fb90ca6315833083973c341c684db03950c6658385b283eb005400f81f50b3106964a587cb117a0c64195895906520024436890f00e206947ee865b0e02106c494895a8653257418c832b12b2160c2cd890f0d12217c3a086b1127a1e440a2832910d90cae206894a8653001c45e431992be10844a543138f020542184c5270cf10bd6266891885d330c460e8235184d0b9614b87828443002438283a88327064c00e822085ab10b478142b188b2114c8f042af889610241f881b9086e0ab2151c0f90632028a14fc43d10d50a7612691448007000c24940458006011214cc0030ccd05ee001817a8513000c3204287800617d2142c5f70c522fda112c463044907c604e81f084e306ac3394199833246da136c38f01fe099e1ca801a84cb17cc42f425d89e208c411b8d3284b720d412d8215050e179212dc2890f4d08be07c80a2822b045456a4197822a065a044c115011101f608a807c845b045417a4225822a096a110c1150f81084e08a85ee8423045423c41fb822a208a0f5c1150b51079e08a857a8263045409841e5822a3baa0e0c11508e5068608a8470833f04541d04199822a0da20c9c115033105060a08ac282cf069c805416385060a1410a416189ae26220a8c1150ad90526392800923c1046e0cf81a111b2001c4444117822a06c43cc4107803209c430541018546000414f40eda0723f0c07640ff8a7640e438740e78c4e26ba051cd6f014630e42248d5e817b154c08b40a381ce34e46b98c9f0462353c3158d47014602f407ac03b0621028e0738d391ae612c42a5873d0d6a3b946af8051014600146b885fd04b9039e0738d72814735cc0518d3901cf08dc64f40a38146009461c80d51ae635bc64f82311a9e18ac6a3805122a2081405ec0bd1ae1035e2068f9c814735cc6b780a309ee30e400480d5193e08c46a7863d1a8e031469c80bd800a357a051c0091ae635c42a98a5b001235cc2a98d6f0962035464f8771076e01040e78fc30f7611d412483b9134a351c1928205187102861288fe08107020c4e9831d1241027e04f80a11b8608dc75f40a1846608e46ef409f998234c411a8d128027004c722822d1a6101e629d83b52409015e5c9878a807313dc0c9814900ae00e203ac0d5039e0f9423a83b90649015e255804109ee03543d282650f76073c1dc8475061100e627b87c88053000476e40058126000600080050052027c02b40058052027c03a80050bf23b02002c03900a60d64014809f000a00dc07380e9038201e414e829904fe437c68d8719013a079c7614029805200040028039006e039c13f84b515dd027e00080290bc612bc0738005007200dc13f84ad0aa101d607380290aca00040028039006e03a40e0807904fe06b404f80a102c6028c76282e5020238e4327863500ea3b041ac8053098a412c86f870907720e7477a8ec280eb00140008163007200dc13f80e701d2040432886450052098c1538ee11c16036c0288074814702840b183f28143159401b80e91a363ec41b5813f02c21ad42f0816709c1027e0008029035a039c002803904fe) (ReplayFast.packedGroup 6 0x2aa41a986ad0cb601bc7af8039118e25b44c1406f80120c32028d0c9162900de12e80f080533af4051816f1d72014401b8c7f005239da028c4af1d7500de0288037010e047473b8001043a3f3a01bcea7006e03ac1ae8f090d6a3b9473b80011d760144090811f1a1e01cc038806f009e2a5472c8e330cd2405c0ec8e0303ae08f424580190fd207b2039ce771d76000478486b50dbe2e1c35d87230d7e192c32b8ee5010e2f4c03986fb046202dc72c8e330016026404e80970cd2113c75982991c063f0c376823d03f207ca039c0f9181211442c186e3110101460758ea71cee3c2435a86bf0c92195c01b835d238603ec0f086691c0606f4028863300e602bc687408781fa3a9c036808701aa3aec0468dbf018a380c1048bb3072e0d42046cea71a1e12c40038bd3046238cc73b800103ae076480b8ebd0146005c244824d008a088c08282e0810f3a9c00380d5010e380c1db808d18fe00ec25c8dbf1d763d4435a868b1cee000468782311c6602ac7b2830105c63af405182e1091e041672c82f903d5021e75d808701fb31fc046c6651ced021e036808717660822043cea718fe00ec7a886b51dca18d406a8ead00a6454404380071c0646846018e771d66000416b8d0f054e08c417a86091c65021e68783b7046216f4719405d811a06c403d805d1dba02240c689fd010e092c40c845d066d02361cd8391096e0234004805d1dba15241ad89fc811b0e740048055011a03f41a786ad0cb60e6c02e8edd072a030c03680bf02ce04a408289fd032218ac16540fd873a00241cd839508b6060c54d8a8b07b622a2046c39d0012116c32f40818666044a02ec05d081a022202ec08904fe056c004870500ba02040438785011a01ec08e8057036a092c07e8438822f451c7d940fda28e03f2046c39501110176044839508b602240618391073a002402a808d00ba01b425b81850cbe187c27a86ad0cb602fc094810505964112046c4210299017604680090e0a017403d824f025e045c0438088811b08a431589fc80b30e6c09a81d3009200243468edd011a127c2448059096600240e3807d80fa22dc080414d884a0e6a044c009011227f402481d3087603b6129807a81130224024819f029a002431c81db091203b43234089801218e4180818d03ca02241cd8787067201ec178824b036907960a680891e9206344fe84590ea9067e0cf80090ae227f20cfc14d0736067c0f28b6d076e121c24883cd0d1a06d445b818c83cb10441cd419f85fa0e6a0a6c39b026a05341ce86b902910656069807a829b0e740a4808907360534024818d13fa06541d081e5116e0bc4201819f06710e861cd815f092222dc0da414d801244ca044c45b07420e6c1d189fd031a18ac2db839d029206540da814d01ee02221d1c45b074200242b843a1873a00240a4853b01da27f40249154873b106c20f839b801202421c9c10915250dfe167898486fb034c37280230c1d0de629d863f07a900ae293802a81af0e4406b4275871e09d206bc01b01ae47621bbc40b14e50dd6207838a86cf13bc4b543619e1a1d3c215428d883a0d84146836700120ac41af4367829211642ba4361883a05241b0845b0e350d8620e81490012116c14f428d883a10941b088e70a961a1c80c854b0d0e17640ad828d033a05241f58ffd06cd0d8620e840f084a0d8429c800906f50da60a48367888e29d21b0caa91f52406435688e914ee29bc32d80091fba225c038867686b71e341c9435790d6221c44e825b1129018681c806086ab002420d8107820e0d2c356873b1e5e05d654b8a8f135e2a64311817486a3288428b8a21000e02fc0d3800914b63f4c356873b0816295420e8a210012296c3118a5d0dee2d2213ac4d304ea105212ec30704ba1f8a1a3c3670e7a3092174c52713890a4619781c082e7031c28a40678c7a46b2016c067005a05ca022c28b0089058e31682e91e0902b605681630bca0a446ac43418a421aaa198c01f002e022a193c00105c105060388140831f134c004807b031e071a143c3031fba014c30c833d169213f42a38583095241ec26285730e2618dc31a870906aa1c542968286864324344d0898913521f34607428d8d0e1c6c190857484bb0a342e580f0845f0c9c11741f98b0e1334200406183f2018412e40138662004c689433180262faa192c995064a106c4d2432593820c944898f2e864b116c4d84303834e14cc84042e980121c142d385668277164c11b813a85873b842d742bd868e1b0a141c007001223844a280f913ad096e7d486f51fad073633b81cd05d907860f08e59052217920f0c28303c1094e29e85e6844337cc73b8c6d006a39e20f7c4bb000a186a0bec53b0441029e10980a6823713fc1294107833a046a070c027020d02260be80e080fb06240444023831201f2010c021004501de04c80768197459c065408982fa022203ec17d00f906be12d827a834702146db415f96da3f6c00d414182be11d40a0850d138e06bc48a81a303de1c1c23b41ef8d623eac4cb41419366002443d85c5001221ec0d78915016a265c03d81410df226fa0d7c9b3035e117c4e441af932e06bc1a786af0e063b520afc9c30836269a05fc1ef11f20b0c47988d9017e40640d240bf82be06cc05f415f857a097a05fc2bd058623cc05f815f11c907be472841b057a)) (q (ReplayFast.packedGroup 6 0x451c06a803b0f5a1fe46fe4029800600940118df300523b6407a40838106000c0464085804a31c42a98c7281070094315808301aa0f5c20687f7072e3e7401d83b901f636dc04287ba81f7081c712822b1d35020e0128035000e10ac07d8ee103fa100c08284dd125a1efc7b78082820b001c01a84270592214c18391d900d200d401281c5020a012c1d441058a2e288207dc0250fee03ec07ec74707cd03ee003803508560fe40048051004a0ff42738c711d1636d483886b50c5618d471290730456132c264855681e700241fb833f0a7d037e01280d501be08dc63983af1bf9037e01280d518820ebc6c240d99b5e0a4c74340c5806a00fe00487b522a6001c67181a7058e0d4c356873b0d661084206803f02ea139c5a4841680b30164048c025012101667a4813900b2107c11a80250ae2163205bc5090ab60b647e083e30266406c116807a804703146408c770052129c0118c651596320c61380a304620112011c0b7188603140148c810aa6036463b8171184e08c462b862b004631440ec81d7202e131c244848b002e0064125821f044609e42cd8c6d056a0adc098812c81b302dc621800118d9031663b8c8301463c2435a86c1018a320463b8c831e121ad436f80b7188612ec0ed801501b2309c1188c57096e29a416a8c7c81b3134c1c7838b047e31f2062cc8118ee02dc62184bb18f6309c365909518f20ee413a40b7984e08dc64040af80121c1418940a18b2604ec3d7409d801e10aa04dc5d50295026622d8148812f044402e8f70810f227413181ab06a61ab432d89a9083e23b40388fdd06ed01ce0bb80d90f51014612f8a2700a229dc03987d71e5d01ce012805108b606cc0bc406f834e4204356873b0dda196c3588fdd00e20a1a028c45114b501360c680438086013400391e68087009402687671fb2436c003800904fe0b7c2cd80430b6205bc0ac8325239e146c7028b831b8101363b3802514363f6486d8007054e0eec026802503aa06dc00480d50af20a747b2870d05ee05bc0a391a1064a146c7028dc1222a0142026c02503aa06dc0038a1b0ece0b447ec83bb21b600242848579053a3d9438683b700ea454c15e82d100dd00e65d98578806b00943d14003807200d43158f930fde00040014035807200d40008384806b01340498034809b013c0db81b300720134004830703d20cbc03d81270b5e3d941db807506a2454c210806f881a0d52027c02503a900e6003804f000200147a78327002a00e2027c025009e009407181b314360024037833500e60b1416582eb0c0e16ba039c0930c56000a037c0251436002414d808f058a18ac18d8003800610e2027c18103a90136027804d004a01ec0ea8387036620bc015c009004a12ec19f90390da2005c00a80c7143600ac1a086470761013e000802500f6286c0b9404d804a001c50d8fd903aa06cc0db8339006a18ac46886010fba0bbc7708397220d00d60d6804d0006009467c8c6f1bea00d4741404d804a3a1474d8dfd18e608140434037810e3a12005c06f00ad000e0398037004a0354005807b03aa08f40d98057228e000c29191ef0462025c02690070132154c027404d806e009403d823d01aa47bc8a3852320061adc36a80570b16286c13f829b058a02642a983e5077201340ed84890136176419787fd1eca1204288813f1d29026e01281d5036601ec1c3800906721acc10b8646809b009403d81d503660e1c0048017009a0ce410c86470d6502668a38bbb1d3a0114726404d802e0054012807b060e0cbc7b28223024e0edc248876106a1000e012807b04a218ac01b807300ae07540d9830717de013404b8bbf18e6000c727829b06761fbc1608210812f00dc039802503aa06cc02b8bef009a451c06a8041012e0a6c027c1cf165e0a0a026c1170d6e1b54183802501aa340c6128d01009e154c67383e905363cbc141400b80e600dc0128009001618ac0ea83250336015c8a38bef009a340c2a98d00809b002419280d5012e389c04d804d16c1025e2a98240809b045c35a86df060e009406a8bbf18e63a5c0018f3f0ac63c0c72780f9027e3ff414d897a801700dc0129147010e0d1c35b8637001631c462785531541002e0129147010e0d1c35b86370012035401d915121ee002c02680531bf637dc6628b610aa641f40e787df061612fc23a83b920320e34206868680e701cc03d4087804a035463990f71bf901ce012803700e600dc043808d8c561472043c23d004a03548f78239184a340486e8cc480e7147467b862b044100de012800700020c9c0eb81d900f6075400a8487070e06cc01b8039014610840378375207101be0048322807300940ea81b3000e0b5c2c7833b04221d1c413828c805712ec04981c3001213547c9831b014205447d38765003a0aaa012c66500de00e401284f7000e037c039915701e600ac2d98087054a0c1c1a8408780f6063428a8337080a082c0d780628057001c27b802500e60edc1e580f30072455c03780090b66116c223840f0f7e3f6c01583810eaa16ba015c009064a268c4d489a100562622039c4f700de00e446982be80df107401cc06f08a200e2037c0251336009427b800914b62974826859d08a600e6012800700120cc403d80390d1a03cc24490390c8e1c9201cc02505ba001c21584f700da00243e48161029e) (ReplayFast.packedGroup 6 0x92001c003010d05160018356827f000c14f413b851e0d8209cc00306cd04d6001835e8267000c190412f80060732096c003055d04ae001823a8173000c05c4129800640d2093c00302fd048600181e6822b0a3c0c9410b800607c2083c0030561039e00180e6820b000c3f840fd80060dea072c28f01c9033e00180ce81f7000c0e3405580060152079c00305f5033614780cc81e3000c12c40e380060dba06fc0030ced035600181848193000c32a40c780063f3a062c003085d02ce001865e81430a3c1224095800605aa047c00303f5021614785668107000c24d407f800611aa00ec28f003901ae001912680cf000c53140538006097a028c0030371013e001876a809b000c3b44031851e00c2021c00310ed00fe00188b08077000c44f40358006228a015c003114d00a600188a0804b000c437400b80062182004c003111d001e44480038076001c014800b0012443c1c784b7000600d43ed803e800f00a400580250012443c1c784b70b6200ac1378c3500063f6401a800702ca1b8456880a10af20d64029836b0676085435a82df109e00fc14b868b054e10d42ee8095006e18cc0dd81bf1b2100de0758e691c2e08c4678402b800a002a014c0251436002c01b8001009a0a5c015808f0fb200a2015c043004a002c01b8001009a18ac0e2829700063f6401584bd09be042a021c00b000e00dc000804d006a0b94215802b0016001c01280370002013416f8a1b052e0b3430090570f86010c035804f076e002c01b8001097a009402680031fb23dfc427404f80060312021c00b006e000425e8025009a0a5c50d9057059a181c169870d1efe00dc0058003004a286c000804d052e0b343008fd9109d00de005800700860b82001c043000600dc059800a806f00dc00540038016013c315807b00060cd4003805105ca3d941e98307006a002422c814922a60d5436140518006002c41b85e903d5013e005807b0006031c41b800704aa010c16f82bb0421010e2108028800700947ec800b000e172c03d81d50b861df43f18291049a15142a082730862000c888800a805700941cb80298012014401484510052001c51086230056154c05f841d028a2974356873b08162d2452a402b8052288420e8a5d000e02fc0a286ad0e76069c01582650e5100ae20e80090ded00a60038009005223ac34381a70c463fac357870300560f6401d907f129900ae014814908b200aa01bc001008500ae01483eb00121a1c2ba831f000e23ac0d38ffd06d100a60128007156625c40148a25068a00ac53d83eb1ffa29d42238a58805700a422c8a58805318840128ab300160024014800100860c1c03d83d3005600dc15481611faa1abc381907e806f002400585090002010c187800b000e0b94215402b80160004021807b0e8e0b440938485042e40b40f54029804a2acc003802900562cbc49d88d713a608bc515402b800e116405f8a21034a0a8c4ed4029804a2acc005800706760cd42e587470381002e01b80030a3a00a401b807b00160e3c25b804f076e2014015404f806e000c014802502da002c1c784b7001200d436180c522a60af4113840d020d00de014800b071e12dc00589fd0c5600dc3ed804e806f002c0148025186a09bc282836b0d7e192401b8ac5071e03548a880df230d00de012826f23d200da005c0290012142401a80070016019c0a885b500fe23ac34381a7061214e2033c7470a56002c2ec806700060c1c01480090efe142401284e3006a001c4758687099e069c1a78f2f018e1ab456d86950676091c150840f04c227fc29387288017019c01480090a1200d403f85750292020c0f4845f0015020e01485a5042101fe0338029001214242d2807f0e8e084203fc029001209f407980670a1216ac07e82570e8e05440f1811506720bcc42282c280cf01fc033802506921efa03fc067001200d473c80510a4e098a033c0290012142401285d90fc6172c033833f097609ec03f892d02b606cc22f8f45083101fe03f8e6e80cf00a400485090fc6172c2e4812b006a001c11983e708be1c6c343806712e20d2c7978e790d5e0fb43318fcd04620ae2033c307005224b411388ce809f0094014838f001230d4137807b207227f4282863d1dea0dac8f487790d6a08dc31a8d85104236c2014c0350052019c4d78029009e00d4033891100120c944c991d3000e23340ce845905d227147fe84471379019e014806701063cbc4c440678052013c0338643010a11640d240858052013c321831d08b2262a033c0350052013c0428009064a0f6403d80671e5e2632033c6210b8e019c1e9839920720db40d486f91e5e11dc1b9890b13221c0437e81090dda1bcc20085f10e690216014804f000e22d4462831d1e5d020e014804f239d019e597898a809f00940d980e3005200d400480c908b61ed2014c029007706cc027402980760094014808300ce000c18c8ed901e21efc46783971dc2163c3ee8b7480cf020c04281a3040e019c71280850346081c74d802504621d0a033c0250012019a041c03b001210840284029807600948d6800306320e2401484210f7d00ee041803b010a03ec2a9873e81f7020c01291ad07120414014403b810600948d68389005203ec01d81058ff23a6a07dc025010646b41c4802918e603d611c8c24807700948d683890052))) (q (q (ReplayFast.packedGroup 6 0x1c01481a5063a108c28b4029806a020c002c005001b18bc0144005817e001c0028b2f01cd00160028035001a0b84316802a801b00d401d82d10002001c02d800d034a02fc002910d0102052c01e8a990286040c0118a8f05ca18ac0b2403d965e001a01dc035000a0362015cf0506210036006862d005300143fa400d806a0c9c224800d0c56059400780c6801b02fc01d800700f600d40ad831d00fe1abc02186ad0cb61aa419e82e1064e11240358005001a1dec8df91a1005602d411b82e5009a013c0148aa3060604247ee8371078e00f409240438c9a001402180bb07b61d2c3ce80e68077056c05f8007008e002c01d8a891356187c038831d00e64162023c99b14a600d416f800523da10ac2cb853b05c20c9c224800d01a21e1c04e89e101c100160288005083e00142058005008e003403b84550406041c08540478b6200d2002c035000a011c2ac8035001a012c02880b902920ed422080cd0312104405e82df01620b82028c00f0069011e01a800f011100d6023840d00a202fc031839d00ba0094036800700ea00d4195802880eb014405f8063073a0174012806d000e011c00580751f760f6c3568759150501d602880bf0116018c1ce805d004a003403a804700160324003833d150a2a3c084805f2102120c06a408b808e0e54031c0470836011c00d805101ae138c0318045017e001c00580c901ce03540388fbb0c4a1ab439d840d169200a2031c00b09fe448a028c423008f022404a800d005a034420f8148805b022400d401785c218b424e82e0801b00b402380511432003400b801f014a02a40ed86d1090e018c0da833080c7000400d80631e65003601680511432000450b8047229e0ec424884890ba2076c34681c9002a07fc04580eb001a040416081a0801b138c000827f060e06842c0800d088a110c338400d8166035487a8271008a10e400680568117124424481db002a00040e48f330d1a018e3ce81490a3a0e5c14d80c480a3011c016800b0a7601440028ae7064e01ec81c841100c5014600580890a7600b400d806100a2030c88691ed0f0e01ec0fa903903ee0e2c877808b08c2033c04ac0c70089022e81c81f721de1044096405181d601e2023c02d1dea011c7b28fc32136002c1e6815701120144124801a80a3000404a813105c100b60798051005a02ac77a8f650b7a04f400591ed133646b43bd91bf0472001c8d090a101160cb479780e2805b0144079857902ca054c04d800b1e0a266c4fe820500f600b481c84851e720a1416780c6813727f4028807b0f3a03da028c0f500a215e42ac809b0196052405383ad22320662065c0cb013603d427f82df085203da065c09b00a203d42bc807b0ab6032c05380f7801e0522053c445088619b204dc05101ea01ec2ac855b01e605940059039090a034c0318597014e04c4063405181ea3bd40238f651f86426c00583cd012a17540ab84e30262095c17082df055a09a404d819b00a2040434c83070b02100c0638007017e43cc1c987a881eb03cc4fe80ab1dea011c7b28fc30016134c00d804b02be01842518f0c81e702240058ef5089227f2075c4d50da212ec00b81148113112404440e985ba000c515409d8faa0272070c31523410336066844081b3043c16f40838846020a06bc00b01ae0e5a067c0831ee10026524903b001103160e58ee081830acc0cb80fa81471414022843900b233e4742868d00a60e7402e800b014602cc07182391e5d028e24483b70156191a022cc7318ea2b1402b8c6f158e03d40118c2523ee08340228c6305360d0c0ec40079442106c0038a21014628c201ec11f01f200f414440a3903a002c0794099a24a006a04bc28b04ed025629d816280f301640f74077801601e2030cee100c101162578044807b00f403b408b8c5a175a043c42300a6020e0378083065a0b3c20f845b05b60522041c45b036201bc212816905b2183c20f8195029101be037841f013218b42d88f0480df015420f845b02920b3c03d844b01ed015622d84eb1002107c0a4846d0b7613ac02a841f036212648db8225018210447ed85d680ab107c0a4853b09d60f52019c5770269009604183c9004a049a015c1a5016a00aa013c0ef066e028a008c2cf012d002e211800b001e09b2005d1ed069a103404e840d004e116c29d844723da01542ae86110f0e0044019806d076e0e6401b80491fba237445c88e30016237c38b83828093290c5208941147e1c5c23b40378cb2196c379870108ee292c1cf89428067009c22d8397003600dc5d9851c802314ec2ae861123da01541a986ad0cb6015c008840d004e116c01981ad0772152c59783e10da61b7436c86d50dbe195c39186b706c63a147438e8101d6421c2b1920107ea00dc03680491fba36bc06c90cc806f4434061853b0f0e0e5c00d8ee106520cec123818713c9009e29d855d0c2247b43c3834d00aa152c01380be8063196c0aa81411fb9009e0138a99105a28c44148a8f153601bc0674027965e11dc51a8a2f004305543804011802206b488680c30a761e1c010817d011600c4066821b00361104124848501520eac367843900ae009c20380950a39009e0ad82c9060a16ec19b827f006d0046061853b0f0e008400c8027018a086c00d8249090a16fc07080ef03ae0cdc00840379f6203a401b40258356) (ReplayFast.packedGroup 5 0x3c2068007066210cc308806d08420edc1cc8015004a004c84080110d5a241c0188aac8027009446f8049006e3f72008c54b000a0004007800300ae1034003806d0146045c35b86d507c202ec22383310866184421083b70732005484080dd0d5a1abc00888bf006225a2008c33d02ba096c0bd890102122a9a006c00500020edc1cc80150016111c078881503be26f4488825b1325001e001800100160262001c00500020edc005844714d211640078015072a099c02b818b13fa14745f78439012607747c9833906ca09fc15382e30d6a1a2c0e8848f0082393a000c00508b6111c22c8011000a0edc1cc8001001a001c001801700c200b2008c001002204647af85970002004c31589fd13ca1472008c0010026001c006842b0022001422c84470112011400d8fdb06f2000c09080fd027e019c06d8c0e800300141db839900f6003400082df08b6001c22384590032005c0014019800a0004009806107a60e9c37280d300fa04c200bc06701fa096c09f400180260434000801704d60acc1348005076e012c7b280ec802f004c167810d00020034003842b2036005c28080690ece00540478005009611640504017800e00341bf80138032004c002845b0675004e0098017000e003400e801f100e030c08882cd1fd201ec09b837c8027007c00b8013000e037c011809113e1008e003800d02520bb400a802501fa42043568691002e030c00e801f02220b34130812f020a0c5c14a86290065007e01180170226004c003801f0026005c25e8005076e044c00e800d000e0e9c09d82e100de083c140897c8047004c00e82b30319005e00980170072005c269800d003a008c0488b6d21aa47cc2db8111016d008e00680170036006400283b70732156c2ac8013003a063c8af82e11eca008c0438123028a04cc29b8201005d005e0028459002d007e176800d000e04a409a8577013d006622c8004802f004c006800701d201ec8af903902520bb409791ca8027003403c8012802b116c00240138026075c00c81d90916122400f910d0186007400683270486139428581370181004e0eb80150226007c886801d054e0034334862b0c060bfc00b80ef004e047402a8a7d05ce004c68380ad0255004e04b8012803f0164046801a803b007400682d90319007600682d900b21fbc00d400d821e156408d85b1003613cc27c8151003a169404285b1015e046c00680050052202c21a801f00ca16e2014c5a50c5a001410983b6801b18b478285b10c5a0014782811b09f213cc29d80af02a2039400e83b700360e9c07f80611016095c58c4003950228ac30f8002800f1144002c00d000a)) (q (ReplayFast.packedGroup 2 0x1084223800d002a0094001800f081a001c19884330c22004409c8009067a2cbc1a98905007e2a94555810900bd00460008005001e000c02b840d000e01b405181170d6e1b542238331086618442a5801300220fa2009c00500020edc1cc8015004a000c0058b2f1252012401083b2802300140008003088e) (ReplayFast.packedGroup 0 0x53000a1164000841b0002108c00280010016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27751 : (runProg 6 (evenMask 217) (s27751,get4 s27751 0) p27751).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 24] [30] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6405 := (m.poolC false [24, 29] [30] 0 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6481 := (m.poolC false [27, 51] [30] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6485 := (m.poolC false [27, 53] [30] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [30] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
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
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h28 h36 h38 h40 h70 h84 h86 h88 h96 h104 h106 h108 h110 h118
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u105 := (R u110 (R u108 (R u106 Z2163 106) 108) 110)
  have u98 := (R u110 (R u108 (R u106 Z2173 106) 108) 110)
  have u122 := (R u110 (R u108 (R u106 Z2174 106) 108) 110)
  have u74 := (R u110 (R u108 (R u106 Z2175 106) 108) 110)
  have u44 := (R u108 Z2242 108)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s27751 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4498,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z973,(R (R Z5653 u36 36) u96 96),Z973,Z973⟩,⟨(R Z2214 u44 44),Z6619,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3253 127),Z7344,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z176,Z4822,Z176,Z176⟩,⟨Z1293,(R Z5788 u36 36),Z1293,Z1293⟩,⟨(R u49 Z2518 49),(R Z6837 u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3536,(R (R (R Z7646 u28 28) u98 98) u105 105),Z3536,Z3536⟩⟩,⟨⟨(R Z484 u42 42),Z5047,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1496,(R (R Z6063 u70 70) u98 98),Z1496,Z1496⟩,⟨Z2694,(R (R Z6979 u28 28) u70 70),Z2694,Z2694⟩,Z3760⟩,⟨⟨(R u79 Z744 79),(R (R Z5236 u84 84) u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1801,Z6284,Z1801,Z1801⟩,⟨Z3018,(R (R (R Z7172 u74 74) u118 118) u122 122),Z3018,Z3018⟩,(R Z4078 u96 96)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4588 u36 36),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1072 u86 86),(R (R (R Z5708 u36 36) u38 38) u96 96),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u108 (R u106 Z2282 106) 108),(R Z6716 u70 70),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨(R u63 Z3272 63),(R Z7425 u28 28),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4870 u38 38),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R (R Z1338 u74 74) u122 122),Z5824,(R (R Z1338 u74 74) u122 122),(R (R Z1338 u74 74) u122 122)⟩,⟨(R u113 Z2538 113),(R (R (R Z6891 u70 70) u74 74) u98 98),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3593,(R Z7688 u98 98),Z3593,Z3593⟩⟩,⟨⟨Z576,(R Z5105 u36 36),Z576,Z576⟩,⟨Z1516,(R Z6112 u74 74),Z1516,Z1516⟩,⟨(R u113 Z2745 113),(R Z7006 u70 70),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3820⟩,⟨⟨(R u15 Z761 15),(R (R Z5272 u36 36) u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1894 u38 38),(R Z6404 u28 28),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z3094 u28 28) u44 44),(R Z7215 u28 28),(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩,Z4144⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4636,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1151 u24 24),(R Z5739 u96 96),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u110 Z2376 110),(R Z6752 u28 28),(R u110 Z2376 110),(R u110 Z2376 110)⟩,⟨Z3327,(R Z7466 u118 118),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z320 15),Z4918,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1382,Z5964,Z1382,Z1382⟩,⟨(R u49 Z2595 49),(R (R Z6916 u70 70) u122 122),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3642,(R (R Z7739 u98 98) u118 118),Z3642,Z3642⟩⟩,⟨⟨(R u15 Z622 15),(R Z5142 u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6175,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 Z2847 127),(R (R Z7051 u74 74) u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3864⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5307 u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u40 Z1983 40),(R (R Z6488 u28 28) u118 118),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u63 Z3139 63),(R Z7246 u118 118),(R u63 Z3139 63),(R u63 Z3139 63)⟩,(R Z4242 u84 84)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4740 u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1235,(R Z5762 u36 36),Z1235,Z1235⟩,⟨(R u110 Z2398 110),(R Z6791 u118 118),(R u110 Z2398 110),(R u110 Z2398 110)⟩,⟨Z3452,(R (R Z7595 u98 98) u118 118),Z3452,Z3452⟩⟩,⟨⟨(R u88 Z396 88),(R Z5009 u96 96),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R (R Z1446 u84 84) u96 96),(R (R Z6030 u70 70) u74 74),(R (R Z1446 u84 84) u96 96),(R (R Z1446 u84 84) u96 96)⟩,⟨Z2645,(R Z6943 u70 70),Z2645,Z2645⟩,Z3701⟩,⟨⟨Z683,(R Z5164 u38 38),Z683,Z683⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6227 u118 118),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2917 49),(R (R (R Z7108 u28 28) u74 74) u98 98),(R u49 Z2917 49),(R u49 Z2917 49)⟩,(R Z3982 u84 84)⟩,⟨⟨Z917,(R Z5548 u36 36),Z917,Z917⟩,⟨(R u40 (R (R Z2051 u36 36) u38 38) 40),(R Z6537 u98 98),(R u40 (R (R Z2051 u36 36) u38 38) 40),(R u40 (R (R Z2051 u36 36) u38 38) 40)⟩,⟨Z3190,(R Z7295 u28 28),Z3190,Z3190⟩,(R Z4426 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4522 u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z995 u24 24) u28 28),(R Z5660 u96 96),(R (R Z995 u24 24) u28 28),(R (R Z995 u24 24) u28 28)⟩,⟨(R Z2241 u105 105),(R Z6664 u105 105),(R Z2241 u105 105),(R Z2241 u105 105)⟩,⟨(R u127 Z3258 127),(R Z7359 u98 98),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z185,(R (R Z4850 u38 38) u96 96),Z185,Z185⟩,⟨Z1297,(R Z5794 u38 38),Z1297,Z1297⟩,⟨(R u113 Z2526 113),(R (R Z6847 u98 98) u122 122),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3542,(R Z7652 u28 28),Z3542,Z3542⟩⟩,⟨⟨(R u15 Z519 15),Z5055,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u22 Z1502 22),(R (R Z6078 u70 70) u105 105),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R Z2698 u84 84),(R Z6983 u70 70),(R Z2698 u84 84),(R Z2698 u84 84)⟩,Z3765⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5258 u36 36) u84 84) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1814,(R Z6292 u122 122),Z1814,Z1814⟩,⟨(R u63 Z3037 63),(R Z7178 u98 98),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4098⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4605 u38 38),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u22 Z1082 22),(R (R Z5715 u36 36) u96 96),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R u108 Z2286 108),(R (R Z6721 u70 70) u98 98),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R u127 Z3292 127),(R (R Z7433 u28 28) u122 122),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4875 u38 38),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1355,Z5857,Z1355,Z1355⟩,⟨(R u49 Z2543 49),(R (R (R Z6899 u70 70) u74 74) u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3614,(R (R Z7695 u98 98) u118 118),Z3614,Z3614⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z5123,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨(R u22 Z1520 22),(R Z6128 u74 74),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R Z2774 u38 38),(R (R Z7014 u70 70) u118 118),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3832⟩,⟨⟨(R u15 Z765 15),(R (R Z5276 u36 36) u84 84),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1901,Z6416,Z1901,Z1901⟩,⟨(R u108 Z3107 108),(R Z7225 u118 118),(R u108 Z3107 108),(R u108 Z3107 108)⟩,Z4168⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4676,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 Z1156 88),(R Z5748 u96 96),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u110 (R u106 Z2380 106) 110),Z6756,(R u110 (R u106 Z2380 106) 110),(R u110 (R u106 Z2380 106) 110)⟩,⟨Z3359,(R Z7569 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4928 u38 38) u84 84),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1390,(R Z5984 u28 28),Z1390,Z1390⟩,⟨(R u49 Z2606 49),(R (R Z6922 u70 70) u98 98),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3651,(R (R (R Z7768 u98 98) u118 118) u122 122),Z3651,Z3651⟩⟩,⟨⟨(R u79 Z646 79),(R Z5147 u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6186 u28 28),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2855,(R (R Z7066 u74 74) u118 118),Z2855,Z2855⟩,Z3874⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5312 u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1993,(R Z6496 u98 98),Z1993,Z1993⟩,⟨(R u127 Z3153 127),(R Z7254 u98 98),(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R Z4330 u36 36)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4757 u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1262,(R Z5766 u36 36),Z1262,Z1262⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6816 u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3462,(R (R Z7621 u105 105) u118 118),Z3462,Z3462⟩⟩,⟨⟨(R u1 Z414 1),(R Z5017 u36 36),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1473,(R Z6036 u70 70),Z1473,Z1473⟩,⟨(R Z2668 u36 36),(R Z6960 u70 70),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3716⟩,⟨⟨(R u110 Z707 110),Z5179,(R u110 Z707 110),(R u110 Z707 110)⟩,⟨(R (R Z1736 u36 36) u42 42),Z6242,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u49 Z2930 49),(R (R Z7115 u28 28) u74 74),(R u49 Z2930 49),(R u49 Z2930 49)⟩,(R Z4013 u38 38)⟩,⟨⟨Z935,(R Z5556 u38 38),Z935,Z935⟩,⟨(R u40 (R (R Z2056 u36 36) u38 38) 40),(R (R Z6548 u98 98) u105 105),(R u40 (R (R Z2056 u36 36) u38 38) 40),(R u40 (R (R Z2056 u36 36) u38 38) 40)⟩,⟨(R u110 Z3213 110),Z7304,(R u110 Z3213 110),(R u110 Z3213 110)⟩,Z4438⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4546 u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u22 Z1026 22),(R Z5668 u36 36),(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨(R u108 (R u106 Z2272 106) 108),(R (R Z6672 u105 105) u122 122),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3264,(R Z7395 u118 118),Z3264,Z3264⟩⟩,⟨⟨(R Z192 u84 84),(R (R Z4859 u36 36) u38 38),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1307,(R Z5804 u38 38),Z1307,Z1307⟩,⟨(R u113 Z2530 113),(R Z6881 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3566,(R Z7664 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R u79 Z544 79),(R Z5069 u84 84),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u22 Z1508 22),(R (R Z6095 u70 70) u118 118),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u49 Z2706 49),(R (R Z6990 u70 70) u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3774⟩,⟨⟨(R u79 Z752 79),(R (R Z5263 u84 84) u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u108 Z1853 108),Z6308,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u127 Z3056 127),Z7189,(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4108⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4610 u38 38),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u22 Z1086 22),(R (R Z5721 u38 38) u96 96),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R Z2318 u46 46),(R (R Z6729 u70 70) u118 118),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R Z3316 u96 96),(R Z7438 u105 105),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u22 Z250 22),Z4899,(R u22 Z250 22),(R u22 Z250 22)⟩,⟨(R Z1366 u28 28),Z5886,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u49 Z2547 49),(R Z6904 u70 70),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3619,(R Z7704 u122 122),Z3619,Z3619⟩⟩,⟨⟨(R u108 Z601 108),Z5130,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1536,(R (R Z6148 u74 74) u105 105),Z1536,Z1536⟩,⟨(R u63 Z2823 63),(R (R (R Z7036 u70 70) u118 118) u122 122),(R u63 Z2823 63),(R u63 Z2823 63)⟩,Z3847⟩,⟨⟨(R u79 Z785 79),(R (R Z5282 u38 38) u84 84),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1920,(R Z6452 u28 28),Z1920,Z1920⟩,⟨(R u108 Z3117 108),(R Z7229 u28 28),(R u108 Z3117 108),(R u108 Z3117 108)⟩,Z4185⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4696,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1162 88),(R Z5752 u96 96),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u110 (R u106 Z2385 106) 110),Z6768,(R u110 (R u106 Z2385 106) 110),(R u110 (R u106 Z2385 106) 110)⟩,⟨Z3413,(R (R Z7577 u28 28) u122 122),Z3413,Z3413⟩⟩,⟨⟨(R u79 Z344 79),(R Z4991 u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1424,(R Z5991 u98 98),Z1424,Z1424⟩,⟨(R u113 Z2622 113),(R (R Z6930 u70 70) u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3668,(R Z7815 u118 118),Z3668,Z3668⟩⟩,⟨⟨(R u79 Z657 79),(R Z5154 u36 36),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1630 u24 24),(R Z6195 u98 98),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u40 Z2865 40),(R (R Z7080 u74 74) u118 118),(R u40 Z2865 40),(R u40 Z2865 40)⟩,Z3880⟩,⟨⟨(R u22 Z877 22),Z5531,(R u22 Z877 22),(R u22 Z877 22)⟩,⟨(R Z2025 u104 104),(R Z6512 u105 105),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z3164 127),Z7262,(R u127 Z3164 127),(R u127 Z3164 127)⟩,Z4370⟩⟩,⟨⟨⟨Z158,Z4766,Z158,Z158⟩,⟨Z1273,(R Z5776 u36 36),Z1273,Z1273⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6826 u28 28),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3489,(R Z7634 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u65 Z449 65),(R Z5023 u38 38),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1481,(R Z6044 u70 70),Z1481,Z1481⟩,⟨(R Z2673 u36 36),(R (R Z6965 u70 70) u105 105),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3724⟩,⟨⟨(R u15 Z727 15),Z5192,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1783,Z6250,Z1783,Z1783⟩,⟨(R (R Z2961 u105 105) u122 122),(R Z7125 u74 74),(R (R Z2961 u105 105) u122 122),(R (R Z2961 u105 105) u122 122)⟩,Z4034⟩,⟨⟨Z941,(R Z5611 u36 36),Z941,Z941⟩,⟨(R Z2104 u42 42),(R (R Z6564 u98 98) u118 118),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3237 63),(R Z7331 u122 122),(R u63 Z3237 63),(R u63 Z3237 63)⟩,Z4454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4558 u36 36),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1064,(R Z5679 u38 38),Z1064,Z1064⟩,⟨(R u108 Z2277 108),(R (R Z6712 u118 118) u122 122),(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨(R u63 Z3268 63),(R Z7421 u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u1 Z199 1),(R Z4865 u36 36),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1316,(R Z5812 u38 38),Z1316,Z1316⟩,⟨(R u113 Z2534 113),(R (R Z6886 u70 70) u74 74),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3578,(R (R (R Z7677 u28 28) u105 105) u122 122),Z3578,Z3578⟩⟩,⟨⟨(R u79 Z557 79),(R Z5091 u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1512,(R Z6103 u74 74),Z1512,Z1512⟩,⟨(R u113 Z2738 113),(R (R Z6998 u70 70) u98 98),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3799⟩,⟨⟨(R u79 Z757 79),(R (R Z5267 u84 84) u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1871,(R Z6328 u105 105),Z1871,Z1871⟩,⟨Z3068,Z7193,Z3068,Z3068⟩,(R Z4121 u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4618 u38 38),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u22 Z1096 22),(R Z5726 u96 96),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u110 Z2331 110),(R Z6737 u74 74),(R u110 Z2331 110),(R u110 Z2331 110)⟩,⟨Z3321,(R (R Z7451 u98 98) u118 118),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z308 15),(R Z4910 u96 96),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1375,Z5918,Z1375,Z1375⟩,⟨(R u49 Z2551 49),(R Z6908 u70 70),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3635,(R Z7720 u105 105),Z3635,Z3635⟩⟩,⟨⟨(R u108 Z611 108),Z5137,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R (R Z1550 u86 86) u96 96),(R (R Z6168 u74 74) u122 122),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u127 Z2837 127),(R Z7042 u74 74),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3859⟩,⟨⟨(R Z810 u96 96),(R Z5291 u84 84),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1977,(R (R Z6472 u28 28) u105 105),Z1977,Z1977⟩,⟨(R u63 Z3126 63),(R (R Z7237 u28 28) u122 122),(R u63 Z3126 63),(R u63 Z3126 63)⟩,(R (R Z4213 u36 36) u84 84)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4718,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R Z5757 u36 36) u38 38),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨(R u110 (R u106 Z2391 106) 110),(R Z6783 u98 98),(R u110 (R u106 Z2391 106) 110),(R u110 (R u106 Z2391 106) 110)⟩,⟨Z3432,Z7585,Z3432,Z3432⟩⟩,⟨⟨(R u40 Z360 40),(R (R Z5003 u38 38) u96 96),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z6008 u105 105),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u113 Z2633 113),(R Z6935 u70 70),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3692⟩,⟨⟨Z669,(R Z5159 u38 38),Z669,Z669⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6204,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u88 Z2892 88),(R (R Z7097 u74 74) u98 98),(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3885⟩,⟨⟨(R (R Z912 u84 84) u86 86),(R Z5541 u96 96),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨(R u40 Z2038 40),(R Z6528 u118 118),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z3177,(R Z7270 u118 118),Z3177,Z3177⟩,Z4406⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z4780 u84 84),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1285,(R Z5784 u36 36),Z1285,Z1285⟩,⟨(R u110 (R u108 Z2493 108) 110),Z6830,(R u110 (R u108 Z2493 108) 110),(R u110 (R u108 Z2493 108) 110)⟩,⟨Z3505,(R (R Z7641 u28 28) u118 118),Z3505,Z3505⟩⟩,⟨⟨Z471,(R Z5028 u38 38),Z471,Z471⟩,⟨Z1491,(R (R Z6056 u28 28) u70 70),Z1491,Z1491⟩,⟨Z2684,(R (R (R Z6972 u28 28) u70 70) u98 98),Z2684,Z2684⟩,Z3741⟩,⟨⟨(R u15 Z736 15),(R Z5222 u84 84),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R Z1789 u36 36),(R Z6256 u98 98),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2986 u42 42),(R (R (R Z7136 u74 74) u98 98) u122 122),(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z4052⟩,⟨⟨(R Z964 u84 84),(R Z5619 u38 38),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2189,Z6592,Z2189,Z2189⟩,⟨(R u127 Z3249 127),(R Z7335 u28 28),(R u127 Z3249 127),(R u127 Z3249 127)⟩,(R Z4470 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4506,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z974,(R (R Z5654 u38 38) u96 96),Z974,Z974⟩,⟨(R u108 Z2223 108),Z6620,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3254 127),Z7350,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z178,(R Z4828 u36 36),Z178,Z178⟩,⟨Z1294,(R Z5790 u38 38),Z1294,Z1294⟩,⟨(R u49 Z2520 49),(R Z6838 u122 122),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3538,(R (R Z7649 u28 28) u98 98),Z3538,Z3538⟩⟩,⟨⟨(R Z485 u42 42),Z5051,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1497,(R (R Z6064 u70 70) u98 98),Z1497,Z1497⟩,⟨(R Z2695 u84 84),(R (R (R Z6980 u28 28) u70 70) u118 118),(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3762⟩,⟨⟨(R u79 Z745 79),(R (R Z5237 u36 36) u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1808,(R Z6286 u118 118),Z1808,Z1808⟩,⟨(R u63 Z3024 63),Z7173,(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4086 u38 38)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4590 u38 38),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1074 u86 86),(R (R Z5709 u36 36) u96 96),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u108 (R u106 Z2283 106) 108),(R Z6718 u70 70),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨(R u63 Z3273 63),(R Z7426 u28 28),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4872 u38 38),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1339 u74 74) u122 122),Z5825,(R (R Z1339 u74 74) u122 122),(R (R Z1339 u74 74) u122 122)⟩,⟨(R u113 Z2540 113),(R (R Z6892 u70 70) u74 74),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3595,(R Z7689 u98 98),Z3595,Z3595⟩⟩,⟨⟨(R Z586 u28 28),Z5114,(R Z586 u28 28),(R Z586 u28 28)⟩,⟨(R u22 Z1517 22),(R Z6120 u74 74),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R Z2750 u118 118),(R (R Z7007 u70 70) u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3823⟩,⟨⟨(R u15 Z762 15),(R (R Z5273 u36 36) u84 84),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1896 u38 38),Z6405,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z3096 u28 28) u44 44),Z7216,(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩,(R Z4146 u96 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4637,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1153 u24 24),(R Z5742 u96 96),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u110 Z2377 110),Z6753,(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨Z3351,(R Z7486 u118 118),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z328 79),Z4920,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1387,Z5968,Z1387,Z1387⟩,⟨(R u49 Z2596 49),(R Z6917 u70 70),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3644,(R (R Z7746 u98 98) u118 118),Z3644,Z3644⟩⟩,⟨⟨(R u15 Z632 15),(R Z5144 u96 96),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6176,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 Z2849 127),(R (R Z7052 u74 74) u122 122),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3866⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5308 u84 84),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u40 Z1984 40),(R (R Z6492 u28 28) u122 122),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u63 Z3140 63),(R Z7247 u122 122),(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4314⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4742 u38 38),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1257,(R Z5763 u36 36),Z1257,Z1257⟩,⟨Z2401,(R Z6806 u28 28),Z2401,Z2401⟩,⟨Z3456,(R (R Z7596 u98 98) u122 122),Z3456,Z3456⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R Z5011 u96 96),(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1447,(R (R Z6032 u70 70) u74 74),Z1447,Z1447⟩,⟨Z2647,(R (R Z6944 u70 70) u118 118),Z2647,Z2647⟩,Z3703⟩,⟨⟨Z688,Z5168,Z688,Z688⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R Z6228 u118 118),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2920 49),(R (R Z7109 u28 28) u74 74),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3998⟩,⟨⟨Z922,(R Z5550 u36 36),Z922,Z922⟩,⟨(R u40 (R (R Z2052 u36 36) u38 38) 40),(R Z6539 u98 98),(R u40 (R (R Z2052 u36 36) u38 38) 40),(R u40 (R (R Z2052 u36 36) u38 38) 40)⟩,⟨Z3195,Z7296,Z3195,Z3195⟩,(R Z4430 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4530 u96 96),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z996 u24 24) u28 28),(R Z5661 u96 96),(R (R Z996 u24 24) u28 28),(R (R Z996 u24 24) u28 28)⟩,⟨(R u108 (R u106 Z2269 106) 108),(R (R Z6667 u105 105) u118 118),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u127 Z3260 127),(R (R Z7360 u98 98) u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z188 u84 84),(R Z4853 u96 96),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1298,(R Z5795 u38 38),Z1298,Z1298⟩,⟨(R u113 Z2527 113),(R Z6854 u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3553,(R Z7657 u28 28),Z3553,Z3553⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z5062 u84 84) u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1503,(R (R Z6080 u70 70) u105 105),Z1503,Z1503⟩,⟨(R Z2699 u84 84),(R Z6984 u70 70),(R Z2699 u84 84),(R Z2699 u84 84)⟩,Z3767⟩,⟨⟨(R u79 Z749 79),(R (R (R Z5259 u38 38) u84 84) u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1815,Z6300,Z1815,Z1815⟩,⟨(R u127 Z3049 127),Z7179,(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z4100⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4606 u38 38),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u22 Z1083 22),(R (R Z5716 u36 36) u96 96),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R u108 Z2293 108),(R Z6722 u70 70),(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨(R u127 Z3293 127),(R Z7434 u98 98),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u65 Z239 65),Z4877,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1356,Z5858,Z1356,Z1356⟩,⟨(R u49 Z2544 49),(R (R (R Z6900 u70 70) u74 74) u122 122),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3615,(R (R Z7696 u98 98) u122 122),Z3615,Z3615⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R Z5127 u96 96),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨Z1523,(R (R Z6132 u74 74) u98 98),Z1523,Z1523⟩,⟨Z2806,(R (R Z7015 u70 70) u122 122),Z2806,Z2806⟩,Z3842⟩,⟨⟨(R u15 Z766 15),(R (R Z5277 u38 38) u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1912,(R Z6428 u105 105),Z1912,Z1912⟩,⟨(R u108 Z3114 108),(R Z7226 u122 122),(R u108 Z3114 108),(R u108 Z3114 108)⟩,Z4173⟩⟩,⟨⟨⟨(R (R (R Z87 u70 70) u74 74) u98 98),Z4680,(R (R (R Z87 u70 70) u74 74) u98 98),(R (R (R Z87 u70 70) u74 74) u98 98)⟩,⟨(R u88 Z1158 88),(R Z5749 u96 96),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u110 (R u106 Z2381 106) 110),(R Z6762 u118 118),(R u110 (R u106 Z2381 106) 110),(R u110 (R u106 Z2381 106) 110)⟩,⟨Z3380,(R (R Z7572 u28 28) u105 105),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z340 79),(R Z4929 u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1392,Z5985,Z1392,Z1392⟩,⟨(R u49 Z2608 49),(R Z6923 u70 70),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3661,(R Z7774 u118 118),Z3661,Z3661⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z5148 u36 36) u38 38),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1627 u24 24) u28 28),(R Z6188 u28 28),(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,⟨Z2859,(R (R Z7067 u74 74) u122 122),Z2859,Z2859⟩,Z3875⟩,⟨⟨Z864,(R (R Z5464 u36 36) u38 38),Z864,Z864⟩,⟨Z2015,Z6500,Z2015,Z2015⟩,⟨(R u127 Z3154 127),(R (R Z7255 u98 98) u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩,Z4354⟩⟩,⟨⟨⟨Z139,(R Z4758 u36 36),Z139,Z139⟩,⟨Z1264,(R Z5767 u36 36),Z1264,Z1264⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6817 u122 122),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3463,(R Z7631 u122 122),Z3463,Z3463⟩⟩,⟨⟨(R u1 Z415 1),(R Z5018 u36 36),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1478,(R Z6038 u70 70),Z1478,Z1478⟩,⟨(R Z2670 u36 36),(R (R Z6961 u70 70) u98 98),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3718⟩,⟨⟨(R u110 Z713 110),Z5188,(R u110 Z713 110),(R u110 Z713 110)⟩,⟨(R (R Z1737 u38 38) u42 42),Z6244,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u49 Z2932 49),(R (R (R Z7116 u28 28) u74 74) u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R Z4015 u38 38)⟩,⟨⟨Z937,(R (R Z5598 u36 36) u96 96),Z937,Z937⟩,⟨Z2095,(R Z6559 u98 98),Z2095,Z2095⟩,⟨(R u110 Z3219 110),(R Z7305 u118 118),(R u110 Z3219 110),(R u110 Z3219 110)⟩,Z4446⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4550 u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u22 Z1031 22),(R Z5671 u36 36),(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨(R u108 Z2273 108),(R Z6703 u118 118),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u63 Z3265 63),(R Z7411 u28 28),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z193 u84 84),(R Z4860 u36 36),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1308,(R Z5805 u38 38),Z1308,Z1308⟩,⟨(R u113 Z2531 113),(R (R Z6883 u118 118) u122 122),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3572,(R (R Z7665 u28 28) u118 118),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z545 79),(R Z5070 u84 84),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u22 Z1509 22),(R (R Z6096 u70 70) u118 118),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u49 Z2707 49),(R (R Z6991 u70 70) u122 122),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3793⟩,⟨⟨(R u79 Z753 79),(R (R Z5264 u84 84) u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1854,(R Z6311 u98 98),Z1854,Z1854⟩,⟨(R u127 Z3057 127),(R Z7190 u28 28),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4116⟩⟩,⟨⟨⟨Z35,(R Z4611 u38 38),Z35,Z35⟩,⟨(R u22 Z1093 22),(R (R Z5722 u38 38) u96 96),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R Z2319 u46 46),(R (R Z6730 u70 70) u122 122),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3317,Z7441,Z3317,Z3317⟩⟩,⟨⟨(R u22 Z255 22),Z4901,(R u22 Z255 22),(R u22 Z255 22)⟩,⟨Z1369,Z5890,Z1369,Z1369⟩,⟨(R u49 Z2548 49),(R (R Z6905 u28 28) u70 70),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3620,Z7709,Z3620,Z3620⟩⟩,⟨⟨Z608,Z5134,Z608,Z608⟩,⟨Z1545,(R Z6160 u74 74),Z1545,Z1545⟩,⟨(R u63 Z2826 63),(R Z7038 u74 74),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3848⟩,⟨⟨(R u79 Z786 79),(R (R Z5283 u38 38) u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1922,(R (R Z6455 u28 28) u98 98),Z1922,Z1922⟩,⟨(R Z3119 u122 122),(R Z7230 u28 28),(R Z3119 u122 122),(R Z3119 u122 122)⟩,Z4188⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4712,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1171,(R (R Z5753 u36 36) u38 38),Z1171,Z1171⟩,⟨(R u110 (R u106 Z2386 106) 110),(R Z6777 u118 118),(R u110 (R u106 Z2386 106) 110),(R u110 (R u106 Z2386 106) 110)⟩,⟨Z3417,(R Z7578 u98 98),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z346 79),Z4998,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1430,(R Z5992 u98 98),Z1430,Z1430⟩,⟨(R u113 Z2623 113),(R (R Z6931 u70 70) u122 122),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3689,(R (R Z7852 u118 118) u122 122),Z3689,Z3689⟩⟩,⟨⟨(R u79 Z658 79),(R Z5155 u36 36),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1631 u24 24) u28 28),(R Z6196 u98 98),(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨(R u40 Z2871 40),(R (R Z7081 u74 74) u122 122),(R u40 Z2871 40),(R u40 Z2871 40)⟩,Z3881⟩,⟨⟨Z888,(R (R Z5532 u36 36) u96 96),Z888,Z888⟩,⟨(R Z2027 u104 104),Z6521,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z3165 127),(R Z7263 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R Z4384 u36 36)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4773 u84 84) u96 96),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1274,(R Z5778 u36 36),Z1274,Z1274⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6827 u28 28) u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3495,(R Z7635 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R (R Z455 u74 74) u105 105),(R Z5025 u38 38),(R (R Z455 u74 74) u105 105),(R (R Z455 u74 74) u105 105)⟩,⟨Z1482,(R Z6049 u70 70),Z1482,Z1482⟩,⟨Z2678,(R (R Z6969 u70 70) u118 118),Z2678,Z2678⟩,Z3733⟩,⟨⟨(R u15 Z731 15),(R (R Z5211 u84 84) u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1786 u36 36),Z6252,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2966,(R (R Z7126 u74 74) u118 118),Z2966,Z2966⟩,Z4036⟩,⟨⟨Z943,(R Z5613 u36 36),Z943,Z943⟩,⟨(R Z2105 u42 42),(R (R Z6567 u98 98) u122 122),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3241 63),(R Z7332 u28 28),(R u63 Z3241 63),(R u63 Z3241 63)⟩,Z4456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4572 u36 36),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1065,Z5704,Z1065,Z1065⟩,⟨(R u108 (R u106 Z2279 106) 108),(R (R Z6713 u70 70) u74 74),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨(R u63 Z3269 63),(R Z7422 u122 122),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4866 u36 36),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1319,(R Z5813 u38 38),Z1319,Z1319⟩,⟨(R u113 Z2535 113),(R (R Z6888 u70 70) u74 74),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3579,(R (R Z7685 u28 28) u118 118),Z3579,Z3579⟩⟩,⟨⟨Z562,Z5098,Z562,Z562⟩,⟨Z1513,(R Z6104 u74 74),Z1513,Z1513⟩,⟨(R u113 Z2739 113),(R (R (R Z6999 u70 70) u98 98) u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3800⟩,⟨⟨Z758,(R (R (R Z5268 u36 36) u38 38) u84 84),Z758,Z758⟩,⟨Z1886,Z6340,Z1886,Z1886⟩,⟨Z3071,Z7199,Z3071,Z3071⟩,Z4138⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4620 u38 38),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u22 Z1098 22) u24 24),(R Z5730 u96 96),(R (R u22 Z1098 22) u24 24),(R (R u22 Z1098 22) u24 24)⟩,⟨Z2341,(R (R Z6746 u74 74) u118 118),Z2341,Z2341⟩,⟨Z3324,Z7458,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z309 15),(R Z4911 u36 36),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1376,Z5942,Z1376,Z1376⟩,⟨(R u113 Z2571 113),(R Z6909 u70 70),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3637,(R Z7730 u118 118),Z3637,Z3637⟩⟩,⟨⟨(R Z612 u74 74),(R (R Z5138 u36 36) u96 96),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R (R Z1552 u86 86) u96 96),Z6170,(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u127 Z2840 127),(R (R Z7043 u74 74) u98 98),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3860⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5299 u84 84),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u40 Z1978 40),(R Z6481 u28 28),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u63 Z3127 63),Z7239,(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R (R Z4214 u36 36) u84 84)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4720,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R Z5758 u36 36) u38 38),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨(R u110 (R u106 Z2392 106) 110),Z6784,(R u110 (R u106 Z2392 106) 110),(R u110 (R u106 Z2392 106) 110)⟩,⟨Z3434,(R Z7586 u118 118),Z3434,Z3434⟩⟩,⟨⟨(R u40 Z366 40),(R Z5004 u96 96),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R Z1443 u96 96),Z6020,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u113 Z2634 113),(R (R Z6936 u70 70) u98 98),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3694⟩,⟨⟨Z671,(R Z5161 u38 38),Z671,Z671⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6212 u105 105),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u88 Z2903 88),(R (R Z7105 u74 74) u118 118),(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3886⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R (R Z5542 u36 36) u38 38),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u40 Z2039 40),(R Z6532 u122 122),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨Z3182,(R Z7271 u122 122),Z3182,Z3182⟩,Z4408⟩⟩,⟨⟨⟨(R Z167 u36 36),(R Z4782 u84 84),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1286,(R Z5785 u36 36),Z1286,Z1286⟩,⟨(R u49 Z2509 49),Z6831,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3510,(R (R Z7642 u28 28) u122 122),Z3510,Z3510⟩⟩,⟨⟨(R Z481 u42 42),Z5030,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1492,(R Z6058 u70 70),Z1492,Z1492⟩,⟨Z2685,(R (R Z6973 u28 28) u70 70),Z2685,Z2685⟩,Z3756⟩,⟨⟨(R u15 Z741 15),(R (R Z5224 u84 84) u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1796,Z6260,Z1796,Z1796⟩,⟨(R Z2989 u42 42),(R (R Z7143 u74 74) u118 118),(R Z2989 u42 42),(R Z2989 u42 42)⟩,Z4068⟩,⟨⟨(R Z965 u84 84),(R Z5621 u38 38),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2203,(R Z6596 u118 118),Z2203,Z2203⟩,⟨(R u127 Z3250 127),(R Z7340 u28 28),(R u127 Z3250 127),(R u127 Z3250 127)⟩,(R Z4474 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4518 u38 38) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z980,(R Z5655 u96 96),Z980,Z980⟩,⟨(R u108 Z2224 108),(R Z6628 u122 122),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3255 127),(R Z7351 u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z180,(R Z4829 u38 38),Z180,Z180⟩,⟨Z1295,(R Z5792 u38 38),Z1295,Z1295⟩,⟨(R u49 Z2524 49),(R (R Z6842 u98 98) u105 105),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3539,(R (R (R Z7650 u28 28) u98 98) u118 118),Z3539,Z3539⟩⟩,⟨⟨Z512,Z5052,Z512,Z512⟩,⟨Z1499,(R Z6068 u70 70),Z1499,Z1499⟩,⟨(R Z2696 u84 84),(R (R (R Z6981 u28 28) u70 70) u122 122),(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3763⟩,⟨⟨(R u79 Z746 79),(R (R Z5238 u38 38) u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1812,(R Z6288 u118 118),Z1812,Z1812⟩,⟨(R u63 Z3025 63),(R Z7176 u28 28),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4088 u38 38)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4598 u38 38),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1075,(R (R Z5713 u36 36) u96 96),Z1075,Z1075⟩,⟨(R u108 (R u106 Z2284 106) 108),(R (R Z6719 u28 28) u70 70),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u63 Z3274 63),(R Z7431 u28 28),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4873 u38 38),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1340 u74 74) u122 122),Z5833,(R (R Z1340 u74 74) u122 122),(R (R Z1340 u74 74) u122 122)⟩,⟨Z2541,(R (R Z6893 u70 70) u74 74),Z2541,Z2541⟩,⟨Z3604,(R (R Z7691 u98 98) u105 105),Z3604,Z3604⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z5116 u96 96),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R u22 Z1518 22),(R (R Z6124 u28 28) u74 74),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u22 Z2762 22),(R (R Z7008 u70 70) u122 122),(R u22 Z2762 22),(R u22 Z2762 22)⟩,Z3828⟩,⟨⟨(R u15 Z763 15),(R (R Z5274 u36 36) u84 84),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1899,Z6407,Z1899,Z1899⟩,⟨(R u108 Z3105 108),Z7218,(R u108 Z3105 108),(R u108 Z3105 108)⟩,(R Z4152 u36 36)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4642,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1154 u24 24),(R Z5743 u96 96),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u110 Z2378 110),(R Z6754 u98 98),(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨Z3352,(R (R Z7488 u118 118) u122 122),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4926 u84 84) u96 96),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1388,Z5972,Z1388,Z1388⟩,⟨(R u49 Z2597 49),(R (R Z6920 u28 28) u70 70),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3645,(R (R Z7766 u98 98) u118 118),Z3645,Z3645⟩⟩,⟨⟨(R u15 Z634 15),(R Z5145 u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6183,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 Z2850 127),(R (R Z7056 u28 28) u74 74),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3868⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5309 u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1989,(R Z6493 u98 98),Z1989,Z1989⟩,⟨(R u127 Z3151 127),(R Z7248 u98 98),(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4322⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4747,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1259,(R Z5764 u36 36),Z1259,Z1259⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6807,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3458,(R Z7603 u118 118),Z3458,Z3458⟩⟩,⟨⟨Z406,(R (R Z5012 u36 36) u38 38),Z406,Z406⟩,⟨Z1452,(R Z6034 u70 70),Z1452,Z1452⟩,⟨Z2656,(R (R Z6945 u70 70) u122 122),Z2656,Z2656⟩,Z3704⟩,⟨⟨(R Z694 u46 46),Z5170,(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R Z6232 u122 122),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2921 49),(R (R Z7110 u28 28) u74 74),(R u49 Z2921 49),(R u49 Z2921 49)⟩,(R Z4006 u96 96)⟩,⟨⟨Z925,(R Z5551 u38 38),Z925,Z925⟩,⟨(R u40 (R (R Z2053 u36 36) u38 38) 40),(R Z6540 u98 98),(R u40 (R (R Z2053 u36 36) u38 38) 40),(R u40 (R (R Z2053 u36 36) u38 38) 40)⟩,⟨(R Z3200 u46 46),(R Z7297 u98 98),(R Z3200 u46 46),(R Z3200 u46 46)⟩,(R Z4432 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4534 u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1023,(R Z5662 u96 96),Z1023,Z1023⟩,⟨(R u108 (R u106 Z2270 106) 108),(R (R Z6668 u105 105) u118 118),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨(R u127 Z3261 127),(R Z7368 u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4855 u96 96),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1305,(R Z5802 u38 38),Z1305,Z1305⟩,⟨(R u113 Z2528 113),(R Z6861 u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3560,(R (R Z7658 u28 28) u118 118),Z3560,Z3560⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z5063 u36 36) u84 84),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1504,(R Z6092 u70 70),Z1504,Z1504⟩,⟨Z2700,(R (R Z6986 u70 70) u105 105),Z2700,Z2700⟩,Z3771⟩,⟨⟨(R u79 Z750 79),(R (R Z5260 u84 84) u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1817,(R Z6301 u28 28),Z1817,Z1817⟩,⟨(R u127 Z3050 127),Z7180,(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4102⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4607 u38 38),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u22 Z1084 22),(R (R Z5717 u38 38) u96 96),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2295,(R Z6723 u70 70),Z2295,Z2295⟩,⟨(R u127 Z3295 127),Z7435,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R Z244 u70 70),Z4890,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R Z1363 u28 28),Z5859,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u49 Z2545 49),(R Z6901 u70 70),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3616,Z7702,Z3616,Z3616⟩⟩,⟨⟨Z599,(R Z5128 u36 36),Z599,Z599⟩,⟨Z1532,(R Z6136 u74 74),Z1532,Z1532⟩,⟨(R u63 Z2820 63),(R (R Z7034 u70 70) u118 118),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3843⟩,⟨⟨(R u15 Z767 15),(R (R Z5279 u38 38) u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1918,(R Z6444 u118 118),Z1918,Z1918⟩,⟨Z3115,(R Z7227 u28 28),Z3115,Z3115⟩,Z4176⟩⟩,⟨⟨⟨Z88,Z4686,Z88,Z88⟩,⟨(R u88 Z1159 88),(R Z5750 u96 96),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u110 Z2382 110),Z6764,(R u110 Z2382 110),(R u110 Z2382 110)⟩,⟨Z3397,(R Z7575 u28 28),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z341 79),(R Z4933 u84 84),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1393,Z5987,Z1393,Z1393⟩,⟨(R u49 Z2610 49),(R Z6924 u70 70),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3663,(R Z7794 u118 118),Z3663,Z3663⟩⟩,⟨⟨(R u79 Z648 79),(R Z5149 u36 36),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1628 u24 24) u28 28),Z6191,(R (R Z1628 u24 24) u28 28),(R (R Z1628 u24 24) u28 28)⟩,⟨Z2860,(R (R Z7070 u28 28) u74 74),Z2860,Z2860⟩,Z3878⟩,⟨⟨(R u22 Z875 22),(R Z5477 u38 38),(R u22 Z875 22),(R u22 Z875 22)⟩,⟨Z2016,Z6504,Z2016,Z2016⟩,⟨(R u127 Z3162 127),(R (R Z7256 u98 98) u122 122),(R u127 Z3162 127),(R u127 Z3162 127)⟩,Z4356⟩⟩,⟨⟨⟨Z141,(R Z4759 u38 38),Z141,Z141⟩,⟨Z1265,(R Z5774 u36 36),Z1265,Z1265⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6818 u28 28),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3465,(R (R Z7632 u118 118) u122 122),Z3465,Z3465⟩⟩,⟨⟨(R u1 Z426 1),(R Z5020 u36 36),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1479,(R Z6040 u70 70),Z1479,Z1479⟩,⟨(R Z2671 u36 36),(R Z6962 u70 70),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3719⟩,⟨⟨(R (R Z718 u70 70) u74 74),Z5189,(R (R Z718 u70 70) u74 74),(R (R Z718 u70 70) u74 74)⟩,⟨Z1765,(R Z6246 u28 28),Z1765,Z1765⟩,⟨(R u113 Z2953 113),(R (R (R Z7117 u28 28) u74 74) u122 122),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z4017⟩,⟨⟨Z938,(R (R Z5608 u36 36) u38 38),Z938,Z938⟩,⟨Z2096,(R Z6560 u98 98),Z2096,Z2096⟩,⟨(R (R Z3225 u118 118) u122 122),(R Z7320 u28 28),(R (R Z3225 u118 118) u122 122),(R (R Z3225 u118 118) u122 122)⟩,Z4448⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4554 u36 36) u38 38),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u22 Z1032 22),(R Z5676 u38 38),(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨(R u108 Z2275 108),(R Z6704 u118 118),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u63 Z3266 63),Z7412,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z194,(R Z4863 u36 36),Z194,Z194⟩,⟨(R Z1310 u28 28),(R Z5807 u38 38),(R Z1310 u28 28),(R Z1310 u28 28)⟩,⟨(R u113 Z2532 113),(R (R Z6884 u70 70) u74 74),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3575,(R (R Z7666 u28 28) u122 122),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z550 79),(R Z5071 u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1510,(R (R Z6098 u70 70) u122 122),Z1510,Z1510⟩,⟨(R u49 Z2712 49),(R (R Z6992 u70 70) u98 98),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3794⟩,⟨⟨(R u79 Z754 79),(R (R Z5265 u84 84) u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u108 Z1864 108),(R Z6312 u98 98),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u127 Z3062 127),Z7191,(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4118⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4614 u38 38),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u22 Z1094 22),(R (R Z5723 u38 38) u96 96),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨(R u110 Z2329 110),(R Z6731 u74 74),(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨Z3318,(R Z7442 u118 118),Z3318,Z3318⟩⟩,⟨⟨(R u22 Z261 22),(R Z4904 u84 84),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1370,(R Z5906 u28 28),Z1370,Z1370⟩,⟨(R u49 Z2549 49),(R Z6906 u70 70),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3632,(R Z7710 u118 118),Z3632,Z3632⟩⟩,⟨⟨(R u108 Z609 108),Z5135,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R (R Z1547 u86 86) u96 96),(R (R Z6164 u74 74) u118 118),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨Z2829,(R Z7040 u74 74),Z2829,Z2829⟩,Z3854⟩,⟨⟨(R u79 Z789 79),(R (R Z5284 u38 38) u84 84),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1923,(R (R Z6456 u28 28) u98 98),Z1923,Z1923⟩,⟨Z3124,(R Z7235 u28 28),Z3124,Z3124⟩,(R (R Z4209 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4714,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1181,(R (R Z5755 u36 36) u38 38),Z1181,Z1181⟩,⟨(R u110 (R u106 Z2387 106) 110),(R Z6781 u28 28),(R u110 (R u106 Z2387 106) 110),(R u110 (R u106 Z2387 106) 110)⟩,⟨Z3418,Z7579,Z3418,Z3418⟩⟩,⟨⟨Z353,Z5001,Z353,Z353⟩,⟨Z1436,Z5996,Z1436,Z1436⟩,⟨(R u113 Z2624 113),(R Z6933 u70 70),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3690⟩,⟨⟨(R u79 Z659 79),(R Z5156 u36 36),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1659,Z6200,Z1659,Z1659⟩,⟨(R u40 Z2873 40),(R (R Z7095 u28 28) u74 74),(R u40 Z2873 40),(R u40 Z2873 40)⟩,Z3882⟩,⟨⟨Z910,(R (R Z5533 u38 38) u96 96),Z910,Z910⟩,⟨(R Z2028 u104 104),(R Z6525 u118 118),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z3166 127),(R Z7264 u122 122),(R u127 Z3166 127),(R u127 Z3166 127)⟩,Z4389⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4774 u36 36) u84 84),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1282,(R Z5779 u36 36),Z1282,Z1282⟩,⟨Z2454,(R (R Z6828 u28 28) u122 122),Z2454,Z2454⟩,⟨Z3496,(R (R Z7637 u28 28) u105 105),Z3496,Z3496⟩⟩,⟨⟨Z460,(R Z5026 u38 38),Z460,Z460⟩,⟨Z1483,(R Z6050 u70 70),Z1483,Z1483⟩,⟨Z2679,(R (R Z6970 u70 70) u122 122),Z2679,Z2679⟩,Z3735⟩,⟨⟨(R u15 Z733 15),(R (R Z5212 u36 36) u84 84),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R Z1787 u36 36),(R Z6254 u98 98),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2976,(R (R Z7127 u74 74) u122 122),Z2976,Z2976⟩,Z4042⟩,⟨⟨Z960,(R Z5614 u36 36),Z960,Z960⟩,⟨(R Z2107 u42 42),(R (R Z6568 u98 98) u122 122),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3247 63),(R (R Z7333 u28 28) u98 98),(R u63 Z3247 63),(R u63 Z3247 63)⟩,Z4462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4574 u36 36),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1070 u86 86),Z5706,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u108 (R u106 Z2280 106) 108),(R Z6714 u70 70),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u63 Z3270 63),(R Z7423 u28 28),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4867 u36 36),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1325,(R Z5814 u38 38),Z1325,Z1325⟩,⟨(R u113 Z2536 113),(R (R (R Z6889 u28 28) u70 70) u74 74),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3589,(R (R Z7686 u28 28) u122 122),Z3589,Z3589⟩⟩,⟨⟨Z565,Z5103,Z565,Z565⟩,⟨(R u22 Z1514 22),(R Z6106 u74 74),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u113 Z2743 113),(R (R (R Z7000 u70 70) u98 98) u122 122),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3813⟩,⟨⟨(R u15 Z759 15),(R (R Z5269 u36 36) u84 84),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1887,(R Z6342 u118 118),Z1887,Z1887⟩,⟨Z3073,(R Z7200 u118 118),Z3073,Z3073⟩,Z4140⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4626,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1129,(R Z5731 u96 96),Z1129,Z1129⟩,⟨(R Z2347 u105 105),(R (R Z6747 u74 74) u122 122),(R Z2347 u105 105),(R Z2347 u105 105)⟩,⟨Z3325,(R Z7459 u118 118),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z315 15),(R Z4912 u38 38),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1377,(R Z5956 u70 70),Z1377,Z1377⟩,⟨(R (R (R Z2593 u98 98) u118 118) u122 122),(R Z6914 u70 70),(R (R (R Z2593 u98 98) u118 118) u122 122),(R (R (R Z2593 u98 98) u118 118) u122 122)⟩,⟨Z3639,(R Z7731 u122 122),Z3639,Z3639⟩⟩,⟨⟨Z618,(R (R Z5139 u38 38) u96 96),Z618,Z618⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6172,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u127 Z2841 127),(R Z7044 u74 74),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3861⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5303 u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u40 Z1980 40),(R Z6482 u28 28),(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R u63 Z3128 63),Z7240,(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4222 u84 84)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4732,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z5759 u36 36) u38 38),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u110 (R u106 Z2393 106) 110),Z6785,(R u110 (R u106 Z2393 106) 110),(R u110 (R u106 Z2393 106) 110)⟩,⟨Z3437,(R Z7587 u122 122),Z3437,Z3437⟩⟩,⟨⟨(R Z374 u24 24),(R Z5007 u96 96),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R Z1444 u84 84),(R Z6024 u118 118),(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R u113 Z2635 113),(R Z6937 u70 70),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3696⟩,⟨⟨Z676,(R Z5162 u38 38),Z676,Z676⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6225 u118 118),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2906 u104 104) u118 118),(R (R Z7106 u74 74) u122 122),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,Z3902⟩,⟨⟨(R Z914 u84 84),(R Z5543 u36 36),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u40 Z2040 40),(R Z6535 u98 98),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z3184,(R Z7290 u118 118),Z3184,Z3184⟩,Z4420⟩⟩,⟨⟨⟨Z172,(R Z4783 u84 84),Z172,Z172⟩,⟨Z1287,(R Z5786 u36 36),Z1287,Z1287⟩,⟨(R u49 Z2514 49),(R Z6833 u105 105),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3527,(R (R Z7643 u28 28) u98 98),Z3527,Z3527⟩⟩,⟨⟨(R Z482 u42 42),Z5043,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1494,(R Z6060 u70 70),Z1494,Z1494⟩,⟨Z2687,(R (R Z6974 u28 28) u70 70),Z2687,Z2687⟩,Z3758⟩,⟨⟨(R u79 Z742 79),(R (R Z5225 u36 36) u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1797,Z6264,Z1797,Z1797⟩,⟨(R Z2990 u42 42),(R (R Z7170 u74 74) u118 118),(R Z2990 u42 42),(R Z2990 u42 42)⟩,Z4072⟩,⟨⟨(R Z966 u84 84),(R Z5622 u38 38),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2204,(R Z6600 u122 122),Z2204,Z2204⟩,⟨(R u127 Z3251 127),(R (R Z7341 u28 28) u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩,(R Z4478 u38 38)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4520 u38 38) u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z986,(R Z5659 u96 96),Z986,Z986⟩,⟨Z2235,(R Z6663 u105 105),Z2235,Z2235⟩,⟨(R u127 Z3257 127),(R Z7352 u122 122),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z182,(R (R Z4849 u36 36) u96 96),Z182,Z182⟩,⟨Z1296,(R Z5793 u38 38),Z1296,Z1296⟩,⟨(R u113 Z2525 113),(R (R Z6846 u98 98) u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3540,(R (R (R Z7651 u28 28) u98 98) u122 122),Z3540,Z3540⟩⟩,⟨⟨(R u15 Z518 15),Z5053,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1500,(R Z6070 u70 70),Z1500,Z1500⟩,⟨(R Z2697 u84 84),(R (R Z6982 u70 70) u98 98),(R Z2697 u84 84),(R Z2697 u84 84)⟩,Z3764⟩,⟨⟨(R u79 Z747 79),(R (R Z5247 u84 84) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1813,(R Z6290 u122 122),Z1813,Z1813⟩,⟨(R u63 Z3035 63),Z7177,(R u63 Z3035 63),(R u63 Z3035 63)⟩,Z4090⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4600 u38 38),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u22 Z1081 22),(R (R Z5714 u36 36) u96 96),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R u108 Z2285 108),(R Z6720 u70 70),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u127 Z3291 127),(R (R Z7432 u28 28) u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4874 u38 38),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1341,Z5853,Z1341,Z1341⟩,⟨(R u49 Z2542 49),(R (R Z6898 u70 70) u74 74),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3613,(R Z7694 u98 98),Z3613,Z3613⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z5117 u36 36),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨Z1519,(R Z6126 u74 74),Z1519,Z1519⟩,⟨(R u22 Z2768 22),(R Z7013 u70 70),(R u22 Z2768 22),(R u22 Z2768 22)⟩,Z3830⟩,⟨⟨(R u15 Z764 15),(R (R Z5275 u36 36) u84 84),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1900,Z6408,Z1900,Z1900⟩,⟨Z3106,Z7219,Z3106,Z3106⟩,(R Z4156 u38 38)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4674,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1155,(R Z5747 u96 96),Z1155,Z1155⟩,⟨(R u110 (R u106 Z2379 106) 110),Z6755,(R u110 (R u106 Z2379 106) 110),(R u110 (R u106 Z2379 106) 110)⟩,⟨Z3357,(R (R Z7568 u28 28) u98 98),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4927 u36 36) u84 84),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1389,(R Z5981 u28 28),Z1389,Z1389⟩,⟨(R u49 Z2598 49),(R Z6921 u70 70),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3649,(R (R Z7767 u98 98) u122 122),Z3649,Z3649⟩⟩,⟨⟨(R u79 Z645 79),(R Z5146 u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6184,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 Z2852 127),(R Z7057 u74 74),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3873⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5310 u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1990,(R Z6495 u98 98),Z1990,Z1990⟩,⟨(R u127 Z3152 127),(R Z7249 u98 98),(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R Z4326 u96 96)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4751 u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1260,(R Z5765 u36 36),Z1260,Z1260⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6812 u105 105),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3460,(R Z7620 u105 105),Z3460,Z3460⟩⟩,⟨⟨(R u1 Z411 1),(R Z5013 u36 36),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1471,(R Z6035 u70 70),Z1471,Z1471⟩,⟨Z2665,(R (R Z6959 u28 28) u70 70),Z2665,Z2665⟩,Z3706⟩,⟨⟨(R Z695 u46 46),Z5171,(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6236,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2926 49),(R (R (R Z7112 u28 28) u74 74) u105 105),(R u49 Z2926 49),(R u49 Z2926 49)⟩,(R Z4010 u36 36)⟩,⟨⟨Z926,(R Z5555 u38 38),Z926,Z926⟩,⟨(R u40 (R Z2054 u38 38) 40),(R (R Z6547 u98 98) u105 105),(R u40 (R Z2054 u38 38) 40),(R u40 (R Z2054 u38 38) 40)⟩,⟨(R Z3201 u46 46),Z7298,(R Z3201 u46 46),(R Z3201 u46 46)⟩,(R Z4436 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4538 u96 96),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u22 Z1025 22),(R (R Z5663 u36 36) u38 38),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u108 (R u106 Z2271 106) 108),(R (R Z6671 u105 105) u122 122),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u127 Z3263 127),(R Z7375 u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z191 u84 84),(R Z4857 u96 96),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1306,(R Z5803 u38 38),Z1306,Z1306⟩,⟨(R u113 Z2529 113),(R (R Z6873 u105 105) u122 122),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3561,(R (R Z7659 u28 28) u122 122),Z3561,Z3561⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z5064 u38 38) u84 84),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u22 Z1505 22),(R (R Z6094 u70 70) u118 118),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u49 Z2701 49),(R Z6989 u70 70),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3773⟩,⟨⟨(R u79 Z751 79),(R (R Z5262 u84 84) u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u108 Z1852 108),(R Z6304 u28 28),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u127 Z3051 127),(R Z7186 u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z4106⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4608 u38 38),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u22 Z1085 22),(R (R Z5719 u38 38) u96 96),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2313,(R Z6728 u70 70),Z2313,Z2313⟩,⟨(R u127 Z3298 127),Z7436,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z249,Z4891,Z249,Z249⟩,⟨(R Z1364 u28 28),Z5874,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u49 Z2546 49),(R Z6902 u70 70),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3618,(R Z7703 u118 118),Z3618,Z3618⟩⟩,⟨⟨(R u108 Z600 108),(R Z5129 u38 38),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1533,(R Z6140 u74 74),Z1533,Z1533⟩,⟨(R u63 Z2821 63),(R (R Z7035 u70 70) u122 122),(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3845⟩,⟨⟨(R u15 Z768 15),(R (R Z5281 u38 38) u84 84),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1919,(R Z6448 u122 122),Z1919,Z1919⟩,⟨(R u108 Z3116 108),(R (R Z7228 u28 28) u98 98),(R u108 Z3116 108),(R u108 Z3116 108)⟩,Z4184⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4690,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 Z1161 88),(R Z5751 u96 96),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u110 Z2383 110),(R Z6767 u28 28),(R u110 Z2383 110),(R u110 Z2383 110)⟩,⟨Z3412,(R (R Z7576 u28 28) u118 118),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z343 79),Z4962,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1423,Z5988,Z1423,Z1423⟩,⟨(R u113 Z2621 113),(R Z6929 u70 70),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3665,(R (R Z7796 u118 118) u122 122),Z3665,Z3665⟩⟩,⟨⟨(R u79 Z656 79),(R Z5153 u36 36),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1629 u28 28),Z6192,(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u40 Z2862 40),(R Z7071 u74 74),(R u40 Z2862 40),(R u40 Z2862 40)⟩,Z3879⟩,⟨⟨(R u22 Z876 22),(R Z5521 u96 96),(R u22 Z876 22),(R u22 Z876 22)⟩,⟨(R Z2024 u104 104),(R Z6511 u105 105),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z3163 127),Z7257,(R u127 Z3163 127),(R u127 Z3163 127)⟩,Z4366⟩⟩,⟨⟨⟨Z146,Z4764,Z146,Z146⟩,⟨Z1268,(R Z5775 u36 36),Z1268,Z1268⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6819 u28 28) u98 98),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3467,(R (R Z7633 u28 28) u98 98),Z3467,Z3467⟩⟩,⟨⟨(R u65 Z446 65),(R Z5021 u38 38),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1480,(R Z6042 u70 70),Z1480,Z1480⟩,⟨(R Z2672 u36 36),(R Z6963 u70 70),(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3722⟩,⟨⟨(R u15 Z726 15),Z5191,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1782,(R Z6248 u28 28),Z1782,Z1782⟩,⟨(R u113 Z2956 113),(R (R Z7118 u74 74) u98 98),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z4026⟩,⟨⟨Z940,(R Z5609 u36 36),Z940,Z940⟩,⟨Z2102,(R (R Z6563 u98 98) u118 118),Z2102,Z2102⟩,⟨(R u63 Z3232 63),Z7321,(R u63 Z3232 63),(R u63 Z3232 63)⟩,Z4450⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4556 u36 36) u38 38),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1063,(R Z5677 u38 38),Z1063,Z1063⟩,⟨(R u108 Z2276 108),(R Z6708 u122 122),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R u63 Z3267 63),(R Z7417 u105 105),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4864 u36 36),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1315,(R Z5811 u38 38),Z1315,Z1315⟩,⟨(R u113 Z2533 113),(R (R Z6885 u70 70) u74 74),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3577,(R (R (R Z7676 u28 28) u105 105) u118 118),Z3577,Z3577⟩⟩,⟨⟨(R u79 Z555 79),(R Z5072 u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u22 Z1511 22),(R (R Z6100 u70 70) u122 122),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u49 Z2719 49),(R (R Z6993 u70 70) u98 98),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3795⟩,⟨⟨(R u79 Z755 79),(R (R Z5266 u84 84) u96 96),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z1867 u98 98) u104 104),Z6316,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R u127 Z3063 127),(R Z7192 u98 98),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4120⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4616 u38 38),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u22 Z1095 22),(R (R Z5724 u38 38) u96 96),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R u110 Z2330 110),(R (R Z6736 u28 28) u74 74),(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3320,(R Z7443 u122 122),Z3320,Z3320⟩⟩,⟨⟨(R Z269 u38 38),Z4909,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1371,Z5910,Z1371,Z1371⟩,⟨(R u49 Z2550 49),(R (R Z6907 u70 70) u98 98),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3633,(R Z7711 u122 122),Z3633,Z3633⟩⟩,⟨⟨(R u108 Z610 108),Z5136,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R (R Z1548 u86 86) u96 96),(R (R Z6167 u74 74) u122 122),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u127 Z2834 127),(R (R Z7041 u28 28) u74 74),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3858⟩,⟨⟨(R u79 Z793 79),(R Z5290 u84 84),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R (R (R Z1973 u70 70) u98 98) u104 104) u118 118),(R Z6460 u28 28),(R (R (R (R Z1973 u70 70) u98 98) u104 104) u118 118),(R (R (R (R Z1973 u70 70) u98 98) u104 104) u118 118)⟩,⟨(R u63 Z3125 63),(R (R Z7236 u28 28) u118 118),(R u63 Z3125 63),(R u63 Z3125 63)⟩,(R (R Z4211 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4716,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1218 88),(R (R Z5756 u36 36) u38 38),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u110 Z2390 110),Z6782,(R u110 Z2390 110),(R u110 Z2390 110)⟩,⟨Z3420,(R Z7582 u105 105),Z3420,Z3420⟩⟩,⟨⟨Z354,(R (R Z5002 u36 36) u96 96),Z354,Z354⟩,⟨(R (R Z1441 u84 84) u96 96),Z6000,(R (R Z1441 u84 84) u96 96),(R (R Z1441 u84 84) u96 96)⟩,⟨(R u113 Z2632 113),(R (R Z6934 u28 28) u70 70),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3691⟩,⟨⟨(R u79 Z660 79),(R Z5157 u38 38),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6203,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2881 u24 24),(R Z7096 u74 74),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3883⟩,⟨⟨(R (R Z911 u84 84) u86 86),(R Z5539 u96 96),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z2029,(R Z6527 u118 118),Z2029,Z2029⟩,⟨Z3175,Z7269,Z3175,Z3175⟩,Z4397⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4775 u38 38) u84 84),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1283,(R Z5783 u36 36),Z1283,Z1283⟩,⟨(R (R Z2477 u44 44) u46 46),(R Z6829 u98 98),(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,⟨Z3498,(R Z7640 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z465,(R Z5027 u38 38),Z465,Z465⟩,⟨Z1490,(R (R Z6054 u28 28) u70 70),Z1490,Z1490⟩,⟨Z2681,(R (R Z6971 u28 28) u70 70),Z2681,Z2681⟩,Z3739⟩,⟨⟨(R u15 Z735 15),(R (R Z5213 u38 38) u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1788 u36 36),(R Z6255 u98 98),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2978,(R (R (R Z7135 u74 74) u98 98) u118 118),Z2978,Z2978⟩,Z4050⟩,⟨⟨Z961,(R Z5617 u38 38),Z961,Z961⟩,⟨(R Z2108 u42 42),(R Z6580 u105 105),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3248 127),(R Z7334 u28 28),(R u127 Z3248 127),(R u127 Z3248 127)⟩,Z4466⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4576 u36 36),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1071 u86 86),Z5707,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u108 (R u106 Z2281 106) 108),(R Z6715 u70 70),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R u63 Z3271 63),(R (R Z7424 u28 28) u98 98),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4868 u38 38),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1337 u74 74) u122 122),(R Z5815 u38 38),(R (R Z1337 u74 74) u122 122),(R (R Z1337 u74 74) u122 122)⟩,⟨(R u113 Z2537 113),(R (R Z6890 u70 70) u74 74),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3591,(R (R (R Z7687 u28 28) u118 118) u122 122),Z3591,Z3591⟩⟩,⟨⟨Z567,(R Z5104 u96 96),Z567,Z567⟩,⟨(R u22 Z1515 22),(R Z6108 u74 74),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 Z2744 113),(R Z7001 u70 70),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3816⟩,⟨⟨(R u15 Z760 15),(R (R Z5271 u36 36) u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1892 u38 38),(R Z6348 u122 122),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z3082,(R Z7201 u122 122),Z3082,Z3082⟩,Z4142⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4634,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1148,(R Z5738 u96 96),Z1148,Z1148⟩,⟨(R u110 (R u106 Z2375 106) 110),Z6749,(R u110 (R u106 Z2375 106) 110),(R u110 (R u106 Z2375 106) 110)⟩,⟨Z3326,Z7465,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z318 15),Z4917,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1381,(R Z5960 u74 74),Z1381,Z1381⟩,⟨Z2594,(R (R Z6915 u70 70) u118 118),Z2594,Z2594⟩,⟨Z3641,(R (R Z7732 u118 118) u122 122),Z3641,Z3641⟩⟩,⟨⟨(R u15 Z621 15),(R Z5140 u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6174,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 Z2846 127),(R Z7045 u74 74),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3863⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5305 u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u40 Z1981 40),(R (R Z6485 u28 28) u118 118),(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨(R u63 Z3137 63),Z7245,(R u63 Z3137 63),(R u63 Z3137 63)⟩,(R Z4238 u84 84)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4733,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R Z5760 u36 36) u38 38),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨(R u110 Z2394 110),Z6790,(R u110 Z2394 110),(R u110 Z2394 110)⟩,⟨Z3439,(R (R Z7591 u98 98) u105 105),Z3439,Z3439⟩⟩,⟨⟨(R u88 Z385 88),(R Z5008 u96 96),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R (R Z1445 u84 84) u96 96),(R Z6028 u122 122),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u113 Z2636 113),(R Z6938 u70 70),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3697⟩,⟨⟨Z682,(R Z5163 u38 38),Z682,Z682⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6226 u118 118),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2912,(R (R Z7107 u28 28) u74 74),Z2912,Z2912⟩,(R Z3938 u38 38)⟩,⟨⟨(R Z915 u86 86),(R Z5547 u36 36),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u40 Z2050 40),(R Z6536 u98 98),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z3188,(R (R Z7292 u118 118) u122 122),Z3188,Z3188⟩,Z4422⟩⟩,⟨⟨⟨Z174,(R Z4816 u36 36),Z174,Z174⟩,⟨Z1288,(R Z5787 u36 36),Z1288,Z1288⟩,⟨(R u49 Z2515 49),Z6836,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3533,(R (R Z7644 u28 28) u98 98),Z3533,Z3533⟩⟩,⟨⟨(R Z483 u42 42),Z5044,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1495,(R (R Z6062 u70 70) u98 98),Z1495,Z1495⟩,⟨Z2690,(R (R (R Z6976 u28 28) u70 70) u105 105),Z2690,Z2690⟩,Z3759⟩,⟨⟨(R u79 Z743 79),(R Z5230 u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1798,(R Z6272 u105 105),Z1798,Z1798⟩,⟨(R Z2991 u42 42),(R (R Z7171 u74 74) u122 122),(R Z2991 u42 42),(R Z2991 u42 42)⟩,Z4074⟩,⟨⟨(R Z967 u84 84),Z5647,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2212 u44 44),(R Z6608 u105 105),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3252 127),(R Z7343 u98 98),(R u127 Z3252 127),(R u127 Z3252 127)⟩,Z4490⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27751 ok27751)
