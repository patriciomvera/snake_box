import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s33763 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375413) (lf 9002812839971183280166) (lf 57349)) (node (lf 25841275035655) (lf 13691805772) (lf 25841275035655) (lf 25841275035655)) (node (lf 129207314784459) (lf 119859653066816) (lf 129207314784459) (lf 129207314784459)) (node (lf 16846250155) (lf 909832140035276850) (lf 16846250155) (lf 16846250155))) (node (node (lf 1138699) (lf 3359067) (lf 9003001997752602951730) (lf 1138699)) (node (lf 131954281660560) (lf 9664364560) (lf 131954281660560) (lf 131954281660560)) (node (lf 8929206034056095482002) (lf 9298140910026889052236) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 112434676557187077582389332) (lf 1004423676470984774) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 46732801122323) (lf 3539327) (lf 1098989367538319434) (lf 46732801122323)) (node (lf 1531963) (lf 864793387331960872) (lf 1531963) (lf 1531963)) (node (lf 120410684874907) (lf 860280996443275272) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846250203) (lf 6936642379230459625480) (lf 16846250203) (lf 16846250203))) (node (node (lf 10478164998020239958042) (lf 131954482479148) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 516151) (lf 1135020364117164076) (lf 516151) (lf 516151)) (node (lf 1990887) (lf 1098959680724000788) (lf 1990887) (lf 1990887)) (node (lf 17249018097) (lf 990866692060708872) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1597575) (lf 3408193) (lf 8560262118987189125158) (lf 1597575)) (node (lf 2751782921) (lf 123158993854540) (lf 2751782921) (lf 2751782921)) (node (lf 7315497029) (lf 1135030264285593664) (lf 7315497029) (lf 7315497029)) (node (lf 7584210991) (lf 882808887433527356) (lf 7584210991) (lf 7584210991))) (node (node (lf 10537279621) (lf 3309923) (lf 8560199080687033729084) (lf 10537279621)) (node (lf 8929061901273753084066) (lf 864776894657396764) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 64327403610133) (lf 9298140911126400680014) (lf 64327403610133) (lf 64327403610133)) (node (lf 8121147479) (lf 111057922941002) (lf 8121147479) (lf 8121147479))) (node (node (lf 1237127) (lf 819744752848519196) (lf 1237127) (lf 1237127)) (node (lf 7010609527555859234970) (lf 112155823800360) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 51132995575837) (lf 972852292678778888) (lf 51132995575837) (lf 51132995575837)) (node (lf 139105067245789) (lf 8117315064743311228936) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14832607389) (lf 107214463991860) (lf 14832607389) (lf 14832607389)) (node (lf 1597507) (lf 819750795330633774) (lf 1597507) (lf 1597507)) (node (lf 7315693637) (lf 1004418176765280294) (lf 7315693637) (lf 7315693637)) (node (lf 3350935) (lf 9002776801278559600660) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221568645) (lf 3293511) (lf 8560136020396645777450) (lf 13221568645)) (node (lf 102816082649227) (lf 981902379597906006) (lf 102816082649227) (lf 102816082649227)) (node (lf 999912930287337614) (lf 14630469716) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8657969261) (lf 105015977803836) (lf 8657969261) (lf 8657969261))) (node (node (lf 11745239183) (lf 3285391) (lf 891820485607211076) (lf 11745239183)) (node (lf 16443154611) (lf 10469670940) (lf 16443154611) (lf 16443154611)) (node (lf 135804250415303) (lf 138553498501204) (lf 135804250415303) (lf 135804250415303)) (node (lf 13872528070710259515496) (lf 1098993765584617535) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 14563942549) (lf 100066497314856) (lf 14563942549) (lf 14563942549)) (node (lf 35738221977645) (lf 95663149137964) (lf 35738221977645) (lf 35738221977645)) (node (lf 1008927827197264028) (lf 765693306889125908) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 1007735) (lf 7231970428395444469768) (lf 1007735) (lf 1007735))) (node (node (lf 1269903) (lf 123158390030390) (lf 1269903) (lf 1269903)) (node (lf 97926681115943859833552900) (lf 119858847760436) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040927463) (lf 1004406082405629994) (lf 16040927463) (lf 16040927463)) (node (lf 3195157) (lf 7748515297854340235284) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13355835527) (lf 3227987) (lf 990885383758381098) (lf 13355835527)) (node (lf 11142328850567594819598) (lf 79167790317584) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 63227757764691) (lf 16913268860) (lf 63227757764691) (lf 63227757764691)) (node (lf 16443662547) (lf 990899682979577924) (lf 16443662547) (lf 16443662547))) (node (node (lf 3422724115) (lf 3449251) (lf 9003002007648207601732) (lf 3422724115)) (node (lf 12282388631) (lf 1008926173768138780) (lf 12282388631) (lf 12282388631)) (node (lf 15101272279) (lf 1135039062526099568) (lf 15101272279) (lf 15101272279)) (node (lf 141303956185305) (lf 1044956066809110620) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10537361547) (lf 98966985670700) (lf 10537361547) (lf 10537361547)) (node (lf 139101174472891) (lf 981886979388424236) (lf 139101174472891) (lf 139101174472891)) (node (lf 1013431976714764448) (lf 1004413777510744084) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 2023647) (lf 9002893888271801679880) (lf 2023647) (lf 2023647))) (node (node (lf 1581217) (lf 123157785894970) (lf 1581217) (lf 1581217)) (node (lf 1035941177349128326) (lf 12214501430) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13282196226605860028456) (lf 1004423674591936554) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3326245) (lf 8560262109091584475156) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 90119) (lf 3473719) (lf 846767996659007526) (lf 90119)) (node (lf 30239724199943) (lf 14362894422) (lf 30239724199943) (lf 30239724199943)) (node (lf 8043708269824413548682) (lf 7896125303430559924288) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129722712109) (lf 972882534818578482) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 1171595) (lf 3178845) (lf 7453367414664683094076) (lf 1171595)) (node (lf 32439284441139) (lf 131951059927056) (lf 32439284441139) (lf 32439284441139)) (node (lf 48933972369429) (lf 963883575726997582) (lf 48933972369429) (lf 48933972369429)) (node (lf 112434676557187076642734132) (lf 1098987168514957382) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 10182981059645553156114) (lf 10939924496) (lf 9003002015344788996178) (lf 10182981059645553156114)) (node (lf 94905178124558541550665754) (lf 12885426216) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8191345281055680184474) (lf 846751500964691976) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2072701) (lf 7748299118475156291592) (lf 2072701) (lf 2072701))) (node (node (lf 103914386186389) (lf 878300895061114926) (lf 103914386186389) (lf 103914386186389)) (node (lf 1564855) (lf 123159664312364) (lf 1564855) (lf 1564855)) (node (lf 1925315) (lf 860280998456541222) (lf 1925315) (lf 1925315)) (node (lf 17248952513) (lf 1098953083654602760) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1335443) (lf 3522881) (lf 9003001991155533185062) (lf 1335443)) (node (lf 1400875) (lf 113262784577614) (lf 1400875) (lf 1400875)) (node (lf 13758980293) (lf 119860458373196) (lf 13758980293) (lf 13758980293)) (node (lf 16175194319) (lf 1004413780195098684) (lf 16175194319) (lf 16175194319))) (node (node (lf 85771571773572) (lf 3539303) (lf 9002956967253887303740) (lf 85771571773572)) (node (lf 1482805) (lf 10469343260) (lf 1482805) (lf 1482805)) (node (lf 64327135043605) (lf 9298239990318203011150) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130791) (lf 1099000918181838922) (lf 16712130791) (lf 16712130791))) (node (node (lf 14429642899) (lf 13087506460) (lf 14429642899) (lf 14429642899)) (node (lf 9224227823600260169882) (lf 119852807913512) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12839492372788972978204) (lf 1044940126038065160) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 141304224719037) (lf 6936741458422261956616) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 778273) (lf 1080962877555081268) (lf 778273) (lf 778273)) (node (lf 680003) (lf 6863008549512073887796) (lf 680003) (lf 680003)) (node (lf 827461) (lf 1004423674323501094) (lf 827461) (lf 827461)) (node (lf 3227913) (lf 8560090972305744085012) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1105927) (lf 3244363) (lf 8560172049193664806954) (lf 1105927)) (node (lf 1053944578863022218) (lf 123159933640794) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 7583948877) (lf 16912449620) (lf 7583948877) (lf 7583948877)) (node (lf 140753663541480) (lf 1099000917242314812) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 11745222791) (lf 3506545) (lf 8560199085085080240196) (lf 11745222791)) (node (lf 12685058197) (lf 138548935098396) (lf 12685058197) (lf 12685058197)) (node (lf 9076798002144061571270) (lf 9150566962934502342742) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13872528070710125199448) (lf 990910678095855704) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 1319049) (lf 1335336) (lf 1319049) (lf 1319049)) (node (lf 68723839311917) (lf 864790088797028396) (lf 68723839311917) (lf 68723839311917)) (node (lf 1826911) (lf 1004400583371014164) (lf 1826911) (lf 1826911)) (node (lf 909407) (lf 7969840191345168711688) (lf 909407) (lf 909407))) (node (node (lf 1564823) (lf 1135014320695902262) (lf 1564823) (lf 1564823)) (node (lf 125357547602052) (lf 138550545711156) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040911047) (lf 891817740988891178) (lf 16040911047) (lf 16040911047)) (node (lf 3391773) (lf 882786898073387028) (lf 3391773) (lf 3391773)))) (node (node (node (lf 7305658333200028598407) (lf 3424597) (lf 7969840214434912895026) (lf 7305658333200028598407)) (node (lf 11745419407) (lf 9664036880) (lf 11745419407) (lf 11745419407)) (node (lf 102158438020456222141603906) (lf 927853679062138956) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16846315731) (lf 1044957722250641476) (lf 16846315731) (lf 16846315731))) (node (node (lf 82814444134824463330082835) (lf 3219847) (lf 8117513257211776352326) (lf 82814444134824463330082835)) (node (lf 9076653868811560468630) (lf 102258474057768) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1794139) (lf 105014769737770) (lf 1794139) (lf 1794139)) (node (lf 9445854497302812360920) (lf 1098999268176199772) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 14698111123) (lf 105564055535660) (lf 14698111123) (lf 14698111123)) (node (lf 106115557138589) (lf 1135012667535654956) (lf 106115557138589) (lf 106115557138589)) (node (lf 843877) (lf 972882532805312532) (lf 843877) (lf 843877)) (node (lf 9445859000902036996286) (lf 891787500258377736) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1368227) (lf 1135014320964337722) (lf 1368227) (lf 1368227)) (node (lf 50033081294923) (lf 1008911882130030650) (lf 50033081294923) (lf 50033081294923)) (node (lf 1117024664621465828) (lf 105014769844266) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3162411) (lf 1044916484659019796) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1106053) (lf 3391803) (lf 8560172046994641551398) (lf 1106053)) (node (lf 10847144912192706764806) (lf 16107462768) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 1679437) (lf 9298086860234290741312) (lf 1679437) (lf 1679437)) (node (lf 62129722466349) (lf 1044940128856637490) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 11476787339) (lf 3293533) (lf 8560172059089269456956) (lf 11476787339)) (node (lf 11289920815357227335731) (lf 123154966675472) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 64327135158341) (lf 1135020364117213262) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104933028021) (lf 972888583004946506) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10537312403) (lf 123156242235408) (lf 9003002018643323879512) (lf 10537312403)) (node (lf 138001394393267) (lf 13825065000) (lf 138001394393267) (lf 138001394393267)) (node (lf 1810525) (lf 1004410478170505224) (lf 1810525) (lf 1810525)) (node (lf 68727329366077) (lf 666607518889443336) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10805813397) (lf 107214061338670) (lf 10805813397) (lf 10805813397)) (node (lf 1441222253865320508) (lf 1135026961187029036) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 1597603) (lf 1004406082137194534) (lf 1597603) (lf 1597603)) (node (lf 3187075) (lf 7748380189865518874644) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1409359877) (lf 3227973) (lf 6936777505910978658346) (lf 1409359877)) (node (lf 32438613270539) (lf 1135020368882270286) (lf 32438613270539) (lf 32438613270539)) (node (lf 1695823) (lf 138552156323916) (lf 1695823) (lf 1695823)) (node (lf 16040911055) (lf 972882535489667132) (lf 16040911055) (lf 16040911055))) (node (node (lf 112160656146564) (lf 3260777) (lf 9002983988851651575868) (lf 112160656146564)) (node (lf 64324987412501) (lf 1008905283046899740) (lf 64324987412501) (lf 64324987412501)) (node (lf 1761367) (lf 1080981565829988436) (lf 1761367) (lf 1761367)) (node (lf 16577880247) (lf 990907379560972370) (lf 16577880247) (lf 16577880247))) (node (node (lf 10134659209) (lf 123156242333724) (lf 10134659209) (lf 10134659209)) (node (lf 35738222026781) (lf 981902372551442472) (lf 35738222026781) (lf 35738222026781)) (node (lf 139103053766861) (lf 122604674187272) (lf 139103053766861) (lf 139103053766861)) (node (lf 1153060609606975676) (lf 8117333079141820743688) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 778263) (lf 837769597188259894) (lf 778263) (lf 778263)) (node (lf 1728707) (lf 837768492375031860) (lf 1728707) (lf 1728707)) (node (lf 134155989721284) (lf 91266713640998) (lf 134155989721284) (lf 134155989721284)) (node (lf 3440907) (lf 7453331363877431509012) (lf 3440907) (lf 3440907)))) (node (node (node (lf 4764803079) (lf 3178833) (lf 8560181056392919564330) (lf 4764803079)) (node (lf 59927477723179) (lf 131956429054064) (lf 59927477723179) (lf 59927477723179)) (node (lf 184725470298188) (lf 136353804124246) (lf 184725470298188) (lf 184725470298188)) (node (lf 7852679251) (lf 909834883244310596) (lf 7852679251) (lf 7852679251))) (node (node (lf 1187857) (lf 3178869) (lf 8117513256112264724548) (lf 1187857)) (node (lf 1098981675319574676) (lf 7896134290838605381660) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 9076798001593970114710) (lf 1135030265761988694) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775456473) (lf 1044957723592818776) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 972865490509791368) (lf 13086916648) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 68723570810909) (lf 837769590141796396) (lf 68723570810909) (lf 68723570810909)) (node (lf 1843423) (lf 882810540257738772) (lf 1843423) (lf 1843423)) (node (lf 2105583) (lf 9002857859474782650376) (lf 2105583) (lf 2105583))) (node (node (lf 2214830097) (lf 918836589504331834) (lf 2214830097) (lf 2214830097)) (node (lf 12027664488512300269574) (lf 1008919578308886580) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15503777959) (lf 1004413778987139114) (lf 15503777959) (lf 15503777959)) (node (lf 3440927) (lf 7748542319452104507412) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1188959098322862084) (lf 3408215) (lf 9002857882564526833714) (lf 1188959098322862084)) (node (lf 8781505959233624260750) (lf 1008905282241593360) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102158438020456222074355730) (lf 9298086866831360507980) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2007157) (lf 1098986074036666436) (lf 2007157) (lf 2007157))) (node (node (lf 14161191059) (lf 3441021) (lf 1044943972449714246) (lf 14161191059)) (node (lf 1581239) (lf 11677319208) (lf 1581239) (lf 1581239)) (node (lf 104576584825608357357895706) (lf 115461539487826) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8389615675) (lf 127558314983528) (lf 8389615675) (lf 8389615675))) (node (node (lf 8043618171440365453450) (lf 112163272884268) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 864795044787683484) (lf 14362001452) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 942187) (lf 990873288258060308) (lf 942187) (lf 942187)) (node (lf 8658067521) (lf 8560199052099731406856) (lf 8658067521) (lf 8658067521))) (node (node (lf 3020234757) (lf 927848738507571264) (lf 3020234757) (lf 3020234757)) (node (lf 99740291233317385855918146) (lf 1008919578711539770) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 136355549880548) (lf 1098971775352168490) (lf 136355549880548) (lf 136355549880548)) (node (lf 3359023) (lf 6936741474914936373286) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1597573) (lf 3522875) (lf 891803992932794406) (lf 1597573)) (node (lf 1035927981531652258) (lf 927853686511222860) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 51132458688581) (lf 1008923977160769600) (lf 51132458688581) (lf 51132458688581)) (node (lf 110016382146554406048989228) (lf 122607492759602) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 13624500363) (lf 3162467) (lf 7969885255928744820796) (lf 13624500363)) (node (lf 102816485367955) (lf 9298122862643030704144) (lf 102816485367955) (lf 102816485367955)) (node (lf 64327672078421) (lf 9298122896727891165262) (lf 64327672078421) (lf 64327672078421)) (node (lf 1135043461982863540) (lf 1004423676739420234) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 810733704834072708) (lf 89620666974236) (lf 1098999263142969436) (lf 810733704834072708)) (node (lf 102816351084699) (lf 1835048) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725718605901) (lf 1004413776705437704) (lf 68725718605901) (lf 68725718605901)) (node (lf 114852675792889672658419772) (lf 7231871349203642138632) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 121508719763613) (lf 837768497676632116) (lf 121508719763613) (lf 121508719763613)) (node (lf 1581245) (lf 6715425586424339398702) (lf 1581245) (lf 1581245)) (node (lf 7852597349) (lf 1004411579695415334) (lf 7852597349) (lf 7852597349)) (node (lf 3285391) (lf 6936741465019331723284) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630683653) (lf 3162439) (lf 7305757423382114566186) (lf 4630683653)) (node (lf 10994520702001000833034) (lf 15033983060) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 113813078204559) (lf 15034073166) (lf 113813078204559) (lf 113813078204559)) (node (lf 1974385) (lf 1004423675799896124) (lf 1974385) (lf 1974385))) (node (node (lf 3154239499) (lf 3195245) (lf 1044938474891575356) (lf 3154239499)) (node (lf 7852171285) (lf 1008911880116764700) (lf 7852171285) (lf 7852171285)) (node (lf 103367511432038939215052822) (lf 1080983764853276756) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9150697582724241866934) (lf 1044957723190165586) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14563860617) (lf 1135014318951071772) (lf 14563860617) (lf 14563860617)) (node (lf 68723570860085) (lf 138553498501160) (lf 68723570860085) (lf 68723570860085)) (node (lf 123709890863261) (lf 860278798225293332) (lf 123709890863261) (lf 123709890863261)) (node (lf 1153060609204125884) (lf 6936777487219280986120) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1319055) (lf 107214598209590) (lf 1319055) (lf 1319055)) (node (lf 11953940565911115702338) (lf 112162266251316) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7047274567) (lf 1099000915765919782) (lf 7047274567) (lf 7047274567)) (node (lf 3490065) (lf 8560136008302017871892) (lf 3490065) (lf 3490065)))) (node (node (node (lf 10134560903) (lf 3293521) (lf 9002956957358282653738) (lf 10134560903)) (node (lf 25841409253391) (lf 1135039060579942512) (lf 25841409253391) (lf 25841409253391)) (node (lf 184725470298128) (lf 136354072559706) (lf 184725470298128) (lf 184725470298128)) (node (lf 7718199347) (lf 1004418178778546244) (lf 7718199347) (lf 7718199347))) (node (node (lf 10805715081) (lf 3252619) (lf 8560262135479863541828) (lf 10805715081)) (node (lf 11437512784544503578662) (lf 123155771981852) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 189121973370964) (lf 1080987070501879898) (lf 189121973370964) (lf 189121973370964)) (node (lf 17249018101) (lf 1098997069152944216) (lf 17249018101) (lf 17249018101))) (node (node (lf 3959644179) (lf 15033983016) (lf 3959644179) (lf 3959644179)) (node (lf 95509714816837451367415836) (lf 1116992771199516716) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 141302345474265) (lf 891794096455729172) (lf 141302345474265) (lf 141302345474265)) (node (lf 2056431) (lf 7969876220142187741192) (lf 2056431) (lf 2056431))) (node (node (lf 10805813393) (lf 102265520816186) (lf 10805813393) (lf 10805813393)) (node (lf 127008023109831) (lf 1008926175378751540) (lf 127008023109831) (lf 127008023109831)) (node (lf 108807751488355205487820840) (lf 972882534281707562) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3195173) (lf 8560235087493820203028) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1188972292932182020) (lf 3211609) (lf 9002902918560800620594) (lf 1188972292932182020)) (node (lf 16174817425) (lf 105562780467216) (lf 16174817425) (lf 16174817425)) (node (lf 1089990970954113218) (lf 8043744298613848326220) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 68727597867093) (lf 1004413780866187334) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14161240211) (lf 3383707) (lf 990902975944425546) (lf 14161240211)) (node (lf 16711688373) (lf 963869282075574312) (lf 16711688373) (lf 16711688373)) (node (lf 121510733439131) (lf 860268901815189512) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980599003) (lf 134148204101727) (lf 16980599003) (lf 16980599003))) (node (node (lf 51131384569877) (lf 15033720876) (lf 51131384569877) (lf 51131384569877)) (node (lf 1135012671898681500) (lf 16643981356) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 1990885) (lf 1044957719029415956) (lf 1990885) (lf 1990885)) (node (lf 17249050873) (lf 9002956938666584981512) (lf 17249050873) (lf 17249050873))) (node (node (lf 1315106070263562244) (lf 1080969471201927232) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 99740291233317385788735498) (lf 1135030263882940474) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7181262891) (lf 882810542271004722) (lf 7181262891) (lf 7181262891)) (node (lf 3162419) (lf 8560054953404329705510) (lf 3162419) (lf 3162419)))))) (node (node (node (node (node (lf 90117) (lf 3359031) (lf 7231970444888118886438) (lf 90117)) (node (lf 56628003282983) (lf 13825761358) (lf 56628003282983) (lf 56628003282983)) (node (lf 129207314800843) (lf 15033958464) (lf 129207314800843) (lf 129207314800843)) (node (lf 15772246187) (lf 1004413779524010034) (lf 15772246187) (lf 15772246187))) (node (node (lf 2885902347) (lf 3391835) (lf 1044932977333436466) (lf 2885902347)) (node (lf 131954281660560) (lf 117657408552976) (lf 131954281660560) (lf 131954281660560)) (node (lf 51133264076883) (lf 1080987069562355788) (lf 51133264076883) (lf 51133264076883)) (node (lf 112434676557187077582258228) (lf 1044957722384859206) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 46732801187861) (lf 15033720899) (lf 8117540285406610391122) (lf 46732801187861)) (node (lf 33539064487979) (lf 12482723880) (lf 33539064487979) (lf 33539064487979)) (node (lf 138003407855771) (lf 1004396184519131144) (lf 138003407855771) (lf 138003407855771)) (node (lf 16846250171) (lf 7231790284410349322248) (lf 16846250171) (lf 16846250171))) (node (node (lf 10478164998020038606868) (lf 136350381572140) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 516143) (lf 15033073708) (lf 516143) (lf 516143)) (node (lf 1892547) (lf 1098983322371915796) (lf 1892547) (lf 1892547)) (node (lf 17249018081) (lf 9003001974662858768392) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1204363) (lf 3440961) (lf 9002983976757023670310) (lf 1204363)) (node (lf 7046766631) (lf 123158994116684) (lf 7046766631) (lf 7046766631)) (node (lf 7315628109) (lf 113263388508236) (lf 7315628109) (lf 7315628109)) (node (lf 7449731119) (lf 1004410481660166204) (lf 7449731119) (lf 7449731119))) (node (node (lf 13758505093) (lf 3342691) (lf 909830486070214716) (lf 13758505093)) (node (lf 8929043885775664726162) (lf 10469310492) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327672045637) (lf 1117015866715603022) (lf 64327672045637) (lf 64327672045637)) (node (lf 8121147447) (lf 122609103372362) (lf 8121147447) (lf 8121147447))) (node (node (lf 1499287) (lf 837759151358033948) (lf 1499287) (lf 1499287)) (node (lf 9224227824150620029098) (lf 123158993141800) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725718556701) (lf 1004421473286946824) (lf 68725718556701) (lf 68725718556701)) (node (lf 139105067245757) (lf 8560036922513145774088) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 8117414157133615939732) (lf 963877534721294388) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 565315) (lf 837765193840148526) (lf 565315) (lf 565315)) (node (lf 893029) (lf 972882534013272102) (lf 893029) (lf 893029)) (node (lf 3457287) (lf 6936777493816350752788) (lf 3457287) (lf 3457287)))) (node (node (node (lf 1220741) (lf 3342663) (lf 846770195682263082) (lf 1220741)) (node (lf 837765199679471754) (lf 123159665205334) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1071978770998050958) (lf 1835092) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13577380161132323242088) (lf 103361341546556) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13892722831) (lf 3375473) (lf 9002902928456405270596) (lf 13892722831)) (node (lf 103915996995733) (lf 117658213859356) (lf 103915996995733) (lf 103915996995733)) (node (lf 119311441649815) (lf 1135043453861691476) (lf 119311441649815) (lf 119311441649815)) (node (lf 13872528070710259515480) (lf 1098993770618060882) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 1220745) (lf 107214597963816) (lf 1220745) (lf 1220745)) (node (lf 35738221977629) (lf 1116988373152940076) (lf 35738221977629) (lf 35738221977629)) (node (lf 1135030266232520860) (lf 1004396185324437524) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1007727) (lf 7305757404690416893960) (lf 1007727) (lf 1007727))) (node (node (lf 1564827) (lf 1080963977066709046) (lf 1564827) (lf 1564827)) (node (lf 125358017388738) (lf 15033860148) (lf 125358017388738) (lf 125358017388738)) (node (lf 16577798375) (lf 882810541734133802) (lf 16577798375) (lf 16577798375)) (node (lf 3277077) (lf 7969876226739257507860) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11208417415) (lf 3277139) (lf 9003001993354556440618) (lf 11208417415)) (node (lf 11745452199) (lf 9664004112) (lf 11745452199) (lf 11745452199)) (node (lf 63228026216531) (lf 136355548954736) (lf 63228026216531) (lf 63228026216531)) (node (lf 16443662515) (lf 990899676537126980) (lf 16443662515) (lf 16443662515))) (node (node (lf 5570207763) (lf 3506553) (lf 1044942872938086468) (lf 5570207763)) (node (lf 16577388723) (lf 1135030261869674524) (lf 16577388723) (lf 16577388723)) (node (lf 16711885015) (lf 105012488036360) (lf 16711885015) (lf 16711885015)) (node (lf 17249018089) (lf 1044957723861254236) (lf 17249018089) (lf 17249018089))) (node (node (lf 12550643867) (lf 100066497314860) (lf 12550643867) (lf 12550643867)) (node (lf 103916399665309) (lf 12885426220) (lf 103916399665309) (lf 103916399665309)) (node (lf 9445746397716005191840) (lf 945860935041040404) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 2023615) (lf 7453376393276635529224) (lf 2023615) (lf 2023615))) (node (node (lf 1843361) (lf 123158390063162) (lf 1843361) (lf 1843361)) (node (lf 1035945575395639430) (lf 117659958689846) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136905372803303) (lf 1044940128319766570) (lf 136905372803303) (lf 136905372803303)) (node (lf 3162407) (lf 972858890620960788) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 155655) (lf 3506487) (lf 9002857875967457067046) (lf 155655)) (node (lf 56628540203047) (lf 14631329882) (lf 56628540203047) (lf 56628540203047)) (node (lf 8634004080183119200394) (lf 927847081992372288) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 68726792478765) (lf 1004421476105519154) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1269899) (lf 3195229) (lf 7748515319844572790844) (lf 1269899)) (node (lf 32439284424723) (lf 136349106503696) (lf 32439284424723) (lf 32439284424723)) (node (lf 51132995625029) (lf 981897974504915022) (lf 51132995625029) (lf 51132995625029)) (node (lf 139104933028083) (lf 1099000917913403462) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10182981059645083369476) (lf 918841536031588368) (lf 1044950569519480914) (lf 10182981059645083369476)) (node (lf 94905178124558541550600218) (lf 123158187737128) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224371956933029675162) (lf 1004406080123928584) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727732019261) (lf 7969660047360073564168) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 12684861595) (lf 11678277678) (lf 12684861595) (lf 12684861595)) (node (lf 1564847) (lf 1117010363385823276) (lf 1564847) (lf 1564847)) (node (lf 1925283) (lf 860285396503117862) (lf 1925283) (lf 1925283)) (node (lf 17248821441) (lf 6272640663966070390804) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1597587) (lf 3547567) (lf 1044926380263669798) (lf 1597587)) (node (lf 32438747504683) (lf 963883583041880142) (lf 32438747504683) (lf 32438747504683)) (node (lf 14832738507) (lf 15034056780) (lf 14832738507) (lf 14832738507)) (node (lf 16175194287) (lf 945860937725395004) (lf 16175194287) (lf 16175194287))) (node (node (lf 918820095555354756) (lf 3178857) (lf 8117540273311982485564) (lf 918820095555354756)) (node (lf 4094074931) (lf 123155771654172) (lf 4094074931) (lf 4094074931)) (node (lf 102762974726248130400632852) (lf 9298276019115222040654) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16712130775) (lf 972892981051457618) (lf 16712130775) (lf 16712130775))) (node (node (lf 12282159239) (lf 927831143905607708) (lf 12282159239) (lf 12282159239)) (node (lf 1548349) (lf 15033073704) (lf 1548349) (lf 1548349)) (node (lf 123709890977997) (lf 1044957718224109576) (lf 123709890977997) (lf 123709890977997)) (node (lf 141304224522429) (lf 7231889363602151653384) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 221207) (lf 1080971125033140276) (lf 221207) (lf 221207)) (node (lf 1614019) (lf 100067638165556) (lf 1614019) (lf 1614019)) (node (lf 16443580645) (lf 1044940128051331110) (lf 16443580645) (lf 16443580645)) (node (lf 3293449) (lf 9002812830075578630164) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1006706695) (lf 3260747) (lf 882798992701292586) (lf 1006706695)) (node (lf 8633913991695749628042) (lf 1080983768276009050) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5302231057) (lf 119861129461846) (lf 5302231057) (lf 5302231057)) (node (lf 1990771) (lf 891820491177246788) (lf 1990771) (lf 1990771))) (node (node (lf 13892706439) (lf 3539313) (lf 909834884116725828) (lf 13892706439)) (node (lf 16443220149) (lf 7896125283639350624284) (lf 16443220149) (lf 16443220149)) (node (lf 8191327264458147414166) (lf 9298140915524447191126) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905775554793) (lf 990910671653404760) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14563942537) (lf 1597480) (lf 14563942537) (lf 14563942537)) (node (lf 68723839311901) (lf 12080021548) (lf 68723839311901) (lf 68723839311901)) (node (lf 778331) (lf 860290892853379092) (lf 778331) (lf 778331)) (node (lf 115457138689183988937637950) (lf 8117414143935113560072) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1826967) (lf 864793393975787578) (lf 1826967) (lf 1826967)) (node (lf 1026932878448541828) (lf 7600977391653600460852) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040911015) (lf 1004411579963850794) (lf 16040911015) (lf 16040911015)) (node (lf 3440925) (lf 9002893894868871446548) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1122313) (lf 3490133) (lf 8117414167024857743410) (lf 1122313)) (node (lf 16040452263) (lf 123154966347792) (lf 16040452263) (lf 16040452263)) (node (lf 102157552558725185994768402) (lf 1008919579919499340) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16846315699) (lf 107764958199876) (lf 16846315699) (lf 16846315699))) (node (node (lf 10134659219) (lf 3375485) (lf 9002956972751445442630) (lf 10134659219)) (node (lf 12953510069) (lf 360488) (lf 12953510069) (lf 12953510069)) (node (lf 51133398278219) (lf 107764958093380) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056315) (lf 1098999263142862940) (lf 2056315) (lf 2056315))) (node (node (lf 12550627467) (lf 105557613084716) (lf 12550627467) (lf 12550627467)) (node (lf 139101174472885) (lf 13690830892) (lf 139101174472885) (lf 139101174472885)) (node (lf 942181) (lf 972858889748545556) (lf 942181) (lf 942181)) (node (lf 2105473) (lf 9002902895471056437256) (lf 2105473) (lf 2105473))) (node (node (lf 1400995) (lf 13087801408) (lf 1400995) (lf 1400995)) (node (lf 58829040082955) (lf 119859250413626) (lf 58829040082955) (lf 58829040082955)) (node (lf 131957033582820) (lf 93465736896554) (lf 131957033582820) (lf 131957033582820)) (node (lf 3326251) (lf 9003056024455457079316) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1138821) (lf 3440955) (lf 882796793678037030) (lf 1138821)) (node (lf 100617059360903) (lf 16107724912) (lf 100617059360903) (lf 100617059360903)) (node (lf 5167996997) (lf 123158187900992) (lf 5167996997) (lf 5167996997)) (node (lf 68726792233005) (lf 1044957721042681906) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13624270987) (lf 3342685) (lf 882808888305942588) (lf 13624270987)) (node (lf 11289920813158069854226) (lf 1116971880478834704) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 46734814781461) (lf 8043744299713359953998) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104664461493) (lf 972888576562495562) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12147925139) (lf 123158389719056) (lf 9003056061838852423768) (lf 12147925139)) (node (lf 103916399583387) (lf 688168) (lf 103916399583387) (lf 103916399583387)) (node (lf 51133398294605) (lf 891787499385962504) (lf 51133398294605) (lf 51133398294605)) (node (lf 68727329235005) (lf 9002677715489687502856) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 103914654638229) (lf 1135014320159031342) (lf 103914654638229) (lf 103914654638229)) (node (lf 11806492703664705601568) (lf 131956428636204) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 8929278100447367282850) (lf 882810541465698342) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195139) (lf 7969741118750436147220) (lf 3195139) (lf 3195139)))) (node (node (node (lf 73733) (lf 3260741) (lf 7231925411090868355114) (lf 73733)) (node (lf 58827831877675) (lf 117660831105108) (lf 58827831877675) (lf 58827831877675)) (node (lf 5302214727) (lf 13825114190) (lf 5302214727) (lf 5302214727)) (node (lf 16040911023) (lf 972880879981101116) (lf 16040911023) (lf 16040911023))) (node (node (lf 112160656195716) (lf 3309929) (lf 8560280145480326545468) (lf 112160656195716)) (node (lf 4094074901) (lf 102265050841116) (lf 4094074901) (lf 4094074901)) (node (lf 48934106587207) (lf 1117010363385823316) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577781975) (lf 990907373118521426) (lf 16577781975) (lf 16577781975))) (node (node (lf 1237141) (lf 123158389817372) (lf 1237141) (lf 1237141)) (node (lf 68723839311931) (lf 123159664312360) (lf 68723839311931) (lf 68723839311931)) (node (lf 121510733389981) (lf 1098983321566609416) (lf 121510733389981) (lf 121510733389981)) (node (lf 9445872513900345000124) (lf 8560054936911655288840) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 778255) (lf 864791194952532022) (lf 778255) (lf 778255)) (node (lf 1613893) (lf 105565196386356) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 122606687453222) (lf 1892455) (lf 1892455)) (node (lf 3457291) (lf 7748479269057321205780) (lf 3457291) (lf 3457291)))) (node (node (node (lf 4765048839) (lf 3211601) (lf 891806191956049962) (lf 4765048839)) (node (lf 7315365933) (lf 138553498820732) (lf 7315365933) (lf 7315365933)) (node (lf 184723188580368) (lf 138552827412566) (lf 184723188580368) (lf 184723188580368)) (node (lf 7852679219) (lf 1004413780731969604) (lf 7852679219) (lf 7852679219))) (node (node (lf 1224996691971784712) (lf 3195253) (lf 8560235113882099269700) (lf 1224996691971784712)) (node (lf 1499191) (lf 8043708243428550230044) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 9150666042126304673878) (lf 1777753) (lf 1777753)) (node (lf 16712130793) (lf 118760074477656) (lf 16712130793) (lf 16712130793))) (node (node (lf 1269787) (lf 117660831105064) (lf 1269787) (lf 1269787)) (node (lf 68723570745373) (lf 12214255660) (lf 68723570745373) (lf 68723570745373)) (node (lf 1827035) (lf 882786897200971796) (lf 1827035) (lf 1827035)) (node (lf 2105567) (lf 7305793433487435923464) (lf 2105567) (lf 2105567))) (node (node (lf 4362346525) (lf 918841538850160698) (lf 4362346525) (lf 4362346525)) (node (lf 12027736546106338197510) (lf 981883680853753908) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1908841) (lf 945860936517435434) (lf 1908841) (lf 1908841)) (node (lf 3473695) (lf 9002920916466635718676) (lf 3473695) (lf 3473695)))) (node (node (node (lf 9740061023700435124228) (lf 3424599) (lf 882803390747803698) (lf 9740061023700435124228)) (node (lf 12953444497) (lf 100065222246416) (lf 12953444497) (lf 12953444497)) (node (lf 133605361377491) (lf 963882476215369804) (lf 133605361377491) (lf 133605361377491)) (node (lf 66528306159701) (lf 1098986069003329604) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 12013723795) (lf 3506557) (lf 1098987168515063878) (lf 12013723795)) (node (lf 16711688375) (lf 837768490630152232) (lf 16711688375) (lf 16711688375)) (node (lf 104576584825607806998102042) (lf 127556167467103) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8255135803) (lf 1099005860212703327) (lf 8255135803) (lf 8255135803))) (node (node (lf 1286173) (lf 113262784528428) (lf 1286173) (lf 1286173)) (node (lf 1135012671898730676) (lf 14630469676) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 13060808272824844976194) (lf 1004423673115541524) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 8658034801) (lf 909801898767892488) (lf 8658034801) (lf 8658034801))) (node (node (lf 6778363945) (lf 123158188548160) (lf 6778363945) (lf 6778363945)) (node (lf 99739700883462732043010058) (lf 123157785247802) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1925227) (lf 1099000916034355242) (lf 1925227) (lf 1925227)) (node (lf 3408175) (lf 7231889380094826070054) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1138823) (lf 3277117) (lf 8560199068592405823526) (lf 1138823)) (node (lf 1035923583015338118) (lf 112163272949836) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 59928551710789) (lf 8855401031261475225664) (lf 59928551710789) (lf 59928551710789)) (node (lf 110016824868412175078228012) (lf 1098983324385181746) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 10537279627) (lf 3195235) (lf 8560181066288524214332) (lf 10537279627)) (node (lf 102816619585683) (lf 1008926172962832400) (lf 102816619585683) (lf 102816619585683)) (node (lf 51133264076821) (lf 1008926177123582030) (lf 51133264076821) (lf 51133264076821)) (node (lf 1117027414004498612) (lf 1044946171204460618) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1237015) (lf 89620667007004) (lf 1099005860212736104) (lf 1237015)) (node (lf 138001260109995) (lf 16107044904) (lf 138001260109995) (lf 138001260109995)) (node (lf 51133398229021) (lf 945860934235734024) (lf 51133398229021) (lf 51133398229021)) (node (lf 114852675792889672658288700) (lf 7305658325498614562824) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12684861589) (lf 12080930868) (lf 12684861589) (lf 12684861589)) (node (lf 12953559201) (lf 6862999539014284247086) (lf 12953559201) (lf 12953559201)) (node (lf 7047258181) (lf 909832139229970470) (lf 7047258181) (lf 7047258181)) (node (lf 3293443) (lf 7231889370199221420052) (lf 3293443) (lf 3293443)))) (node (node (node (lf 565253) (lf 3211591) (lf 7453331375972059414570) (lf 565253)) (node (lf 10994736881380318609451) (lf 131954482479188) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 131405532717199) (lf 131955220676686) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129856946281) (lf 1044940129527726140) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5301985295) (lf 3244397) (lf 9003056046445689634876) (lf 5301985295)) (node (lf 11363716799950764785684) (lf 9298023790048298139676) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 119311441748167) (lf 1135026961187029076) (lf 119311441748167) (lf 119311441748167)) (node (lf 2039929) (lf 115461539594322) (lf 2039929) (lf 2039929))) (node (node (lf 1777815) (lf 10939105320) (lf 1777815) (lf 1777815)) (node (lf 33539064438813) (lf 1135043453861691432) (lf 33539064438813) (lf 33539064438813)) (node (lf 139103322218653) (lf 747678908379611156) (lf 139103322218653) (lf 139103322218653)) (node (lf 1056891) (lf 7231925392399170682888) (lf 1056891) (lf 1056891))) (node (node (lf 1564833) (lf 963877534855512118) (lf 1564833) (lf 1564833)) (node (lf 11953868503918561476612) (lf 113261777895476) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7047274535) (lf 860285396771553322) (lf 7047274535) (lf 7047274535)) (node (lf 3424531) (lf 846758101054357524) (lf 3424531) (lf 3424531)))) (node (node (node (lf 11208302727) (lf 3342673) (lf 972870985248866346) (lf 11208302727)) (node (lf 61026049810471) (lf 1135043458626453624) (lf 61026049810471) (lf 61026049810471)) (node (lf 184725470281744) (lf 138553095848026) (lf 184725470281744) (lf 184725470281744)) (node (lf 111830139851395719213236274) (lf 972885284470063172) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1187977) (lf 3375481) (lf 972885278900027460) (lf 1187977)) (node (lf 11437512784544503578646) (lf 8043744272225569259548) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 189124053770326) (lf 1117015867520909402) (lf 189124053770326) (lf 189124053770326)) (node (lf 136905641238745) (lf 1098997064119607384) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 3959644171) (lf 131952334995496) (lf 3959644171) (lf 3959644171)) (node (lf 95509714830349899516968988) (lf 864793387331960876) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 123709890961569) (lf 1004411578487455764) (lf 123709890961569) (lf 123709890961569)) (node (lf 2056415) (lf 8117450172732132589576) (lf 2056415) (lf 2056415))) (node (node (lf 12953329821) (lf 107214866645050) (lf 12953329821) (lf 12953329821)) (node (lf 118211393151111) (lf 1135030263480287284) (lf 118211393151111) (lf 118211393151111)) (node (lf 13282160193960349040680) (lf 1004421475568648234) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3227941) (lf 945837292856688660) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9731907719) (lf 3227993) (lf 909824988512075826) (lf 9731907719)) (node (lf 12886327440) (lf 1008911879311458320) (lf 12886327440) (lf 12886327440)) (node (lf 981902380672499858) (lf 9150548943038434689100) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 68727597867061) (lf 1004418178912763974) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14161436819) (lf 3408255) (lf 9003002010946742485066) (lf 14161436819)) (node (lf 2039989) (lf 1080962874132037672) (lf 2039989) (lf 2039989)) (node (lf 138003542139083) (lf 1004384089891045384) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980598971) (lf 134155384815724) (lf 16980598971) (lf 16980598971))) (node (node (lf 10478020867438799962132) (lf 15032934444) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1564735) (lf 16912449580) (lf 1564735) (lf 1564735)) (node (lf 1876163) (lf 105013293449236) (lf 1876163) (lf 1876163)) (node (lf 17249050865) (lf 8560262102494514708488) (lf 17249050865) (lf 17249050865))) (node (node (lf 1315106070263595012) (lf 1080971125838446656) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 120410416455883) (lf 112163071557696) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040943819) (lf 882803389875388466) (lf 16040943819) (lf 16040943819)) (node (lf 3277107) (lf 765703203366191142) (lf 3277107) (lf 3277107)))))) (node (node (node (node (node (lf 155653) (lf 3408183) (lf 8117414160427787976742) (lf 155653)) (node (lf 30239321546759) (lf 13826023502) (lf 30239321546759) (lf 30239321546759)) (node (lf 120410416439435) (lf 131954281152576) (lf 120410416439435) (lf 120410416439435)) (node (lf 1126030764498567338) (lf 945860937054306354) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 5033517067) (lf 3440987) (lf 9003056040948131495986) (lf 5033517067)) (node (lf 16107700368) (lf 119856431841296) (lf 16107700368) (lf 16107700368)) (node (lf 48933972369477) (lf 1135030265090900044) (lf 48933972369477) (lf 48933972369477)) (node (lf 112434528969722038816768052) (lf 108858899685446) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10182836931262867980292) (lf 864780748316999696) (lf 9002984000946279481426) (lf 10182836931262867980292)) (node (lf 32439015923739) (lf 102260219002920) (lf 32439015923739) (lf 32439015923739)) (node (lf 138003407790235) (lf 860285394489851912) (lf 138003407790235) (lf 138003407790235)) (node (lf 16846119099) (lf 7305577260705321746440) (lf 16846119099) (lf 16846119099))) (node (node (lf 10478164998020239958036) (lf 138549404860460) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 1581247) (lf 136347495596076) (lf 1581247) (lf 1581247)) (node (lf 1892515) (lf 1098959680724262932) (lf 1892515) (lf 1892515)) (node (lf 17249018049) (lf 1044909887589253128) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1335435) (lf 3473729) (lf 8560280133385698639910) (lf 1335435)) (node (lf 57727112241161) (lf 1080976073842098252) (lf 57727112241161) (lf 57727112241161)) (node (lf 59929625468997) (lf 13690896460) (lf 59929625468997) (lf 59929625468997)) (node (lf 16175194347) (lf 1004411581171810364) (lf 16175194347) (lf 16175194347))) (node (node (lf 13758603409) (lf 3424615) (lf 7969939299124273365052) (lf 13758603409)) (node (lf 8929061900174174208146) (lf 1134992876326158364) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 51132995510293) (lf 1135030265225117774) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986667575) (lf 1098989372571549770) (lf 7986667575) (lf 7986667575))) (node (node (lf 1761431) (lf 864780749122306076) (lf 1761431) (lf 1761431)) (node (lf 9224227824150620029082) (lf 113255335444520) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725718491165) (lf 990866691188293640) (lf 68725718491165) (lf 68725718491165)) (node (lf 139105067049149) (lf 747672312182259720) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 270363) (lf 981891933230809140) (lf 270363) (lf 270363)) (node (lf 581699) (lf 864786791604420654) (lf 581699) (lf 581699)) (node (lf 7852564549) (lf 1004421475300212774) (lf 7852564549) (lf 7852564549)) (node (lf 3178761) (lf 7231925398996240449556) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1613957) (lf 3162443) (lf 9002857878166480322602) (lf 1613957)) (node (lf 1053944579064422562) (lf 1135024766928781398) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1071978770998018190) (lf 16107044948) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16175194345) (lf 1098983325056270396) (lf 16175194345) (lf 16175194345))) (node (node (lf 11745222795) (lf 3408241) (lf 7748542345840383574084) (lf 11745222795)) (node (lf 134702859460787) (lf 15033663516) (lf 134702859460787) (lf 134702859460787)) (node (lf 135804116164807) (lf 1008926177660452950) (lf 135804116164807) (lf 135804116164807)) (node (lf 13872496543863466164312) (lf 1098993765584724050) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14563844233) (lf 102265520603176) (lf 14563844233) (lf 14563844233)) (node (lf 68723839311925) (lf 819754091852234796) (lf 68723839311925) (lf 68723839311925)) (node (lf 1135028616763637916) (lf 860285395295158292) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 1007711) (lf 7453331357280361742344) (lf 1007711) (lf 1007711))) (node (node (lf 1826971) (lf 1116992774085738550) (lf 1826971) (lf 1826971)) (node (lf 112163408068740) (lf 131953475846196) (lf 112163408068740) (lf 112163408068740)) (node (lf 15638257863) (lf 882798991828877354) (lf 15638257863) (lf 15638257863)) (node (lf 3293461) (lf 8117450179329202356244) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13355901063) (lf 3342675) (lf 1044928579286925354) (lf 13355901063)) (node (lf 11745452175) (lf 79170474672144) (lf 11745452175) (lf 11745452175)) (node (lf 50033618214931) (lf 138554572243056) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577880275) (lf 1004423676336767044) (lf 16577880275) (lf 16577880275))) (node (node (lf 3422773267) (lf 3539321) (lf 9003056050843736145988) (lf 3422773267)) (node (lf 12282290327) (lf 95660598984744) (lf 12282290327) (lf 12282290327)) (node (lf 16711950553) (lf 105013293342740) (lf 16711950553) (lf 16711950553)) (node (lf 17249018073) (lf 120953527591004) (lf 17249018073) (lf 17249018073))) (node (node (lf 14698127515) (lf 102265520603180) (lf 14698127515) (lf 14698127515)) (node (lf 139100906021045) (lf 105558753935404) (lf 139100906021045) (lf 139100906021045)) (node (lf 1153045214564941984) (lf 945837291984273428) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1958111) (lf 7969885227341442498568) (lf 1958111) (lf 1958111))) (node (node (lf 15100813457) (lf 1080966176089964602) (lf 15100813457) (lf 15100813457)) (node (lf 8486466157489704943750) (lf 15033876534) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136905372803301) (lf 1044928579018416170) (lf 136905372803301) (lf 136905372803301)) (node (lf 3309863) (lf 9002983966861419020308) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 155659) (lf 3522871) (lf 7748515307749944885286) (lf 155659)) (node (lf 10846928735012546469894) (lf 1835171) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 8634058123378647646346) (lf 7896134310629814681664) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 68727060930637) (lf 990896933328093234) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1400971) (lf 3244381) (lf 7969876248729490063420) (lf 1400971)) (node (lf 63225878470707) (lf 138548129792016) (lf 63225878470707) (lf 63225878470707)) (node (lf 64327672045651) (lf 123159127425102) (lf 64327672045651) (lf 64327672045651)) (node (lf 139104664576181) (lf 945866978798223434) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 83418980840616371454885892) (lf 927848735286345744) (lf 9003056058540317540434) (lf 83418980840616371454885892)) (node (lf 103916399648939) (lf 1135012667535654952) (lf 103916399648939) (lf 103916399648939)) (node (lf 9224371956933029609626) (lf 882810539452432392) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 70926889492573) (lf 8117233999950018412552) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 14832345243) (lf 918841538044854318) (lf 14832345243) (lf 14832345243)) (node (lf 1581121) (lf 123159932780588) (lf 1581121) (lf 1581121)) (node (lf 1990851) (lf 1004400584578973734) (lf 1990851) (lf 1990851)) (node (lf 9482761497348356702400) (lf 6936723450620822208532) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 7158066364012550996100) (lf 3178821) (lf 9003056034351061729318) (lf 7158066364012550996100)) (node (lf 25841543503883) (lf 123159128072270) (lf 25841543503883) (lf 25841543503883)) (node (lf 14832738501) (lf 131955086458956) (lf 14832738501) (lf 14832738501)) (node (lf 16040943823) (lf 945859282216828988) (lf 16040943823) (lf 16040943823))) (node (node (lf 112159850840196) (lf 3211625) (lf 8560262131081817030716) (lf 112159850840196)) (node (lf 3557187605) (lf 1134992876326191132) (lf 3557187605) (lf 3557187605)) (node (lf 102762974708232082422267924) (lf 981902372551442516) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16712130743) (lf 972892974609006674) (lf 16712130743) (lf 16712130743))) (node (node (lf 14429642887) (lf 107212853379100) (lf 14429642887) (lf 14429642887)) (node (lf 35738222026805) (lf 136347495596072) (lf 35738222026805) (lf 35738222026805)) (node (lf 139103322218715) (lf 105012488142856) (lf 139103322218715) (lf 139103322218715)) (node (lf 139104664395965) (lf 7305676339897124077576) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 221199) (lf 1135006073083625524) (lf 221199) (lf 221199)) (node (lf 1630403) (lf 819754093865517108) (lf 1630403) (lf 1630403)) (node (lf 15638241477) (lf 1044957720237375526) (lf 15638241477) (lf 15638241477)) (node (lf 3326217) (lf 7231970434992514236436) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1543577607) (lf 3293515) (lf 9002893906963499352106) (lf 1543577607)) (node (lf 4094009387) (lf 1135026963804553306) (lf 4094009387) (lf 4094009387)) (node (lf 7583948817) (lf 15034138710) (lf 7583948817) (lf 7583948817)) (node (lf 7986913395) (lf 891820484734795844) (lf 7986913395) (lf 7986913395))) (node (node (lf 13892968591) (lf 3424627) (lf 9002920942854914785348) (lf 13892968591)) (node (lf 16443154581) (lf 1008918477186629660) (lf 16443154581) (lf 16443154581)) (node (lf 9076798002144061571222) (lf 1080987070233444438) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905775554777) (lf 1004423677678944344) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1777825) (lf 112161125400616) (lf 1777825) (lf 1777825)) (node (lf 33538661785629) (lf 98961684070444) (lf 33538661785629) (lf 33538661785629)) (node (lf 778327) (lf 846758100181942292) (lf 778327) (lf 778327)) (node (lf 2105595) (lf 8560136001704948105224) (lf 2105595) (lf 2105595))) (node (node (lf 1564815) (lf 12483584058) (lf 1564815) (lf 1564815)) (node (lf 1630279) (lf 1008918478797242420) (lf 1630279) (lf 1630279)) (node (lf 16577781959) (lf 909832139498405930) (lf 16577781959) (lf 16577781959)) (node (lf 3490077) (lf 8560181044298291658772) (lf 3490077) (lf 3490077)))) (node (node (node (lf 22541129293831) (lf 3539285) (lf 8560136024794692288562) (lf 22541129293831)) (node (lf 16040452239) (lf 98965710602256) (lf 16040452239) (lf 16040452239)) (node (lf 102158438002440724053245970) (lf 8855365009061525962828) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16309182643) (lf 107759388057668) (lf 16309182643) (lf 16309182643))) (node (node (lf 10403094675) (lf 3391869) (lf 990900776921169990) (lf 10403094675)) (node (lf 1499317) (lf 113254932512808) (lf 1499317) (lf 1499317)) (node (lf 51133398212635) (lf 122608834625599) (lf 51133398212635) (lf 51133398212635)) (node (lf 8389615731) (lf 1099000919389798492) (lf 8389615731) (lf 8389615731))) (node (node (lf 14698111115) (lf 1335340) (lf 14698111115) (lf 14698111115)) (node (lf 139101174472861) (lf 13825065004) (lf 139101174472861) (lf 139101174472861)) (node (lf 876647) (lf 1004421474092253204) (lf 876647) (lf 876647)) (node (lf 8658067577) (lf 7969903241739952013320) (lf 8658067577) (lf 8658067577))) (node (node (lf 1466531) (lf 918841539252813888) (lf 1466531) (lf 1466531)) (node (lf 50033081278475) (lf 15033909306) (lf 50033081278475) (lf 50033081278475)) (node (lf 136355080093924) (lf 122606955888682) (lf 136355080093924) (lf 136355080093924)) (node (lf 3391789) (lf 1098959680724369428) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1204357) (lf 3473723) (lf 9002893904764476096550) (lf 1204357)) (node (lf 127005875364007) (lf 16644595832) (lf 127005875364007) (lf 127005875364007)) (node (lf 6241755211) (lf 1135012667535818816) (lf 6241755211) (lf 6241755211)) (node (lf 110016824881924623630630988) (lf 105015306715186) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 11476885643) (lf 3318163) (lf 9002893916859104002108) (lf 11476885643)) (node (lf 11289920815357093109778) (lf 1134986279256752144) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 64327135158293) (lf 1008923978100293710) (lf 64327135158293) (lf 64327135158293)) (node (lf 1135043461982863588) (lf 1004421477716131914) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10537312389) (lf 1080971122617221136) (lf 1098997064119713880) (lf 10537312389)) (node (lf 138001394393259) (lf 14362001448) (lf 138001394393259) (lf 138001394393259)) (node (lf 68725718605909) (lf 1004411577682149384) (lf 68725718605909) (lf 68725718605909)) (node (lf 68726792364093) (lf 6272640657369000624136) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12684894365) (lf 819754099167117364) (lf 12684894365) (lf 12684894365)) (node (lf 11806492703664705601568) (lf 136354475212844) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1876069) (lf 882796792805621798) (lf 1876069) (lf 1876069)) (node (lf 3219847) (lf 747678909252026388) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630585349) (lf 3293509) (lf 9002812842170206535722) (lf 4630585349)) (node (lf 32438747488267) (lf 119859854393428) (lf 32438747488267) (lf 32438747488267)) (node (lf 7449731143) (lf 117661569302606) (lf 7449731143) (lf 7449731143)) (node (lf 16040714415) (lf 1004421476776607804) (lf 16040714415) (lf 16040714415))) (node (node (lf 3154255887) (lf 3342697) (lf 990895279363031100) (lf 3154255887)) (node (lf 7852236853) (lf 1008908581581832220) (lf 7852236853) (lf 7852236853)) (node (lf 65426915254343) (lf 1135024762163740756) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577781943) (lf 1004423677276291154) (lf 16577781943) (lf 16577781943))) (node (node (lf 14563860629) (lf 1080953531236483100) (lf 14563860629) (lf 14563860629)) (node (lf 33539064504365) (lf 123159932780584) (lf 33539064504365) (lf 33539064504365)) (node (lf 139103053766813) (lf 1098953083654496264) (lf 139103053766813) (lf 139103053766813)) (node (lf 1153060609606779068) (lf 765686710691774472) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 86441664369572614215221262) (lf 918841538581725238) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 55531042086981) (lf 864790090139303988) (lf 55531042086981) (lf 55531042086981)) (node (lf 7449944167) (lf 1098983323579875366) (lf 7449944167) (lf 7449944167)) (node (lf 3375377) (lf 7969840197942238478356) (lf 3375377) (lf 3375377)))) (node (node (node (lf 79187223900077411688054791) (lf 3244369) (lf 8560199070791429079082) (lf 79187223900077411688054791)) (node (lf 1351139265865949226) (lf 138553499082876) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 1513271052682756112) (lf 15034171482) (lf 1513271052682756112) (lf 1513271052682756112)) (node (lf 7986896947) (lf 945863686705791044) (lf 7986896947) (lf 7986896947))) (node (node (lf 9731956873) (lf 3277173) (lf 9002956971651933814852) (lf 9731956873)) (node (lf 30239992635415) (lf 1008919576698273820) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526426882133) (lf 9298239994716249522262) (lf 66526426882133) (lf 66526426882133)) (node (lf 16712130777) (lf 118754504335448) (lf 16712130777) (lf 16712130777))) (node (node (lf 3959660571) (lf 119857706909736) (lf 3959660571) (lf 3959660571)) (node (lf 95507501207548606221221916) (lf 100061195714604) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1827031) (lf 1004410478975811604) (lf 1827031) (lf 1827031)) (node (lf 2105535) (lf 7453367386077380771848) (lf 2105535) (lf 2105535))) (node (node (lf 4362346513) (lf 927843788759089210) (lf 4362346513) (lf 4362346513)) (node (lf 12027736550504384708614) (lf 123157382594612) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 66528037642281) (lf 945849386612178986) (lf 66528037642281) (lf 66528037642281)) (node (lf 3490079) (lf 7969939277134040809492) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1188972292462395396) (lf 3490135) (lf 9002893911361545863218) (lf 1188972292462395396)) (node (lf 16174817455) (lf 819734302656217104) (lf 16174817455) (lf 16174817455)) (node (lf 120410953375891) (lf 981896874993287244) (lf 120410953375891) (lf 120410953375891)) (node (lf 66528306159669) (lf 1099000917779185732) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 14161207443) (lf 3539325) (lf 8117513259410799607882) (lf 14161207443)) (node (lf 2039991) (lf 12080021544) (lf 2039991) (lf 2039991)) (node (lf 121510733439179) (lf 12818677855) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599027) (lf 1099005867393450088) (lf 16980599027) (lf 16980599027))) (node (node (lf 33537051025429) (lf 13086916652) (lf 33537051025429) (lf 33537051025429)) (node (lf 9298023808194401697948) (lf 1835052) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1892581) (lf 1044940126843371540) (lf 1892581) (lf 1892581)) (node (lf 8658034753) (lf 9002920909869565952008) (lf 8658034753) (lf 8658034753))) (node (node (lf 1315106070263595048) (lf 123158390112320) (lf 1315106070263595048) (lf 1315106070263595048)) (node (lf 99740291179273090748661770) (lf 8043744288718243676218) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315742795) (lf 860290894866645042) (lf 7315742795) (lf 7315742795)) (node (lf 3440943) (lf 7305676356389798494246) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 909818391442309158) (lf 1204359)) (node (lf 1035927981061849222) (lf 963882483530252364) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 59929625469003) (lf 1008926176184057920) (lf 59929625469003) (lf 59929625469003)) (node (lf 1957999) (lf 1099000916571226162) (lf 1957999) (lf 1957999))) (node (node (lf 13758505099) (lf 3228003) (lf 891816087560699964) (lf 13758505099)) (node (lf 133603213631667) (lf 1117015862554853392) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327403610181) (lf 8855419053356566134862) (lf 64327403610181) (lf 64327403610181)) (node (lf 1135041812513980596) (lf 1044957722653294666) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 5838921751) (lf 85766403620892) (lf 5838921751) (lf 5838921751)) (node (lf 138001260109979) (lf 16643981352) (lf 138001260109979) (lf 138001260109979)) (node (lf 68725718605853) (lf 945830694914506760) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672121417788) (lf 7453232278088559411208) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14832345237) (lf 13087703092) (lf 14832345237) (lf 14832345237)) (node (lf 1581217) (lf 98967723868206) (lf 1581217) (lf 1581217)) (node (lf 860261) (lf 1004413778718703654) (lf 860261) (lf 860261)) (node (lf 3318163) (lf 7969759133148945661972) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1122437) (lf 3227975) (lf 7969840210036866383914) (lf 1122437)) (node (lf 10994736874783114616842) (lf 136352529055828) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 131405532684431) (lf 136353267253326) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584211053) (lf 1044938474623066172) (lf 7584211053) (lf 7584211053))) (node (node (lf 9731956875) (lf 3260781) (lf 1098981670956924988) (lf 9731956875)) (node (lf 12685058227) (lf 112160655638556) (lf 12685058227) (lf 12685058227)) (node (lf 135804250415315) (lf 131956428636244) (lf 135804250415315) (lf 135804250415315)) (node (lf 66528306077785) (lf 115455969452114) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10805747849) (lf 98966985670696) (lf 10805747849) (lf 10805747849)) (node (lf 68723570860077) (lf 837765192095219756) (lf 68723570860077) (lf 68723570860077)) (node (lf 139103053652125) (lf 1004393986301149204) (lf 139103053652125) (lf 139103053652125)) (node (lf 1056887) (lf 801715507710803976) (lf 1056887) (lf 1056887))) (node (node (lf 1826977) (lf 981884785264377910) (lf 1826977) (lf 1826977)) (node (lf 11953940561512599404548) (lf 12080283700) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 6912794663) (lf 1004400584847409194) (lf 6912794663) (lf 6912794663)) (node (lf 3490067) (lf 9002857866071852417044) (lf 3490067) (lf 3490067)))) (node (node (node (lf 13355786375) (lf 3162451) (lf 9002983978956046925866) (lf 13355786375)) (node (lf 11142112669538808283150) (lf 85771570872336) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1728595) (lf 16107962480) (lf 1728595) (lf 1728595)) (node (lf 16577896691) (lf 972885278027612228) (lf 16577896691) (lf 16577896691))) (node (node (lf 1319057) (lf 3408249) (lf 9002983993249698086980) (lf 1319057)) (node (lf 11437512784544503480342) (lf 1008923974744850460) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 189124053770324) (lf 1135030266030424154) (lf 189124053770324) (lf 189124053770324)) (node (lf 16712114409) (lf 1099000919121363032) (lf 16712114409) (lf 16712114409))) (node (node (lf 6107389979) (lf 138549404860456) (lf 6107389979) (lf 6107389979)) (node (lf 106115557187765) (lf 12482723884) (lf 106115557187765) (lf 106115557187765)) (node (lf 141302345474209) (lf 909832138022010900) (lf 141302345474209) (lf 141302345474209)) (node (lf 2056383) (lf 8560172030501967134728) (lf 2056383) (lf 2056383))) (node (node (lf 15100813469) (lf 963877535123947578) (lf 15100813469) (lf 15100813469)) (node (lf 1035945575865442498) (lf 837769591886659638) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 13282196222757368004648) (lf 990896932791222314) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3260709) (lf 9002956945263654748180) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9731907717) (lf 3277145) (lf 9002920932959310135346) (lf 9731907717)) (node (lf 16107700398) (lf 112159850332176) (lf 16107700398) (lf 16107700398)) (node (lf 1089988771729391762) (lf 9298122895628379537484) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 66528305913909) (lf 1004421477447696454) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 7748434236364146507923) (lf 3441023) (lf 1044946171472969802) (lf 7748434236364146507923)) (node (lf 2040001) (lf 1135006070465789992) (lf 2040001) (lf 2040001)) (node (lf 121510733373595) (lf 860278797419986952) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846315739) (lf 6272559592575707807752) (lf 16846315739) (lf 16846315739))) (node (node (lf 10478164982626875818004) (lf 15033983020) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 532543) (lf 123158993141804) (lf 532543) (lf 532543)) (node (lf 1876131) (lf 81371108990996) (lf 1876131) (lf 1876131)) (node (lf 17249050849) (lf 9002983960264349253640) (lf 17249050849) (lf 17249050849))) (node (node (lf 1368103) (lf 1135012670153392192) (lf 1368103) (lf 1368103)) (node (lf 129206509478091) (lf 12885590080) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040943787) (lf 1004410480989077554) (lf 16040943787) (lf 16040943787)) (node (lf 3309875) (lf 9002776811174164250662) (lf 3309875) (lf 3309875)))))) (node (node (node (node (node (lf 548869) (lf 3424567) (lf 8560136018197622521894) (lf 548869)) (node (lf 56628540153895) (lf 1597524) (lf 56628540153895) (lf 56628540153895)) (node (lf 8634058124478226456770) (lf 138551351017536) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 68727060930667) (lf 1004418177570586674) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 9814001136677396004875) (lf 3490139) (lf 1098976173398786098) (lf 9814001136677396004875)) (node (lf 1466419) (lf 15033565200) (lf 1466419) (lf 1466419)) (node (lf 64327403610195) (lf 9298239989218691383372) (lf 64327403610195) (lf 64327403610195)) (node (lf 112434676543674628493180980) (lf 122608834936902) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10182981046450943836164) (lf 878307490117713936) (lf 990907373990936658) (lf 10182981046450943836164)) (node (lf 94905178124558541550665770) (lf 123157785034792) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9224371956933029675210) (lf 1004400582565707784) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9298289549712696230074) (lf 7453151213295266594824) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10537361557) (lf 138551552344108) (lf 10537361557) (lf 10537361557)) (node (lf 1564859) (lf 138546787287084) (lf 1564859) (lf 1564859)) (node (lf 1990891) (lf 1099000914557960212) (lf 1990891) (lf 1990891)) (node (lf 17248952545) (lf 9003056017858387312648) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1597579) (lf 3506497) (lf 990883184735125542) (lf 1597579)) (node (lf 7046766601) (lf 1135019269370642508) (lf 7046766601) (lf 7046766601)) (node (lf 121509793849541) (lf 117661435084876) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175194343) (lf 909830485197799484) (lf 16175194343) (lf 16175194343))) (node (node (lf 13758603397) (lf 3506535) (lf 8560235109484052758588) (lf 13758603397)) (node (lf 8929061901273685835922) (lf 864776894657429532) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327672045589) (lf 9150666037728258162766) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130803) (lf 1098989367538212938) (lf 16712130803) (lf 16712130803))) (node (node (lf 12282159251) (lf 864776894858919964) (lf 12282159251) (lf 12282159251)) (node (lf 9224227824150619963546) (lf 123159127375912) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12839492372788973043788) (lf 1004423672310235144) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 141304224719069) (lf 6567806576947399835656) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 270359) (lf 123157383241780) (lf 270359) (lf 270359)) (node (lf 614467) (lf 15033810990) (lf 614467) (lf 614467)) (node (lf 958565) (lf 990896932522786854) (lf 958565) (lf 958565)) (node (lf 3211529) (lf 7969795161945964691476) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221666949) (lf 3195211) (lf 7305793452179133595690) (lf 13221666949)) (node (lf 1053937981793255562) (lf 123159933378650) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8781650092016033906830) (lf 16643981396) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17248952553) (lf 1098981670956818492) (lf 17248952553) (lf 17248952553))) (node (node (lf 13892706443) (lf 3482023) (lf 8117477227315245695044) (lf 13892706443)) (node (lf 134702322573461) (lf 131951865233436) (lf 134702322573461) (lf 134702322573461)) (node (lf 118211661586583) (lf 8855419057754612645974) (lf 118211661586583) (lf 118211661586583)) (node (lf 13872528070710259417176) (lf 1099000918718709842) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 1777813) (lf 105564055535656) (lf 1777813) (lf 1777813)) (node (lf 35738221912093) (lf 837768490630152236) (lf 35738221912093) (lf 35738221912093)) (node (lf 1135030266232406172) (lf 801722103908155412) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 974943) (lf 7748479262460251439112) (lf 974943) (lf 974943))) (node (node (lf 1237135) (lf 1135007172595253302) (lf 1237135) (lf 1237135)) (node (lf 1026932878448541828) (lf 136351522422836) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15638257831) (lf 1004410480452206634) (lf 15638257831) (lf 15638257831)) (node (lf 3326229) (lf 8560172037099036901396) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13356032135) (lf 3375445) (lf 9003056036550084984874) (lf 13356032135)) (node (lf 16040452267) (lf 123154966315024) (lf 16040452267) (lf 16040452267)) (node (lf 63228026183699) (lf 138555109113976) (lf 63228026183699) (lf 63228026183699)) (node (lf 16577880243) (lf 1044942872669577284) (lf 16577880243) (lf 16577880243))) (node (node (lf 5570453523) (lf 3187075) (lf 1098986069003436100) (lf 5570453523)) (node (lf 16577388711) (lf 98959536521256) (lf 16577388711) (lf 16577388711)) (node (lf 136354476007638) (lf 122606687084582) (lf 136354476007638) (lf 136354476007638)) (node (lf 16712016089) (lf 122610311331932) (lf 16712016089) (lf 16712016089))) (node (node (lf 12550627475) (lf 107214866432044) (lf 12550627475) (lf 12550627475)) (node (lf 139100906021021) (lf 123158187737132) (lf 139100906021021) (lf 139100906021021)) (node (lf 1153045214564909216) (lf 1004418175557320724) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 1958079) (lf 8560181037701221892104) (lf 1958079) (lf 1958079))) (node (node (lf 15101075617) (lf 1135009371618508858) (lf 15101075617) (lf 15101075617)) (node (lf 1663051) (lf 105565599039546) (lf 1663051) (lf 1663051)) (node (lf 1117024664621465828) (lf 1044957720505810986) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3326247) (lf 9003001981259928535060) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 9518817189505810874372) (lf 3359035) (lf 7969876236634862157862) (lf 9518817189505810874372)) (node (lf 10847144907794660253702) (lf 1835203) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 8634058124478159274122) (lf 9150512907644345892928) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727060930605) (lf 1004423675128807474) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1663115) (lf 3277149) (lf 8117450201319434911804) (lf 1663115)) (node (lf 11289668611578937106450) (lf 963849490866536464) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 51132995624981) (lf 1080977167783460942) (lf 51132995624981) (lf 51132995624981)) (node (lf 139104933028069) (lf 1004418179181199434) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10182981059645553156100) (lf 107212048072720) (lf 1098993765584830546) (lf 10182981059645553156100)) (node (lf 103916399648923) (lf 13690830888) (lf 103916399648923) (lf 103916399648923)) (node (lf 9224371956382669815962) (lf 882780300131205128) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727329366109) (lf 8559955857719852957704) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 121508719730843) (lf 95663149309998) (lf 121508719730843) (lf 121508719730843)) (node (lf 1441187619047702560) (lf 1117012562409111596) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1990819) (lf 860290894061338662) (lf 1990819) (lf 1990819)) (node (lf 3162371) (lf 7231871355800711905300) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1089541) (lf 3195205) (lf 1098969576329019430) (lf 1089541)) (node (lf 58827026571307) (lf 123159128334414) (lf 58827026571307) (lf 58827026571307)) (node (lf 120960038027460) (lf 136353133035596) (lf 120960038027460) (lf 120960038027460)) (node (lf 16040943791) (lf 1004418178241675324) (lf 16040943791) (lf 16040943791))) (node (node (lf 112160656195722) (lf 3228009) (lf 972880880853516348) (lf 112160656195722)) (node (lf 7852171315) (lf 98966515908636) (lf 7852171315) (lf 7852171315)) (node (lf 102762974726248130400518164) (lf 123159664312404) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16577880279) (lf 1004421478253002834) (lf 16577880279) (lf 16577880279))) (node (node (lf 14429905047) (lf 981891931620196380) (lf 14429905047) (lf 14429905047)) (node (lf 35738222026797) (lf 138546787287080) (lf 35738222026797) (lf 35738222026797)) (node (lf 123709890977949) (lf 74774039224328) (lf 123709890977949) (lf 123709890977949)) (node (lf 1153060609606975708) (lf 7453250292487068925960) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 778267) (lf 1135014320561684532) (lf 778267) (lf 778267)) (node (lf 1663171) (lf 102266661453876) (lf 1663171) (lf 1663171)) (node (lf 16443547845) (lf 105014501408806) (lf 16443547845) (lf 16443547845)) (node (lf 3358987) (lf 7305757411287486660628) (lf 3358987) (lf 3358987)))) (node (node (node (lf 2617319431) (lf 3342667) (lf 7453376411968333201450) (lf 2617319431)) (node (lf 7315234859) (lf 1135026965952036954) (lf 7315234859) (lf 7315234859)) (node (lf 7583932433) (lf 131955757547606) (lf 7583932433) (lf 7583932433)) (node (lf 8255348851) (lf 1004411581708681284) (lf 8255348851) (lf 8255348851))) (node (node (lf 7600842263877932630150) (lf 3539315) (lf 7969939303522319876164) (lf 7600842263877932630150)) (node (lf 134702859460757) (lf 927827290783072284) (lf 134702859460757) (lf 134702859460757)) (node (lf 9076798002144061472918) (lf 1117015867252473942) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712130805) (lf 1044953867785855064) (lf 16712130805) (lf 16712130805))) (node (node (lf 1777801) (lf 113260637044776) (lf 1777801) (lf 1777801)) (node (lf 68723570810925) (lf 123157382332460) (lf 68723570810925) (lf 68723570810925)) (node (lf 778319) (lf 1004406080929234964) (lf 778319) (lf 778319)) (node (lf 2105591) (lf 846751503984590856) (lf 2105591) (lf 2105591))) (node (node (lf 8191210140627507527822) (lf 13087752250) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12027736550504854511682) (lf 8043708256622689763380) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16577781927) (lf 909820589593149482) (lf 16577781927) (lf 16577781927)) (node (lf 3522845) (lf 9002902902068126203924) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9740061023700435124228) (lf 3359063) (lf 846774593728774194) (lf 9740061023700435124228)) (node (lf 131403384971407) (lf 810727103401459728) (lf 131403384971407) (lf 131403384971407)) (node (lf 102158438020455122562727954) (lf 9150512914241415659596) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 9224480056519836713138) (lf 122608700719172) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013707411) (lf 3416479) (lf 9003002008747719229510) (lf 12013707411)) (node (lf 16711606453) (lf 131948911886376) (lf 16711606453) (lf 16711606453)) (node (lf 104576584825608357357961242) (lf 111063492976714) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389615707) (lf 127550597431391) (lf 8389615707) (lf 8389615707))) (node (node (lf 14698373275) (lf 1597484) (lf 14698373275) (lf 14698373275)) (node (lf 139100905971869) (lf 688172) (lf 139100905971869) (lf 139100905971869)) (node (lf 942183) (lf 990896931314827284) (lf 942183) (lf 942183)) (node (lf 8658067569) (lf 8117477194329896861704) (lf 8658067569) (lf 8658067569))) (node (node (lf 3557138473) (lf 927847087293972544) (lf 3557138473) (lf 3557138473)) (node (lf 58829174300683) (lf 138550948364346) (lf 58829174300683) (lf 58829174300683)) (node (lf 136355549880550) (lf 1098983323848310826) (lf 136355549880550) (lf 136355549880550)) (node (lf 3457325) (lf 6567806593440074252326) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1335429) (lf 3506491) (lf 8560181054193896308774) (lf 1335429)) (node (lf 819750800901554310) (lf 16913031292) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7315497035) (lf 8043744292016778559552) (lf 7315497035) (lf 7315497035)) (node (lf 110016824881924623630630956) (lf 97863783407666) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 13624369291) (lf 3514795) (lf 7748524327043827548220) (lf 13624369291)) (node (lf 102816619602099) (lf 9150548910053085855760) (lf 102816619602099) (lf 102816619602099)) (node (lf 51133264076869) (lf 9150548944137946316878) (lf 51133264076869) (lf 51133264076869)) (node (lf 9298276040563618513076) (lf 990902975072010314) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12147990677) (lf 1134996725959720976) (lf 1044956067077619804) (lf 12147990677)) (node (lf 138001394393243) (lf 14630469672) (lf 138001394393243) (lf 138001394393243)) (node (lf 51133398294557) (lf 909801897895477256) (lf 51133398294557) (lf 51133398294557)) (node (lf 114852675792889672658419804) (lf 6936723444023752441864) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14832378013) (lf 878301994975412276) (lf 14832378013) (lf 14832378013)) (node (lf 1441222253865320480) (lf 138553498501164) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 7315726437) (lf 1004410480183771174) (lf 7315726437) (lf 7315726437)) (node (lf 3252619) (lf 9002758786880050085908) (lf 3252619) (lf 3252619)))) (node (node (node (lf 172037) (lf 3342661) (lf 7231970447087142141994) (lf 172037)) (node (lf 58827831894059) (lf 15033720916) (lf 58827831894059) (lf 58827831894059)) (node (lf 131405532717255) (lf 119860592590926) (lf 131405532717255) (lf 131405532717255)) (node (lf 8855513644349823500462) (lf 990895278490615868) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5301739535) (lf 3178861) (lf 9003002003250161090620) (lf 5301739535)) (node (lf 64325524299797) (lf 105563585773596) (lf 64325524299797) (lf 64325524299797)) (node (lf 103367511432038939215151126) (lf 123159932780628) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577650871) (lf 1044950569250971730) (lf 16577650871) (lf 16577650871))) (node (node (lf 1237129) (lf 1134996726765027356) (lf 1237129) (lf 1237129)) (node (lf 33539064504349) (lf 131956428636200) (lf 33539064504349) (lf 33539064504349)) (node (lf 139103322218701) (lf 1099000913752653832) (lf 139103322218701) (lf 139103322218701)) (node (lf 1139548161054572732) (lf 9002776794681489833992) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1319067) (lf 927848737836482614) (lf 1319067) (lf 1319067)) (node (lf 46734412128261) (lf 1008911881727377460) (lf 46734412128261) (lf 46734412128261)) (node (lf 7986815079) (lf 1098969576328912934) (lf 7986815079) (lf 7986815079)) (node (lf 3408145) (lf 8117414150532183326740) (lf 3408145) (lf 3408145)))) (node (node (node (lf 9597689991) (lf 3260753) (lf 909820590465564714) (lf 9597689991)) (node (lf 1433647) (lf 1135039058432458864) (lf 1433647) (lf 1433647)) (node (lf 1513271052682756112) (lf 131956025983066) (lf 1513271052682756112) (lf 1513271052682756112)) (node (lf 8255332403) (lf 945863680263340100) (lf 8255332403) (lf 8255332403))) (node (node (lf 1187983) (lf 3309941) (lf 8117540277710028996676) (lf 1187983)) (node (lf 65424633258023) (lf 9150512887853136592924) (lf 65424633258023) (lf 65424633258023)) (node (lf 1549304248486510676) (lf 9298276023513268551766) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 141303956283609) (lf 122610042896472) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 6107144219) (lf 15033720872) (lf 6107144219) (lf 6107144219)) (node (lf 95509714830349899919687724) (lf 123157516566572) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 1827023) (lf 891817739512496148) (lf 1827023) (lf 1827023)) (node (lf 2056439) (lf 7748515291257270468616) (lf 2056439) (lf 2056439))) (node (node (lf 1319069) (lf 927848738104918074) (lf 1319069) (lf 1319069)) (node (lf 98531217821735768159698950) (lf 1135006070466052148) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13282196226605860044900) (lf 1004418177033715754) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3178789) (lf 8117513229723985657876) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1188972292932182022) (lf 3178841) (lf 8560181060790966075442) (lf 1188972292932182022)) (node (lf 16174669969) (lf 837748701165731856) (lf 16174669969) (lf 16174669969)) (node (lf 133605092909203) (lf 123158993207372) (lf 133605092909203) (lf 133605092909203)) (node (lf 68727329415221) (lf 909835982755938374) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 12013756563) (lf 3359103) (lf 9002956974950468698186) (lf 12013756563)) (node (lf 1581237) (lf 98961684070440) (lf 1581237) (lf 1581237)) (node (lf 138003542139091) (lf 134153237332063) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980599019) (lf 134153237332076) (lf 16980599019) (lf 16980599019))) (node (node (lf 33537319477269) (lf 119857706909740) (lf 33537319477269) (lf 33537319477269)) (node (lf 1135012671898730652) (lf 16107044908) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1925349) (lf 1044916484390510612) (lf 1925349) (lf 1925349)) (node (lf 8657969217) (lf 945830695786921992) (lf 8657969217) (lf 8657969217))) (node (node (lf 1315106069726691332) (lf 1080969474624847936) (lf 1315106069726691332) (lf 1315106069726691332)) (node (lf 99740291233316286277107722) (lf 1008926175781404730) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7315742763) (lf 1004406082942500914) (lf 7315742763) (lf 7315742763)) (node (lf 3457327) (lf 8117333095634495160358) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1335431) (lf 3375425) (lf 9002956955159259398182) (lf 1335431)) (node (lf 8486322024707295297670) (lf 981896882039767116) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6241755205) (lf 1080987068757049408) (lf 6241755205) (lf 6241755205)) (node (lf 7584211023) (lf 882810542942093372) (lf 7584211023) (lf 7584211023))) (node (node (lf 13758603403) (lf 3260771) (lf 8117477222917199183932) (lf 13758603403)) (node (lf 6863008549520194945170) (lf 1135030261064368144) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 48933972254741) (lf 9150566958536455831630) (lf 48933972254741) (lf 48933972254741)) (node (lf 1135043461982748852) (lf 111063493083210) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 1237139) (lf 810737553593761820) (lf 1237139) (lf 1237139)) (node (lf 138001260044443) (lf 16912449576) (lf 138001260044443) (lf 138001260044443)) (node (lf 68725718556749) (lf 1004418174752014344) (lf 68725718556749) (lf 68725718556749)) (node (lf 114852675792886373586534460) (lf 7969741112153366380552) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 121508719730837) (lf 927848737702264884) (lf 121508719730837) (lf 121508719730837)) (node (lf 2105537) (lf 810743596075876398) (lf 2105537) (lf 2105537)) (node (lf 7852630117) (lf 945860936248999974) (lf 7852630117) (lf 7852630117)) (node (lf 3326211) (lf 8560054943508725055508) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10000343173) (lf 3260743) (lf 8117414162626811232298) (lf 10000343173)) (node (lf 10994736881380184383498) (lf 138551552344148) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 1071978770998051014) (lf 14362001492) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7584194665) (lf 1044957721713770556) (lf 7584194665) (lf 7584194665))) (node (node (lf 9731956871) (lf 3342701) (lf 8117459212916736180292) (lf 9731956871)) (node (lf 12148170901) (lf 113260167282716) (lf 12148170901) (lf 12148170901)) (node (lf 119311441748119) (lf 136354475212884) (lf 119311441748119) (lf 119311441748119)) (node (lf 113643749955258445950943320) (lf 122609640243282) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1319061) (lf 107214463729704) (lf 1319061) (lf 1319061)) (node (lf 68723570860061) (lf 11677319212) (lf 68723570860061) (lf 68723570860061)) (node (lf 1135030266232520908) (lf 860280997248581652) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 1056863) (lf 9002812823478508863496) (lf 1056863) (lf 1056863))) (node (node (lf 1269911) (lf 981891933365026870) (lf 1269911) (lf 1269911)) (node (lf 11953940565910645915652) (lf 117659824472116) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 108203214782563847118569510) (lf 860290894329774122) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3178773) (lf 7453367392674450538516) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11208351879) (lf 3195219) (lf 8560280135584721895466) (lf 11208351879)) (node (lf 11142328850567594852366) (lf 1008892088101863440) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 50033618231379) (lf 16644833400) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846332147) (lf 1004421477313478724) (lf 16846332147) (lf 16846332147))) (node (node (lf 1204243) (lf 3424633) (lf 990899677409542212) (lf 1204243)) (node (lf 12282388647) (lf 8855401011470265925660) (lf 12282388647) (lf 12282388647)) (node (lf 136904298930391) (lf 1117024664016584816) (lf 136904298930391) (lf 136904298930391)) (node (lf 16712114393) (lf 1044956072647655516) (lf 16712114393) (lf 16712114393))) (node (node (lf 10537361555) (lf 95662008287276) (lf 10537361555) (lf 10537361555)) (node (lf 106115557187741) (lf 102260219002924) (lf 106115557187741) (lf 106115557187741)) (node (lf 1153045214564942040) (lf 909808494965243924) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 2023663) (lf 882780301003620360) (lf 2023663) (lf 2023663))) (node (node (lf 1319057) (lf 981891933633462330) (lf 1319057) (lf 1319057)) (node (lf 963883583311200390) (lf 864791189650931766) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 13282196226605860044840) (lf 990885382885965866) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3309861) (lf 8117540251321749930004) (lf 3309861) (lf 3309861)))) (node (node (node (lf 79174032212100) (lf 3342681) (lf 9002983983354093436978) (lf 79174032212100)) (node (lf 16107552912) (lf 113259361976336) (lf 16107552912) (lf 16107552912)) (node (lf 1089990970752647314) (lf 1008926176989364300) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 68727329169461) (lf 990900776048754758) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1220629) (lf 3506559) (lf 9003056054142271029322) (lf 1220629)) (node (lf 136352328237236) (lf 12214255656) (lf 136352328237236) (lf 136352328237236)) (node (lf 138003407855819) (lf 1004393985495842824) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846315707) (lf 6567707497755597504520) (lf 16846315707) (lf 16846315707))) (node (node (lf 85837127663781805736280084) (lf 131952334995500) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516155) (lf 123159127375916) (lf 516155) (lf 516155)) (node (lf 1925351) (lf 122605479493652) (lf 1925351) (lf 1925351)) (node (lf 17249050817) (lf 8560280116893024223240) (lf 17249050817) (lf 17249050817))) (node (node (lf 30239724216359) (lf 13691543628) (lf 30239724216359) (lf 30239724216359)) (node (lf 113813212455051) (lf 117660629778496) (lf 113813212455051) (lf 113813212455051)) (node (lf 16846250187) (lf 1004411580500721714) (lf 16846250187) (lf 16846250187)) (node (lf 3326259) (lf 801732000385220646) (lf 3326259) (lf 3326259)))))))
set_option maxRecDepth 524288 in
private def p33763 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa860f682a0854b07b4152424b83d6092a1f2c3ad07c90f861d683e087bb0eb41ee43df875a0f7a205c3af081510361d7840c88ff0ec423f44c98aaa1322265c5550995158e2a88562a25b18a4896450f8aa6143a285c5530a1514262a985088a1b154c2865129875e44a22b0c5510ac1157e2a8855e8acb15442b2500f875a403a917c3b1245d485e0f592168b23164491c516f8aaa45ba8d7c1ed235d457e0f4915ea4cf011c89e502383a2034c0d6817a8437174410d4f939f263e5c811849f202947fe08691ff077d49960719244a4c716ac2f488758b021a5a405c80b112e21d2403c8e1100d49861df883511ad407e07092449f233e4480f525f84ca024412350cf8f8a235a807c0670ba20f92064c1ed0df61bd415340c58192031401643bf87460efa806c5830042470a7eacfd5090e128424e8fc09fab3f5424a84911f853f567ea84a9219d11f61d8847c9f27403480784a91f254036250849d1f1d3e4692f8f910952403292fc49509223e3a92ec49521a1434e254849521a5496e0b680bd039d1f3e41587cea4b30574379845f09dd495e37d83229667135459943c980820f2292ac5550aa2139a929c5c70bd9494631386250b25237e47088dea49f171c2f4524d8ff220b2925cfcb21ba122486a52499fce43842499108a48f1d3c3ab872ea48b0e8c01c810b23fe0efa23ec66d08f9407e7cb901f09264052921cd871d8e124c73a52419f7a42a4249909488fb03ec23e523f8ef646cc9168592a47b0ebc3018592a477010c8b352398b06008410e43cb808a0f2a192c38706491fae40e87eaa46f075c0df81a2a46b03c423f52338ea21cd2918c05b043948be2a9855508f148b62e785cb0ed148ae1d880f108f948a637d8324a3671dec8d95227876211f2912c5b900a21774911c075244322cc3d5c8950f55487e1d685c507c1430e8618433219948760f485c70431486e05a8260864f0e1c1935219870e1bec19352178c06026412452158b361772317c6330c5e164a1ddc3a30775159e3c38566a427166c1df52118ede1c6a907c125099948360db81bf02a1482e042823ea41316841e04835912a20d2903c0e3006e0ae424a9171240b45ac08547c5912a1f12901c6470c8a1da2900c72d0d3147fe41b87c7903a1f1a8fec57f0b021c1a8fdc5770af21c1a897c5d1225d47e6081817e842b1d743ac8757042a0ba40e38270888715440618442a3ef1e2c2b251f58efe1cd28f9c621070602d412f48c591da23bc46243938ee20e4a8f8c3bd0c1a176a8f7c3a3084216841de51ed8b3e00cc8d251eb8b3e1c4430d51e9a2961f5a8f3c7f90f7d479605987790ed1478e1d685570aaa0f928ecc78b23b1478636986e30ed1477e250810aa3bb021411e47f991ce1fe28edd1db0c1e184464251db96fa18345cb51d98aa2079c2b351d78b4e168c87351d581f6120216dc38105b5474e01a83bd00e247463d3882ea39f00d41de421b83d2019c135821aa39b0b7c89751cb811e10228e4c16502c210228e3c555226e00b40af81cea38b207c3f8c8f90fe11f2647787c881671bdc37a8592815f02bc00980b2a38707a410d51c1811e102a897c1e9225d46fe2d586dd0bd146f637c85350e691ce62ab80cd0e7146ee047840ca373077c0a8808f008603b401651b78de6057418451b5870e1c0c8d9c6250ed146c62a983870e0a1da21e3c047078d46be33680fb054546b62ce81f8a35716f402983d4a35307dc03991a78fb21e9e47487a6a34b0ad412981faa347010c0cd8118a343014403a519f8c7e185a8cec77b0e5d466e06880aca33346143ed51978df21cba45dc22703ed1e5e418863f0f2e22ec30c51958f2220b28c9c573116e239c44c51918e1e129c343518f8bea18628c6c03d01b602b28c5c0a9030e06440e75189877a186c8c3c831230b236445d5183832a036405451818e221a1a8bfc5b922fb18fc2ed47e9a2fa1fa23ccc79911aa1a1a422c84522fb239c416517b8036004c03f5179827a04c40e751778b4a00e425483c0a2eb16342bc83cb885a0f2a8b9c49501c604328b8c5a7057207ea8b7c6b7025e13328b6c10d22d71f743e1c8c10f8545a6363880311f2236a8b3c08d015145962a88566a2c7105c8a151618da21b843b4515b875e456a8afc5c705ca018c10e515d8266073a20ec5f5083a186a8adc6030132102a8acc00522a945360468263048d03b607680eb039d1f8e8a687e28e7318d422143c587560f1239bc7370e9a1ce28abc065005944ae0f682c72255450e00380032285455632982928fcf155c22147a18f421f9a420c8951081454e131827ea2a3239c422483987560f2a3c8c7911071453e41c914d91ce22aa89ec3ab2279452e47387e8a29320ec4235147824a073a431c79910c545160038001115b16e41e947958f2a22b23fdc7990ff520ee3ca883aa28717d41fa514187560f2289fc84511ce22da89ec5af0795213607781188f3b1e74426513b91ce1f8a89cc68109b21b1a89bc129025a00b289ac12b024e00b2899c121023e00b2898c6f902ca142a897c067043944b62a983fb08850e561be83948d3f0afc07782a28d331a7c2bc8698a25703bc33182a2a25305840b2840ca24f1d543a68163064944962248c38a247017c03181cea23b011488e51218086046288fc3a3093e0eea88ec4290795) (ReplayFast.packedGroup 6 0x1a9408e82dca5570d4c11592aaa3b716a41df4c839906476c5c953118a3a145c6604c83a3b633843098c82a61f04bc268530d8d421b0a07ac0f901ea073a985c38702c6073a96bc163064d337e123862d25ad2a7666f8a9d089a328a984c635019a1112948c32f04564a42983c81110414c168e2825ea57b0d9c95e51f982c648a22f8c1570a2e47e22f7c5ef0aea17c2981c03d01514c060278210a5ff180412452fd8dde1c7297dc0ef053d4be609784cea5ef049426752f587620ebc28452f382c6068a978c3fb25d94bbe1578308a5db1d343a8850d25d707043f352e9a5260602973c04301514b960e0850ca5c71e543e952e18f2a20ba96fc5ab22814b760ee92a6a5b742c47da84a921194b6602083c4a5af180c3f3527b8df249ea96ac78724ed4b4e2bb85870d354b460eb81a2a59f16ac34d52cda42e10ba965c5370ac94b260ee8539254d4b1e1ca81810f9a209a962c63905054b0e94c83bea4131df490452c1824a13428e3c0a1238d4aa60aa92a8a57f057c0b0802ca5530cfc95452bd82c6486295dc5af0d354ae63a787570e694ade3578768a56b199c3b452b38c46097a958c7950fb11e763ce87baa55f0d2c1c952ad8ebe09c28f9c22923e54aae0aa92a98de20c2a953c7870ac94a962d79140a28f15548a352a3872a1c74950c8a910414a3e08a928ea53f059493d529d808a0f1294dc77d0a6e484a94cc7e1106d4a5e382850ea52b010c05552938f9e23d2948c15d0de60c2a278c15d09e14a3e088802ca51b06e40e38150a517171c944c05b23854a1e0d2830aa50b18ac32452838b8e470a934d26907294a060b2850ca4ff17441f1527d8dde13c293dc3fb0a1949e68cc861aa4ef078c2b2527587f61ce2939c1dd0a721592938c16f0e0a1432937c1d324db1ddc1ca526b8a5e1592934c7b9104d482629d9208a4b703fc0a8525982460bfa925c0c3225948fe2d585eca437023c05848cb9052232a909c1e50ac948260ee8564a3ef06842b251f1826a073a8efc05900fd47760ab86ef08be13ba8e9c39906f1473e3118260a373171c91851b38b5a17142f6519190c620ca8c5c6ef09dd46260f19164a30707748b2405980ae01640e7479b8f361eea8b8c1b5114545363148444a23f18a4324490181f619b415248ff875e46e247ec59723e123ee0f4923e91f3010c8c548f787464622477c3a323a523b67ea924a91d300c48ef48e78b3e4642470c55324b523662a5925891ab00d490946f78dee46ca467c383243523362a891f687270df41c948c787464822460c3a3239d22b62fc91dc912f0e944564895806e45c2443c03d23050fe60f5914c872f0df41cb425f8706097a1eac3a707f10f3e1d283ce87030e941ea42dd87020b72130c38304c109761c1825c87eb0e9c1fa42d987020b62183c37f060d0e461be8390871f0df41c743bd87460ef2415c039223d0ee61d183b887830e8c1e0446d875211b21e8c3a507a10f4e1d283d287af0e941eb4469875211a2238c3a908e111ae1d4846a89e3152c2784829905620a240cc82b10312036415880c836b225c0da40e9912e03a2435c89710d51f3644b87cc903b225c44347b9912e1ee2007c81d001d1f8640e87e08f5b20743d647ff903a1ffa3cdc8950f35224644a889090b3225442c47a3918e1e8a02ac8c700a91fde46387f68fdf231c3f7489d91c2227244dc8e111351ebe47087ae90d32384434487391c221ca454c8ef11d9220e4778882902323bc40847ed91de1fb244fc8f9113d1e7e47c879e910323e4440486f91f221ba407c8f9101d200e47c8802914f230446a488f9182223a43ec8c110f9206e460881a911b2364446485591b22152424c8d9109121e6474887890a723a442947d191ce1f423c7c8e70f1d2176473885c8e9724043a548a591f61d2a451c8ff0e95228647e874a913f23dc3a5465b919e196a44ec8cd0cb516fe45485be913722942df4899914e16fa2b9c89f0ae51f5644e85728fa7226c2b947d1913215ca3dec8a30ae51eee4508572836b1f540da47b38fa606d23d8c7d1036903a63de80e88f5f1eec07440878f62021a3d1c7b3010d1e7e3d7808680ab1e8c02a400f8f3e003a3cdc79b001d1e4e3c9800e8f1f1e3c00751a58b3e4692184c37f06110c2e1bf830a89e7152c27944ef8a9613ba25bc54d096d12e62a684b887e70e9c1f943f7874e0fda1f8c3a707e111be1d4846ea4bf07ac92f5257870e495a1e4c3ab0791159e2a88566a4671d64919523183d248c21e5c3ab0795483e2aa920ea47b07ac91e5229870e48a291ac3b1246947362e891cca41717e490551c9875e47228e5c3af2395475633691d4a3770ebc8dd5177874645da8dbc37f236d47061d791c0a3570e948d55175808a45d21e3c3ab078d48e62d69140a26314d48984271871609c2223c557088d090e0f58242848f07ac123424583d6091288ec3af2239141e2a9850687870eac1e1440f875e103a204c3af0811101e1d784068d3f07b434f44418aae110221fc557087d11162ab844485d30e241744479876211e2194c38706510c8e1c3832286430e1c190421d83d2087210cc1e90431087e0f4821e849307ac124429f83da0a7a151c1ed054512061d8848088f70ec423d421783d2085a1f1c3ad07c513462aa84d0899f155426744cd8aaa1332153c1ed054d)) (q (ReplayFast.packedGroup 6 0x16e42ed5397a2920fd29cac01122814e4e3309226a7231c3c47b4b5b96b607e29c7c58704954e2601a83bf23a201ca9c3c8410f754e1601a9375906e1eb403a47e98fd20ef29aecdc3049a387a9adc4f508f1407e254901ea58b01441139326a34f161c34b4db5a58607e26d7c38707120e2c10b801d054e160410c4dab870e0e24738935d1bf1369e03992c50bb5367e1c3838b0c0602641254d9b80660abc8d64d93882e18621add2b10bb506ee1ad81ba9b1f17e41fa4d898f1e1f5c0fc4cfd8b320ac467e4d39a34e07da67ec65326e9321e61c844b150d2d962e88067043d0d6e1c4838b243906ee5b28da70376108c6d741bb86b634e46da8d930376011c41c835b1a7236d46c981bb24ce2d943ae87670eaa16b46d586491b5e1cbc31f8d8f190d06ee2088daf0b464d6c6c781bb22a222dc6c4861a837736d46c981bb1b5e4d6c0e18b650eba10a42868d9b006633f400184111b4e0d6c69c83f709d6367c91a8579079106ee6d78db51b262d946d381bb055210a46cd8d8f270a36269af824f1b114e162d181fb233210726c7cb651b4e0d6c69c81bb0e1e1c546c7537d803602aa9b9c38b070a09ea6dacb651b4e4e149b94b6583760aa45b293871b2616a401d81fb0fbe20d49be83bc9b1f363c1678db4a6fb4e1c6c9937d06b634e42098d9b0086067490d5387a6fa0d6c69c937f808e0f129bed37d085a364a9bec41126e72d940dd82a91b4716a401d81fb16b71f7c41a83bc960f16e41e7435ba7120d6c6da84a91b262d6c6d7935b0aee129c6d38b65160e4ddc6d587db230a12546cf85a70c7e186420884171b36362e27a91ba96b74e241ad8db50952364c253937c86b74dcc01b81bb05520d6c6d38b5b0fbe1f140828179270d0d6e9c49373006e0d6c0dd82a916ca2c1c3eb87df0ff21f140828da3271e0b2c16086df1b1e362c198834b052a15ac325937f0d294e3e2d78d931b5e2c1c3ef8835006e47ba9c6c4bb271701741f14da3a712368c24f93551b254e269b9803703760aa49028b0796ca00dc0dd82a9160e07ea5adc037160e06ec15481fb16b64e1e1658d8ea70b10946d7538383420e1c1c293798e5a0dda9bac6bd09421a129b3c17326cd4d562d783ca86b70d6c3b38755240f0e2c1c2935486b70d6c5b2d35f1b12093c6d7435b86b62c1e2d18dae86b72c1c01b81bb05520e140fd87df0fba206c9038db50b562d949ba937926fe0d6c6c7836f154d4dfe0dd82a9006e07ec3ed918526fe363c0bc8da7079636bc6c9935b2703108430d537f8e5a36bc6d3935b0a42186a9bac7c526e92d96384937916c94df61e58da6a6f32c1c9038db526f2364c2d5937b808a45029bcc5ab093e124c6d18d9f0db64dbe330869496cb0e145b2520783760aa4583803703f61f7c3e29373240e369c253936ea40f06ec1548b07006e07ec3ef8835240e45dc6c993778b5a0f2a9bad36f26e7038c0708d9f26da362a9b8c0370215481e0dd82a9160e00dc0fd87df0f8a10449038d8b01c24dbc25493651b254dbe01b81bb0552042a903cb0726da481c6cf536d870e0e249b5c0fb0cda0a9a9b4c04110714d9e3848376a6cb16b41e14b079a7206ec1648b071b160afc0dd5363a30a186a9adc5f726b63622583cd8f160e2d6e1298dae960f0e1c1c28b5b26be2c1a9b0c0db04f54d7e1c3838b262d4d7633182a0a6b70e1c1c585f30bea092c04c8d9aa6b30674890480b90164c4a9abc6bd178d4d4e01b916b821645ac0fc52158b724852915c4bb24554d0e25d85c507c52e6632c80e708d906ee5cc8d8b268606ea9a3c1fb0d0a229c3ee4b99870e0e140dd82ad055634e46c78b4583360dc20ddc389071606ec5cc838717522d141158d89262f02341214b078606362257cc4d302a106ee98b8af91b4606ec0a18d3926a62c1c2ce85a7268d4d4e24f84a11b2636d49a6c5af07912c1e0dd81431a724d3401b93170d762c1c08587c511ae4d4c6c593571b6a194c3425357a62e1d9c3aa838b070a1b749aac64904f94d4e1c383890542192c33186851b694d361c3838901be038414f8d8a83772be46d19317160e07240dd8cfd02a24d346d586dd1b6a2ef424e8d9326a316b49a7c04722814d360198385262e1aec583838b0b3a089c8d687df0fb21eac3ca80790bc24b1606892c495f34c5c35d8b0709a6051c373814f09c634e46d58cfd006e1674113922515f21a9408e9313101612e29a4c5ad07914d163309234a62f0e241c282fe960f4d149a18d8b07120e1415682af055634e46da8d8f05fe1b7c0a18cfd26920e1c3aa81bb262e1cb42b18b06a62f0e1c3aa838506ea067c98b8b06a697051c3745343870e0e249a15349844e0abc9a3cdab0dba36d29a2c38707120a246c5934385424bec3318d39057236d29a0c05b042d4cfe1a28392a67b4cf45d98333175d4cf619c834517cd4cee62e9339987211345435337955e2f2419f8baea66b00ec1dc9333a53207da23bc58107c211dc26852b58cd64ad2998c6f10e394cbe3c39212a65b07942b3532b837e143a994c12502a14c9e03a9325a34e07e2991c04f006a01d48e883baa2af073c07a9156a64305bc382850aa63f02f405f802c80fb05840af807b80fa01ec016531d83c64b2e3be92caa63705543788308919b079c46653198d6a0ba298bc1dd0ac54c560f29164a627) (ReplayFast.packedGroup 6 0x684396854509d213d46b180e7041509662d4803b03760e241c281fb03ee0aa411182ff0dba35d205cc24f0b5200ec1d1825904b60a3c15681fb01721f5a147c5a9007606ec1c483851c1a10941e088370fc207dc11182ff0dba384212dc387070a0684396837484b3093c2d4803b055208e60fd93a10fbd082e32c846e810707d40418df51c3e352c01d85a9055a0fac3ef88351c82082c21088c68417082c9af8dbe8417352c2548e45092638ac330849f1c62390401d85a91bea0ab41f587d90f2a1f6c8c287df106a0e8c0dd824f0bee4e0438486df0d2a16ac71d82230b7623f205cc1bb070e0e241c58bad17622e7c146935c810707d405c808303ea37e415581bb070e0e241c5935f1736370a041cd51006e37e41558ceb1cd6168c12983eb0fae1f7c3ee87db22961fe43e2918502ee206c07081bb060617dc041828f047607fc5824177a6be370a041c0e103760dec18185f7047608fc14a835706b20a3c30b825b04b2020c32a86570eee05dc16a9170817300ec2d48b4905520b441f587df0fb620d48c280b91a8a082c11c83550926129424f8e051c1a382433086df09e63a4434a44f38aee362c70a87b31c010d561e084211c2908e601d85a905520fac3ef88351b761e8c6cf83c11c02106c70a420b849a2ea205cc03b0b520aa41f587db230a1f7440d87d70ff2452c3f080b915d2082c12693ae84174ebc181820b047608e42b8800d0529082e18183a31af617dc105823f001a0a3a105c1bb04160b5c16a825904b60c0c672837b0bee08fc3de80830cae0d5430b835706b21ddc0e9917086ab06ec0ff830316020d543b881bb04160b5c12d830324163574672838706f617dc38a870b047e1ef46b788a30106196440e8d6309e613d45b04b01870e0e145804ae9807616a415483eb0fae1fe48a580e10f460934181828f052a15c4574823a960b0aa41c3838516020412574c1bb03fe0e1c57447a3807616a415483eb0fb646143ef88350f464d7c24f84a5092616a46e98ddd1bb2198436f8b050d2a1c246f493810be617d46c58dcc960b16a401d85771b1637a46e687b388360ef23d1c25326be37a21f5c38b070a05d205cc2a90b5200ec1c583851da62ed405c817583f207ec8a4827a8173038415483a303760dec1c4838b070a1f5c3ef87c5106a04341e0817702ea2c141988bdf174a0b54146820b04121f443c785f307d602e46d387a319d21eca582c1bb070e0e241c58b04976b06ec1c3838907162ed2769c1bb070e0e241c5935f1a7e2ed61818b0597ba2e8c0ff8b0496930e1c5a48bb51a8a0aac5d88303275d2ed61c3838505662ec45da832f16992d261c4838516923514254849f1c36382475dc6df05fd3a463848e150bee4e025d4d35f1b752d261558ba9275e124c25484a5093e16a401d8387070a3a4475d82530bea106c0fd87db230a186c5a3833316913aee77b8ebb1da637a433086df2766369a748d3b51b3e369c7528e910aee161c36f869aa76b37bc6e98ddd1bb237343308d8b0dbe4ece2bb869aa7631b7c34c53afa6be34fa5d4c2ab03760e1c1c4838b1735239641488e497370c0c5cd8ba903fe2bca6c5c42b1b154eb614a87ff0f792cf659e81ff15d14eae41b87c7020d4ea62bb85870d291e863d08836a74f20d48bb53a5906e1f1c08553a3882202c29d0c83508420f029cec685219e04320fac1f50b524dce2d18e6a83eb07d49b9536d802a3aae01180ac9b5717dc30c4d29803602b268dc5810af217b2580c34b160107d66d5822f03ea346c01d93a11d5634a425482b91b6934a669480d126da06ec7618d3309264e72755d3a126da34a401d814f27463b6475582b9274a07e29d1c49f16254e869b68d631a52360c24880d10376036c67c939d809e4e2268dc1bb0442346c06d8cf89a530e1c1c4939c9a3706ec1108d290572346a694c0db07120e146998d290dba0b0417f4d1b8376088401d936d229207ec06d93a51a3545269af81bb0442036c8a44dab845e4db414381bb1caa354401b93a126e636ac9d281f904424e8a9d2c49501c648126d5c2871b560b0473853a381b634329d0c2a9057236aa9cfc5f70c360cfc9055181892a19448c0422f870e0e24117535d841608dc3e84da7870e0e2c12241f5870e0e240fa822f857e4bea0fac1f526da0e1c1c4822f1ac6369c248939d1b05369e01d83a30376088c6d38cf9009e4dd446a4da7807606ec2dd8223077e20bc3ca935c845f07d401d81bb044608bc8d687df106a369c25483be9b4f00ec0dd8223235a4db41c383891b4e3b0c9cec66305820a829aed39d0bb5369e3ef883509260efa117c1f500760e8c0dd85bb04464db41c3838907160aa415c829f0542008c32585870cc6092c6f78ec30926369c0fb83bf105a1f4411782331745369e1d187d70fa217dc77b41f5850e0e1c1c481f505524bec6d582b91aa107d69b68e55075206ec2dd8223070e0e241c581f5053e4bec15080231aa2192c2c38037049646b46e187d70fa217dc73541f58376088c6d391ad03ea00dc6a8935f05864d726d3cda71a1a4d861c5838526c14e7631c838b070a036c1404da78fb21e543ef87ab037616ec111838b070a013c0198da6a40f07d48ccd1990c3106ee3b387550376481a9cdc07322c748842ed51499a02093c69651458866458c8a49144a733))) (q (q (ReplayFast.packedGroup 6 0x155c67c840f004611ea67cc2cf1d72161c91742cf9ad2379c5d685530aae472c0478ef1082210ac214840f0bee3b8c734857f0aee161c2d0848b19f20b3c6bc80e300720f0441b88310f8e461408582a9049e0ae430d8ef50dbe1c2434b42cf975a155c2a991cb0852023c207857f19f210ac7718e6909163bc42d085870aee35a46f385f708220514695803523de20c48c282cf0e12093c30d4cf98aaa155c76883dd19f10b3e7788d6f0e2a1c3c71f8ef5059e1a726b7c551198135a62a985571ac70264301840e9abb198c1524d578e5a150a6a8c7090a85352e00d80a89a8b15542a98b9a9a7f08849914d33a19e1a1a686c73505961cba682c6630d3933e62598e8297bb02ec9594bb597ba2ed46bc4bdd828e2e845ee8ed099d31364672c879105d2f7e05d862326092f762428eb8976b12a42498ef517632e8c75c4bad8aa215546264ba98aa215542a98cc4974b4a8438d4ba18aaa154c5d04ba38cc248ba5d0c0f108f52e7e3e3810c97370ec48ea4b61857207e25afc05d07bd2d56382816f064d2d363b886ef25452d26033927e9683038432982b10216479c14a4b05a5c2176a580c0f5244d2ba6180824895cb014c107498f8b8e0b524b5c8110611257e15782b91dfd24762c3824891fb1f14083481b8f021ba43e5c75f0c911ef635e84d68f671be428347a38afe470a385c6030819195e2cb917f256207da32ac2632385185e0a6813b039d13ce29f81650a8d10660b2850e86b3002c03a43558bea18fc6c943058b7201441e942d585be0872146c6fb0e61096e2dd9300847318346224237824a132a11ac6930e6108ce35b930e846300ec0fd420b80860464104c0230161081627a923481730e5447286c2810707d404180b91bf2354401b82ad01c2082c72d8205041208c43eb937303f108c60dd81cd07160e1489d87f9052615bc325865904223954024804f00a63434725803d01b612ec1408479244e0f7c8968eaa841306ec110814f1a1908161028e5b03ea37e41c48385041208cc1188e7084674d7c6e186530b4e06ec1c58e6b049e17dc44a895f0fae1f441038ae4841307d46fc81bb26be370c07082ad006e0cac1c3838503fe08241198e710b4e194c25381f91cc21f5c3ed81a10ff246141bb82950e120c1411a822b046e39ac3c78617123a0a3c4b5423387120e14118c2cb1d7508160fa8df901c20ab41c38239040a0b54329828d1ce20b2c5d8420583ea37e411c935f1b860384156838707162e7c5d182cb051a0812105d35f1b8607d46fc8d5101c20ab41c58355041608e416a8b9f0596081673885a70716263c1c38ba3006e06ec5a0825b046608c410242d584724d7c6e181bb070e07fc12d8e7105960b545d8425b806e169c12d81f884734d7c11c8dc2841735441c383850942126c1058e7086ab35441c383850ca639c41aa849b0417082c73043558ca639c41c3838905962eb41468bb08173020c0fa80b8840b0814103879a84b30b2c0bac6df240102e61c38385017205d46a284a5095238341058e1a82eb02e412c835502ea1294251848b092e35d46c18d63083235a20bac0b904b20d540ba8493093e12a41ac8ee91dbe3ac476484198b56198436d83eb85961a6a1bdc1d30eea4b1a1acc4a9093e124c07082ad04b216a401d83a303761d9c0e6835903f21f5c9c18ec31db2053c699804f0f1e0214752842b09ea362c8e5858708f212ec2224359834206ec1c3838504424de49b08d3282eb06ec6b7938302ea360c1ac822126c233e21acc49d1ad212446b185a9007606ec0fc837b0fae15b42d985bd22a2355c25d83dd07c610c400e847b09d213d46ae808507a90d560dd82230b760d541ac8d6f06f64e0c6c1437b8b5200ec1d18653055e12440fc8d630fae1f442f985f91b1635721acc4a3092e360c6b485a900760b2c36f86990e1235ec12785f7084a23da1aac1bb044616a401d82ad01c212a40fc87df0f8a0d540b9810486ab06ec11185a9007607e43ed9185070e0e141b882cb06a90d5e0e992c686ab0e141c383770e123bdc12785f7233d0a3e0e98777258d09669af8387070a34fc25284a91bba37bc105c1a126f102e69af85a9007606ec05c8dbb1a7e0ab410582231b69082e9af8dbb01c20ab42d4803b1bc6082c6f7865304b6096444a425b870e0e143ef87dd0f8a229c08693670d0d09669af85a900760e2c1c2827b229237a40fc8421274e1f7a105c389070a0b2c36e82fe817316a401d81bb0172082c6a28e1b05724d8468282211b69082e05c825b02ea082c05c817504b2093c77b420b81c216a401d83a303760e1c1c58653041622540fc8239040a081c0ff8ba3046208cc3cd428b83021b1c46f87ca84b705d41ab8259847206ec1c3838b16be2d041458235051d05d615782ad1b0502e62d4803b017205d41aa82a904b635bc20c83c1106e1f8412c8357849e35ea1aac38707160b2c5d88b9f05ab08ac5a64175810a06ec1c581751c2a0ab40708239051e0b2c5cf428f8b5200ec1d181ff0412362211cc38707120e2c5ee8ba104562d520bac5a90076093c20d83c1106e1f840fd82a9055a096c14740b9817216a401d8e011aba0ab474f824f047102e605c8d7b1c2a16a401d838b070a0ab40ba820b81c2481205cc5a90076093c05c8d4504b21f5c3ef885d106a0f0420884251ade) (ReplayFast.packedGroup 6 0x38243b287530ba63a1c324824f16ed38265af863f1d0d38060fd81058fbe1f140824dbb8aaa154c06f80e309023bd2676c19b25cd339e2fc83f91b952ba63fc87d1052a17cc574446388c636642dbc05b097300f4236c0db00fd012e2e985b30b7616e40258ee308c6467c2dd85b900963b8c67685b31b320ab48f384648097089c67685b90b7611b423282ad0b6616ec2dc804b1b32478c00e846d08ca33b415485d30f760aac76c404b8b7616e4236846500963bfc67685690aaa155c2e9900f055a0abc15587bb1bb23894709819b1aae36ec6c98e0100660efc2128837266a1eb412780791b96034491d446d8096134c03581cb037a496c236446f85be0a8c00e82d488db16e42dd85d30f7611b46ec912b05be36642d98ee888db174c2dd85b919da0ad475c404b8b7216ec2e98de31de216e42dd804b1dbe3762232c5550aae3bda025c5b90b76378c0a38e09225a380401a8ce70b6e15a42b7854917463bd424980e3077e20b441b885d0f8e1eb4236846f020e055c113807900ea0744026804b08ca12e2896c5d31de216cc7748ced055216e42dd8edf1bb21b7c2d7869b0cc60ab46ff4edf857233b62dc85bb0ba63b7c6f1814f1dc63bc42dc85bb240a37642d98ee91b3215a42b785550aa600c490587d70fbe1fe43e28ced24aa3bd4896847aa4ab038c24a810aa417089c0fc52058b7216ec76f8da71bc544b600e821c99db0b4c16f8dff01c20a4a673c5550aae33b48078ce69de3051c3dd4edf8b7216ec8968dd90d7a134c3b085d30ea61ba477f8edf0f76050c59682271dc53b7e2dc85bb225a37642698edf0b6603fc0e581bd02a20bb477851e780b60b52896c5b90b7644b45d18ef4a25b44b477f91e70b7616e477185af1dfe15a42e98033044e07e43ef87c50f5601d40059371269e1eea8f3c5b90b7615bc2d985d316be3664918805b05aa0b4c6ff80e705261ff43e29371233f050c3dd512d9c023bfc2b485d3225945c64189149a30a1852896d2650f760b345de4eff8b7216ec77f8dd9174644b477a84851c013bfe2dc85bb0ba6121c2508eff1de944b62dc85bb17463bd424193551b75433e0ce85409dff2e843dd4ef79bfe403c6c64ef58aaa155c6d0900f1cf53bc65af92311b313ba62aa855707b93b8e2aa85571a2a403c67f4edf8ce216e42dd87530ec2174c37493571bc53ae63dd80ef0ce21d4c3b082a91db2366471282df07323ae276cc5550aae403c8d18d909da7089c6cd4ed197423682764d13b0f493aee111822719fd36d601d8db49d734d2c17f4eb1811a091a708c19b1c213a463d688429cc3104c74c4def809e4c9a3ddc7bb1afd1f5616f82a08f770b3c2ce85530aae39846f78d870f7635846b491cb1d3a350c208842b1aaa093c6b9803b27211eee6f782cf0b3a39847048d871d220e9c3ea91850fa61e5420b863f0bae18543dd870f1aaa374c6b94def9cc237ba755c5530aae023c2074e618bea17dc6b08d691a8537be6f78e609d4b0e64131827a9bdf0b3c3b287530aa637bc6aa93551ae63a746b084eb0c9218fc62b4e9d8aa6155c21491ca9bdf16742a98557007637bc6b08d692396350c208824f0f2f1e5c1de4def8b3a38241d4803b08360ef441687d10cb235244189185105e1e5431f83550bb6093c6a18223044e34f46f78cfa8f771f543dd9185106a185433c83b89d2315542a986510ca6359c5cd8d489d0710cc61d4cb3890e32ca738cea309d63afa734c0e70cb24eb2730cba31acd396e28e8cb69c2715542ab85bb0b72384a72ad1870779392e2198bb09c8b165c113917c9aa305cc6a84e3f8b76013c112820e9177167445d4e3b8b3a07da718c59b077938ae2aa855700a2013c709ce87201e36ca6abc19f0aa2154c6ab4e1187320b241bc4e0d87320a12233c78f08ce1f42704c5550aae16ec2dc8d3d201e356a702c433191538062aa85570b7616e46facd97201e393a6f7c05b05be098c10b4de7974239626f1c5550aae36948078e7c9bbb089c8d04dd98aaa155c6dc900f1d1536ee2aa85570b7616e46c4cda9201e3a026bcc5510aa6145c63f42c78cc603bc16382a49a6744ac70c42318b5208c2695c8df11412ed621591ca9763014c2de83d295a7194469991728f63154c2ab843309d62b4a232c8730f61118e02e91e2859f3bc45d88e690b4215542a98bb51b7636241678eb9076247545d18ba108f6384c77a8d7901be0ac492242cf9de22ec473485a1059e3a7420d8bad08ca118c6ec8d2b1bba20b41dc4ddd9de22ec473485a1059e3a7420d85f5074e45441fa84331d0601748f185b30fa137667788bb11cd216841678e9d083617d41d385550aae00d4460882d22a20fd42198e83201e36b4027878e9b132ed41678e9d0aae0fb46194bb597622ed47344bb1976236246e9c75b0ea615442a9842d0a7e15046dfc1a10e6136ee2a98551196d36266c48eb917623bd477882cf1d3a1d6c3a985531dc61cbc24684eb0e1e32ea6c4cba11af20b3c74e85550aa611ec917801d0b0215e48f18e8308662ec477a8ef10eb61d4c2ab83cb1dc61cbc253870f19212ec65d88d891da2369e36f92549b2716bc9a74d898b5e2eb40e581bd09a612cc7418b5f269e05425afc5550aae2d7a3ccc799106535ee2c082a29aeb095c068827a99f30f0494c8230859f15542a982cf1d72)) (q (ReplayFast.packedGroup 6 0xfbc3dd8ba10ff6174c3dd84610286174c3dd859b007613744168837105e21743d687950f622eb46ee8d1f1a0e2e662598b98975b13545d644dd8aa2154c1de83bf0822433c26e47b18b36012c90a85d70c7e1ec226ec485092e3ad2231c5d307de1eec6c682df22550fbe3fd8d8d08c60fbc76c866309ba037c16f8ef185820a8a26ec1750b3600e41df883310fa363492282a91dee137276cc3ef0ff605d42cd8039077e20cc43e8ed9248a05d423082ad1de13b6606f8ed91de93bc65d18e07096613621f7c1750ff6166c0bc83ef1de2382a1f7cd8d08c6016c3fd817502f211842cd8039077e20bc3ca882d2296154c2ab8d450cc63abc071924505520acc71a83ef05be0b5435d821705460a842bf921504ae008c186840f03de376c4568e949def1aec1f74ef581c603847034ef181c20ab49224ed98aaa154c33084809da317d430a446381fe05e423147fb8ff63ae65d18e588ff71fec23081791cbe12cc0ba8e798aaa30fa3fdc1791cbe11842e987bb174239642598bac82f31fec6fa81791cdd39c633186969c1300dc8b681f89c0b066c91d41798ba63bc43fd8df50b3a11840bc917f116a1f846c68037235a0ab436f8e791bf937d63b287530aa2174c6fa81751c0a192431f8cbc9c0b37d42d78ba302ea11842a9855707963a747738ea31ce238126fac5d3179f364c3dd41798ff605e4113814f1a2105e670481791746363474e9355269a1b7c1658df508c2154c2ab82271d72349c68c8d0709d610cc1568bce8f63089c698417981fe1fec5d18461037a07141138eb9029e34446858e9d26aa346469381a302f21ec26fac2cb1bc51fee6fa8e090072166c0ba83bf106e1f846c68ba30dbe3ae490582a9055a1fec7034eb9829e347a704c5d31de137d62e981470f7600e42cd8175077e20dc3e38d8d1c1237d273cc2c10ff5382623080390b3605d41df88370f5a37723fdc75b038a198c16f8e1305460a841cc801d0ff537d60a781470f76038c36f937105520acc1568d0b1a0e378e1cc8e129b4b098c1214d8d8ba6378c6c68ef11b49378e6c68da508c205d46f18d970b3600ec1df88370f5a053c67f8ebb2341378e0ba84610aae3a746ce84331865366e2aa8553245e11ec2bc80152281363623081cb037a174c2698d8d1b2e378c07f8d9b02a1378e2aa85570f762e8474e8da11b3a12cc2198c349b1b118402585d30b3600ec6c687bb1da212cc24283bf105a1e441c08051028633fa6c6c03b0b3611842aa8175077e20cc4538d8d1b4212cc61f4d8d8aaa154c1d891d51746363467e8db89ba74d546e94d9b808205d426987530ec2174c95286e91b36311a6ecc89523d222b26cdcdb90d7a36921f7c75b038a016c16f82d505fe085c2c082a107320fba46ac39905fd1fee10b83ef84c60c9a0bac46111aa0fbc5d18d9b05520acc0ba8e590ff637620bacba3093e12942498eaf1d6a05d47174dd9974600dc2ce8e591a22388c2478227244a399435d92009b370fbc01b859d11aa11846cd8dd9258a34426eccba3006e167424992c51a3d366e1f78ba31b36127c249814f1d5d36ee2248b269b370fbc5d188d51cb21fee244814f1cbd0fbe01b859d11aa11841d2804b0aaa154c2ab8d9b1b2e39d415c84951cb20ec48ea847b245e37f406f8023003a16043258587081e394c1f78d1124620b4c8e182930ff615cc13185f91b8d366e2ce88d501fe11841d2804b0aaa154c2ab84a9248636e41d891d508f648bc70e80df004600742c0864b0b0e0ab42078ea91b360a4c169821c87df16741d2805124161f5c3c8878f0fa20fbc1824d9b8ff615cc2fa8efa91ab23542bc922f0b5e374c6dd48d5879211841e58d9b11aa123c68f859d044e00cc02880750f5a22d48bf8ebe91ab349c2ce822711aa1eb445a917f1dcd36ee6dd8eed092a3ad26ddc4a7091e3b1a6cdc3ab0aaa154c2ab91d5174611ec91780230b0e103c6cd84a71a6e3874754859d044e00cc15684331b7607e26cdceed1a4e3a6470782270866366c6ddc30510821f7a673c4a709363b7246acd2700624682231c1cb037a0542230c5d31b761eec2308ba11de911862e98dbb08c63b8c019859d00960ea42308dd90ca223546cc8ce70fa21f5c9058ed3056a3ae42324ce78be63aac6738e7891ab15542ab900f08c2376432883a90b3a012c6d988d50fa222ac6f148d58be617d47558d9c88c30ea46dd85d30f76010c23092a5175111866dd846108c63b8c113859d009615542ab88d5105e1e546f1900f22fa3a1a6f1c4631dc6089c2ce804b22fa36ca5d4c5550aae37d2230c5d30f7615542ab8ba11dea378c80784611c12393a230c5d30f762e8477a85570aaa16746f1900f1dee0ea42318ee3044e012c1d98e9d1db23a1c73c84eb0bea2ea48be846125c53bde6ec848d09223a046e98e4e9bc7174c3dd8ba11dea3bdc6ec84871bc53bde2e987bb17423bd402192a51b2e38262428de3828e378a6ddc5550aae36ec7048ef5092a124c2478dd91db2403c6cb85af1dbf4e541ef4ed99c9e4d547404e098aaa154c5d1847b245e376400e8581094e12a48f18e8122ea393a6ddcdbb08c63b8c01982270b3a38248b54dbb81c603846dd8ef50cda1192704ce091bc60ae46d38dd89c270b7c17f4e0988c603fc57cc1bd03962be2231cb5f1b32118c2bf83f91b96) (q (ReplayFast.packedGroup 6 0x74ca3254878ece451c27c9292a90b0d941934beb82ae05545f546c58eea1b141cb54838ece1d94a40c0f508f551fe00b80250161507e3ac8751283d502e3af85c92816514aa3ecfd709223f12a3dc433140950b63ac875f285951e63bb8396a8ef16a49f354218eee190a936c7770c86232c936509f974e08ac5f65089a4ae50849144bf997f2107c20a908897f3427c209908e956b2fe4199834b15692fe65fc833115c551d6346862ea8e713848b24819803a05c2402c80524c91d2e1bf86a305121d2c406881928e349944b5c1ab06111b1647286c48423014c108480592d62012a37c68d05a151b62979280a67f19ec3b681d5267e51ae472930ca8d303ec23f54678a5a1cbaa20d44109a1519635186c6a8c70f6c0344d399a7201d2a30c017004a02aa9bec01126f94fbe19c8ab2a5271d643af9292a78b1d9c3b2875f05d2073c9e287670eca03cc9f74c218eea0e525f4cab917d20cfc610545f8c1a4462a2ec5c907c9516e33182a2a8b3030c2204c1f8eea307a363c7750d8d515e05f8068a35300cc8d454558b565052a29c5c907b9514605f812b00d1513e3ba877718c551362d09382a89717ec205471f83a61c7aa24c08b0112073aa23c045015151160088013019d510e07b830f053d510603083e0a87f17f4123543d812a073aa1dc1870161505e008801b0161479e31487670eca1d7c928913723ce505aa1cc53b265d50de00d83e097ef1bbc5fb543587624c8452754338bfa0912a18c68d285f1d643a88730a85b1a3433745f1868617c2a15c4e5265950a64b7896d0b25509e2e085eaa84b03bc9ac542383a60d2c1c988e52825507e29d836f0e6918de2c085870c6d23ee3b387590eca1d7c92888fb03d607b4a0f534b86464d2c192542182d6091a14ec7590ebe0a74a0fd41f05d105fe291817ea83f06fc194541d8bfa3ac2a0dc8eb0e3550662a691dd0dde229644188a4a82f4c7c0e754158b82179a76cc6311db1504e3b686790d85504600c802701612a9e1a88aa6a81f05bc1bb471f8a421dcc33c860d06961c7ca06d2a10729502e26684c9025a0f82a04c3b1075a13224bec97912fa164aa03c01100361b260c680b08d8b1b2439e86c4a80b0ccc37894038cf21c6aa00c0cf039d2cbe33e867b165d4fce26793f309914ffe0488246a7fb319c624867d17914a4e28781bf09a105fe38d929302fd4fee33f8bc6a7f3117426853f780460074067412f825e0ba29fac1e72595047608e84b68fcb1f9457253f3825211fa9f8c1bf05d11e4e3d38792a64b04b410f406fa64a01ba910c05124424e629f7c0f7039d4fb60b7816708fd4fae01d81f8a7cf00ec9f35313806600ec7954ae58b7a2b928b4d16926253b2607b93c49c7f3b2471f53e9910620829f3d33326354f0637393c0a7cb055c97492fc92bf1b9c2f7418592be3c4c1568f3e8307060c0d28184a7c700dc0fb42358eb21d4411a4cf9857212a467c53e180c608729efc2fd0bdd4f7621683c4a7b7022c9de53d9834210ba9ebc42f01594f56636835f22cd4f4e307861118614f46298872ea79f05bc19453cd80ce470a9dcc06327714f2e0279382a79316ec71f87e38fc6176a363c39511ca1b1a9e3c06509860f8a9e2c30f05494f0e3b6867b0d854f0636f85b09a9700446a553bf861a31b29dec18b01514eee20d88c08fcb1f9442091aaa7730b9410e53b78116062c05853b5905a1e441c053b3862609229d7c0ef05454e9e0d080aea443488403953a1804602a29cac6a30d8d4e0e01a9382a723017490f538380e64744460538188564702695cd2b0d8d4de604680ac84170674105537385c203cc15153699d9201ca9b3c03d01594d8602e83e0961b194c0708294960b2c141de4aa1961a0d4c550535d81c245529abc01b048d4d2e04a8246a66b15e42ba82df05aa0074153520782be03f2734c3a91cd146062d1920696032e8c58048f78b4223da8bec59722f90ade15b918088ef007423b51f783ba47da896c0f7225933e62d48cf8a4171674905532781b64c0a8bfc59722fd0d562cb8354a3bb145c8ee531b8b524c9a45dc033117535e62908d7884b7089412d52af867e4c6a935c1dd24d54a7e0e992aea4f714c493d514d8a664a7a898c0c3229936b62a991309b1b36346d6532780760ef2991c373261f0de40b18328a60b166c46052f9808a10a490d4463892a118a971c5a5077d4b8627a840ca58f03b408c52c58d6e4be2959c5ab0db6494a958c5c10b861da2951c66305821a6a32ac5c70ca949fe2d69368a4cb1a8c16d525b8a5e4b7292ac1650a1548c60ee8560a42b1d7c3ac866f24a1481603283dea3cf00740948476a3c717ec20751d58b920f828d0c7670ebe155409684cf22eb01840e7516d85660aac7d3516b83b202fc0e7512d838a070c867d2b505493bfe2ab80c3039d218644688609def153466742bb85120aea76cc62d0b253ae629583fb25e237d62b281b7037214343ac87e69bbb079c3c585629a3f025c27e840c99f300ec67c4c6d811a0922569c7790dd11fee24484a1093e3ae473a44dd882e10cc6364463806e0ae456943ef9d5235a46f941799bea05e423083a50096154c2ab85d30ff6166c1f787bb1742118c26e8ed71d5e382c01d86590f621f4441683bd0822106c5d6d1cb1d291ec62f985f51d563a5226ec4630ba6) (ReplayFast.packedGroup 6 0x53c62f285e30b2553be00b80250159448e891821e9f4b0ae41578fa4a9db17441f053fd96f62d2c33d8b78a5ff1acc2674315862a4bfa9fdc57f0aee17b29a3d2b50541296e9fe93fb177a19ec6234a3d8b4e4d1a4d7ca3d147e296c33e89ae947b4fec51e867b13414fee33c93fa8ccb19a43328768a9d71abc3b4866909a153a698d94e508a1539e2e3821ca9cb2154418465f8cbe19743b454e385961b74900546b83aa1dd4a358396a9c307441a98180a9bf1bec19451cfa3761c0c30183269b5b1bbc28a87168ec70c9407e87050dfe11e205dc0bb239d1d763e48821071d1aa635486a70b251b2e012840c898f030c31487e72262155c0ec80a5098e155c31494df0ef619243bd93650eb9131e3b185cd0d9644a48dd81cf098e36b2365c7570ef615dc32485ed0d9636fc39754df8ef61bdc3b486f923751d763ae8083033a066c39a4ad38d162b4a263c4c700f301941f1407780f2000403b54dd86c64b5aa6dc045247153661ee945329af17343b454d5a562179a596cb2f16590cb699e832c96770454088838b018a073c0b0928e965b2f1c596867f1675534e0f48270977711345dd52ada55a0ba299fd33f163d534629c9230a99f07541ca54cd8af24502196cc07065a2fbaa65c51508be4422082c037020a07e2a64c1d50d8949a60ea926901a5531e1d783ab085d53163308478a987443487254c1a9822d2c5b1834516f55306a608bb306922f22a60c341069e301a99fd33f15e952fe03f805700ba111299fcb15163a298c99f8b08a97b4b240528539119a0a129f2c3e300c21f9a4b5c05d00fd20160e8835327c9069e0d381a510090b6e411881f100e203c4b582daa9771d64a5cc74d0c9152de2e98648a96b17942f180b282f305e4167410f83c61394084c78322c90016087800502112fa62e285ea956b2ad45f454b389524b0a2cfcc6118060d2c56244638b4e118a15bc59f056d521637d9484983f1dcc60f520b8066482a9e6c5d1279947e61b391f888cf0ea42335157875a455a9cfc251273d52c63ac87510b821a4439846338c66317a348c6930d2152be30a8853117152b612790508c6718cc62154ab8b8216b42f5521b8856486aa54c4491459529e80482232171529609b81cea94723b47ea849f090a3f72446c527111a20c228dc51b196d140604b850102e12d6e2d4803b16b5443688684931fd551e685d8223201549862d28039095249843444dbb966e36ec591423581b608d2812cabf158e112455e4f219e42089c11090248b97172c10c48cb919651e27bdc59d00a201ba78fcf7b04463c7aa10d421205608847c25421844e088c79248cb91965082a50cb0915d60d1c55143c189460f026c7c0851b1d3dfe2508f029e433c841118f7ea93f08847c852c3846216a401d92c2a93b038c2499244a9331cc49aa8734a92f104c2108f72a92b16742d185a921c55226209901ca90f172c8e1479b80a602143cd4f5780a223ba784cf571e063c242488f129eaf3d5c25484931ef13d5e7b084951ead520e3d68070a8eb0884a4b54318ca61a1aa16c4212899502e12788f6a80f20b48a883f68413005410452c19e66088c78a52158ca21a1a8f3d1e71e9a088c78b51e78442089c8034845908a0fd28eac22129291a4634885eca343175462f509f8c7e3112686c22700dd18ce26a8c4c846b0bec68680d701ba427c94d80a5046a1d643af87670eca480ca4383650c4e1894051809d0a6210b439685b10c66468497b9483141a0af4a168a0f0b2546863b387650ebe139c23b914701ea05c2319c629075a514c8ea801f003a05c48f34477a582139a11ac23506d70bec2f74235a42a037484f809d014a4a6c06b823506d609f417d82cb06ca1d643a8872f0a6210b42d884770c661d7c15e92f7290650b48d044778ece1d7c2739147024a05c4015802908ee18ba11ad09f253608d4a1891a12939485631a949ca13f502c90a948706de51fca08909f0d2651d284fd40b0eb21d7c3b387652406485431486252382189c06e80d7213e501c569509fa53a4854a0582790c521d643af87670eca480c13b8627290e0dbca0b91c306560d943a8872f0a2252245ba862523825074615909f1ff25262a43ca0f141a521a90ad40b01ba035c9969439265e51fca08852d290e1cb4a3f9411290e1d643af87670eca480c94e941128fe16c42709483057a4852a44cb1d16122a8ca448b02a90f1d643a88731046a51d63469250a8175274a0586352249507e58e8b3396662c4aa03c7670eca3434a0382fb0276139c0e79487031a1502a05c0dd01ae1d44a0f93150aca4a74296949d28fe5044a3a872d09c21394a4185ef28ea0af4a1685b10c5d4686507949e8c6718d431983ad07ba4754a05801f003a4684317943108e60d940b8549f941a18baa4ec2f704f94496615912518b9526e58d8b1108922c3aa03c7670eca4f1c8ea9407039d3fe611382211ff15266a4c82231e3a104c78c54999eba104c7b85497809e01baa4ac04f0b4601be019806ea927412c1269092a15f0934857549180a2013c80c54698cda51a2a47c0371e0552362d181f8a917093c7fc52999e9e42e48498035260a4a6490554758eb21d44398823528e92ace5598ab716c60cec5f34d0d8eb21d446864ab395660d1c1988b5c95672aa41978ab2a9131dd40aa8356a8cb))))) (q (q (q (ReplayFast.packedGroup 6 0x19de2b88676918720dc3f0882d074617dc12787d1046219de33b88f6852312a415c800484bf194c1578290841f15dc3a4854f0a9606cc39f8e8929d239cc32183f307e2230c00480850ada1fc46f5825f07f236c4110820e9a8316546a0803511823a9c8f78e889a8334bc01d91ee8a4f20cc44785271a5e349421084a3047d149e41687910af216542a7854d006a3a9c293849d094612a47658eb31ae248aca878e7e8a4f00d441788531066223c41b87e10b2a153c2938421047e391c22880d10c7246947068e368a4f165401a8ea70a963a24772950b29d2149c06886390e2638347214b07895223220c0c181031123262a58c408303232421081810f6f20b498d418190ba06042488468830323242109151105615e42ca8181028a08141dc87b71065081624e84a304091ede447887d0a9a136411f82059d963ab41028e928f6b04c409e803f0afa15ec2a480ed289200b23cfc25704fd08fe2a58b0683032324210915110563b140358577035e06a40d9803b2a164c6ca7488370c721f848d2823f01a6377c3da824f0f3e06047138ef91b9d08fe6b28e2d112a093c1428ef31ba9060601d931b106e1f848d28833111e1f1c31c914b00d615dc2a581af035206cc06987b50f6e203c3e4823f1a82377c3078eeb1a9a12a42938181000935366a68ef9850a3bce01e93d49dd70ae47754ddfa63620dc3f088951dd508fe01d91a50e8a06bc2fb824f047e4bbc1184d418a96350425488951b16183c2938dde9dd738346a648c980d616543a481a903661cfc01d8ea71d12542ca74864311921ee40694edb8a9e1534024805d07a23a12744c41f1d113a9e2488ea69d8b034476284a309223b6c210950a9db703442ca854f00763a24a8483bc9d13104c7444ec581a21654723841f0842104c01d8e891d4f0efc8c884689d1315dc739cee51d42362c75e44698a96153432884689c8f153c22994e50771381601e91bb0872023c27e81cf01b202aa6f8c19d0342354c15b8e209b6f1944675857d0af6152c2a6847108d2037c07184871aa63974021819d005a02ac09081411dfd34d602d865490c3152c2a68651091a34d443084689a6b152c387848d0a4d33de6fd91cd1b2933a606d896a992702340164be98af215d425d83e3003a489a434c54b0a9a12443288869118d2c1e387852690d346442344189831221a4a838e7290d306241e7c4112539082e42e88768327022404787e68313064c73981891a6a0f3c779820b10a2454477c882b1d4e10a41138b0e9057153c2a585f507e1082e1e7820b1de5115e03987ad10b50f3e2a783cf107e20f443e885508ae114431c85ee879f064c73985ad0a9e15341e7863908a2215c43e845724a617b46db85c523563a2222bc54d0d761b9c26d8eda879f0f3c2f585c51d11062622b885710fa064c73981891b0a15340a78edb09b2126c96c842d1dd512b62a7854d160d11ae020807e88af064c73980410a9e153422884530c7203441058ef30b5a053c2f585ef29562fa409b810f25fe52fc64a420b8a9e54020c9c1891b0a00e42a7820b1db6064c2ca83bd105e214c228863908ae257c77944578a9e06246c2803904163b6c0c985952a060ef2105c1891b0a153424f8ce91055064e0c48d8503263b1401c854f04163bac25283bb105a20bc3c8885308a218e4a7e854d079e3a2425d8c3e841706246c281931d8a33dc2a7854b0a9a082c416882f0f22214c22886391df218fc7798457079e3a2425d8c4d0a56312a1e7c54f0a9a0f3c2d985ea88af152c2a4854d185230ac61384f70ab2137ca6a420b8312361401c9504832700e424983bb2322152c2a680e308d506261058e7303124d4477941899df218fc0c48ea72a1a153c2a58ef90bea0fc4423915110a622dc22b835501a2093c1298df11c0a391a0c4c20b1ce60624213937e8313082c739937f0a9e06241fd819318710ffe2a78c388327153c2a694f309c230d20c4c18929e606242a7854b0a9a064c2708c9283273be41058e7326a23bcc31f81890a9615342709511198d062677c8eeb041639cc02383ab01fe33dc2a7854b0a9206a439f854d198a326c5238cb707fe44dca6684d326a23bcc31f8cd90c5219243a7877b0f12337460e85230e2a0e545708e47104606240c98869039e12b421c93f8a99b011c76d84831d8a533491a55158f0e157aa89cc2d184630aca88c787223d543e02883d0aa1b543ca868ea6aa1f105c77c550d811e54340ce8eeb08463be2a86c20b1ce6011c9d1420b8a9e15342d4950d1a6a082c744805107a21e4441695071181542e2a7950a8417541ca74820b1db6543ca7ed4fd1de5082ea868d35041636dc03383ad03d2153c2a5931b105a454442e80432a2200b4040808f07e63a9aa88c54b0a9a037c0788ec5090a11aaa87d50729d218e44af550daa0e00fc2a7931b105a20bc3c8885308a6034403f854f0a9a012402e83d11d11542e98d9509a9ca114aa83c4211df153a62a794e8aa0b47bc77c5503905e214ca80c45129fb18fc77c420b809e088410580d129fe104420f94fd015d53fe2d49375806a4dd41de54fd833a3baa105c5a90442013ca3a93830552104420f820b1dd553ee32c8292a9f313e423f847b0d5e4bda1fbc5f507ed53de6438c2aa9eb0e2435687688e17026438554ed80ce53b2a79c1e30ac1) (ReplayFast.packedGroup 6 0x21242df8423082e3b2c74993a7011e362c71980ab1d5a1c440b9819d08c635aa424c54f082210a42288e9310a2454441547ff8fea18fc2ba854f253a1044216842908a221443c89151095a20ac68b8e771d2e4e2c43084bb1d191fd62bc85950ffe1fd476a47ff808a1af426d887710fe21f43c887e1116212b474288491afa1ffc1138ed30bba385c2dd869f05be36c2424c0450572482c3ffcce91a5d1fd62a7854b028e35f494e842d1dca129c6218c411d7230ca3dec04527b9136e35e854d09b51e7e2a687bc8b7f153ca8945298f0e192220ec04112d503a62a585330a72315202cc02f0b5a3bbc2ca81890a9e152c0228059082210b42148ee11d361c3c415884b108e45444478853116e14a4229841d02e6034412791671bc9016601780450b5a3bbc2bb81890a9601640b985bf01d23b84387879f0a52020404788891d3645441fb40e98a9606840748e3d0e2232042978c848f3f153c2a5870f0a52222c429919b08a516fe0b98423082e3b8474d8d8b033a068475b8d771c7a1c442314059805e01142d68eef0a9e152c0588081011e3a6c2fa841707aa211c42985bf08a500be2bb81890a9e00bc02c879f082239b420b8e51011e362c9c091bb1cae13f46db886510be21743f0885311a237c43fa84590c2222543f5cd530086486a3f2cd0f23da38823cfc059005e06242bb854f1cda1f943eb8851116e114c22880d10c7221a42158e51105617d442787ff109238840d0879f049e3714636923b06020c346a98dfb1f4a2c323cfc82b109e1fac44a8d53247637143cf88ac90d303443f288d1116e1fd472885f5274e3884424c25323d5181e6f884690156125430347f581a215dc6c58e571be202ba3f2c57722a221744158e51011e362c9c0842b081a395c27e8db68f5f15643244609884617bc0878c2a80b300bc0c48e6d1cc6108c387854f0a960164728842f1056212c423888f10a614a422981730b7f03440574059811e00bc0c48e631cda108c2df8d0f01b600f47318e6d0e1e33ac2be857b0a9615248c6860926064ef44438173033601642948d53005a224c25380370572037c5cf45bf805e06247318e6d0846218472b870f0aee153401985bf0c121ebc1278dc5242e3ac41fc830d04ae36546fd8221055e1f94a468e4d0fbe2fa44488e5d093208fa3d7c08f0aee153c3d7840f17022dfc27f877d0e5d1ebe2a583fb16e51826736854f0a961cdc7108253172e2e0475c8b908b7f06240178e630aee4704736842310c2395c387854d0b7e2fa472e8499047e222c43c84d88c0f010c6a945bf8aee16542a7854d1c9a4c240288eb107a2371441e85f7049e4d8a293c4231cd908160b980048367023c05640878a9e18fc43084511cae214442b8791111e12b411f8e4d094e12646a9922b1cb900be0c485790b2a021c01781b30072081420f84a305160ee4416829107e7217423442058af216547728d7108420814145885110a63b2c3c8882f095a0ee473f849124563aca0d9c5790b2a3a9c0d98291077a47bc16ec41f1dc90a46416882f0f22214c25682051dca3af4742841f09463b5425d847904c3153c2a680eb085e0fec64442058a9e108431f84508367153424e86bd040a0efa075c54d18e500be04381890afa15ec2bb85950a9206cc2488ea708d200bc01a803910be218c41d8833095a0ee42088421082635f47428cf51a5e3a840ce8edb011e4e0401680eb1c09000e41e8791109220b41f98003077906ce0c480870a2215dc0d98421082639ca0d9c5110af216542a7854d04c212b414581b3095245dc417885308a218fc75e8ed51d0a12ec23c8caf0a5631ca145c54d093a1af41dc820599ca135a0d9c5790b2a153c0d983b9105e214c10242618aee16542a7854b107a1e4442a8849105a11441de863f00060fcc73941b38af2153c0d9820588a218fc75e8d7d1daa48ac74241b38af215dc2ca854f0a9621444299151105e4c141de800307e606cc10282611d1a48ac73b42618aee362c0a28d1c841f010c2a480ab011e02240458cef23e1060633e85e081d3152c29a920918fd021e0c4857703023504416852722a2021c6978421105600ec4348d171b163472043c511105e214c4169151227616542a780351d4e083c210845308a2034441691511056165401a8ea70aee021c03693e716b6093c15c80e90367357c6c58d64810f00d441b87e1234a1444419887d0f8e1d1c0d781a90e7e153404384a90572225430792610522136414540878a9a20b43c8854f07a203448a8882b0b2a00d4419887d114e20dc3d687af00ea0884043856f0ca6230c47b80e98cee023c0468dce810f204c2a687910a9e0f443f091a50ff20e8c2ca87490e8e1d140d781b1010e0abc118824f0c120c2c3e8825f0b7e203416e40878fea06cc3a48261102615343c8854f07a21f848d2915110561654753914b07461d140d781b10612226c30380e9001e021c2fb823a8c0f1d243a388e31132181a44dc7490e8e06bc0d881b3049e182404387d10f1e03a444c47af81a2237c2a687910a9e0f442ca80351d4e1f843d683a30e921d1c0d781b100ea088444d86070c121f4432987af001e020433b88f79ab2351c8e68d3a8cef06749734607a34a18e48a8882b0b2a3a9c1d185790462377c33b87d10c0e23dc0a3820491ef1d1c39f854d2271)) (q (ReplayFast.packedGroup 6 0x38846518bd105861b8433792b10b2503ae27080eb09fa13d40438003005e06241e18e671cae12546a991c119d60ebc2718141228e10e423b8a0d041503ae0758c428417170c357859281d713ec001802f0a92156426f83c31cce33ac95885ec810f021c27a8401080613f42bf80eb0312082c2108003005e083c0178c870786077c67580d7228d083e26f83c327f6399a105c54f18d614b426f8c69030331c433c8c6e81d700bc0c4854f0a9a3af41e18e6d0b4a1244234885f10763a9c000803507a234bc9b08e84810f06241058087005e000c77783c31cda0624075854b196e1504254819d1af9021e0c4820b0bf617fc2bf802f010e0f0c0c0420b8a9e152c1fe8c9b09be14dc6458c9f0cf232820c0c639000600bc0c4854b0a9206042ac84df0bce33cc7338769084212f463a84911d6d06062a58c7f0c222e32043c5ff0a9e152c0438cd919360ff429f85410ef636fa043c08701d7137c9fd40878bf617fc001802f0312153c2a5854919e6021c2ac86490ed232e464e84bd07fa3adc1e184911ccd021e2fd854f0a96336464d86490ef60ff429f40038312152c2a485d3000618fc130820b0516021c0c08ceb01d6104420b8e51011e0f2c72b8291041e130422885ff0bf61da42ac8c8708063152228c4c319d615249c091bb087213f40e7855b032e381468783f3844e2c62107ce51011e0f2c72b83f3270246ec21b854d041e32bc66688690c9219e43bd8cd0841f15342ad85590a5e083c3248d53092a32c21f9c54f0a9a15fc2fd83f308060f9464a852f26f90fce2a5854d198a1ebc66343cb897613d4970858708f10a46130863f052206746f88d5311a212541f9429181a2153c148885f10a61162148c469092a1faa075c181010e0a2c1d6820b0312000c130854b0a9a0f24728842b011e0f2c428885b10ae21743f088a701d60a4472b865108d211c424a80df01ce354c9ac8dfb03da0b0c03d87e481d712ec07543cb8c7e153c22843c98c7e211a15bc26327990606043802f0795021e0178087056e021c0c080030312166401783c9109234920c0c0030312166442481890b32000c31f870f030200bc1e4911d1a2d021e00182611cc6062400182610846218472b828b041618fc2a7808708a21604336885b271a37ec3f08ed31a1d0a2e00182610c7e153c14584d71cc6393421184ad1116114226bc0030c7e06242cc802f0a9e0f2415b845110a21e4425688491a250ade20883c28517000c130802f05160f2c726428b800618fc423818904c21664017854f074a16e4256883f107a1e4441d88a710c62154455845108b2175c20880d105160f2c148ce571ca2023c303428b8b320f2c72884f51b1623242f986730fa5082e0c4800304c218fc2a7854d0516082c15b82910846218475686bd0932114444c84d68417153472e8e570d7a121c10584d6856f0a2c001863f005e06242a7884709b63ab47498427078e35ac24a846910be217442988d108b20adc0688e330342011404780aa89b7000c31f8847005e062426d84a1090e35947468427078d136e0c486bd000618fc2cc802f0a9e1e7c43b887b10fa21e442e88551162234c23484510bae10442b783c70d0a0ae46b242919d963acc243889285170624001863f0516153c148845110ae21f426d4291800618fc14588470312098421182911ca2398c27a8d8b0b0e48d44258d5285231044148428b800609840178e5d0516108c1e58eca8517000c1308e5d005e0a2c1e48d208517062400185991091098631f842129d103ae2a5854d085613d463c4003831216640758411118639b41458ed504c2128c25484911dca35f475e88f709763a14256800311123a8247bc0f10a9a11ec2958c4c84c31664736841105163b542a683b9105a1e4442e84ad08d23a1475e84bb11ee09842958cae91ef152c2a68cac8007153c2a5800291870114017914091373b6421f8445011e032c016489990aa21ea449cecb1d661e7c105c20b08d122466b884a11d95223e24c84a71ad5222e42a883c81d703ac148c02f078503ae73681890b3203ac01d8ea681d716640758ea108260a2c76a8c250952051c6be40eb9d7a16644448511083e128c14583b9052203ac2c38473237522261f38ebd1dca39cc27a8587246a2c1c6be487f8a9e152c04285f907a921663be931490971664250803705721e7c43b887f10f21e443f088d3095a07e467e8e4d044633da3ffc77d0abd06062fa882b227e185202cc429253900be017818900b206043ff47f583424be20c0c5950fea060494e4849844e18fc2a7845110b6214c42c87e1117222cc90585e10bb619ec2b68614908f153c20b882b08a208fe4298846830318fc2a78411085a10a4228885110b6215c42c91510fc2223c459882b1d2e089c9058181047d1ffe02c8189005e1fd431f854f0ffe2124208842d08521144428885722a221f4415879f09323a5a424c02f0b5a062402c87ff10921af426987f50a9e06bc39f884b0f0e476499686490abe460c3af87590c5214449d386e90e6232ac56b8c0f0e220d5a425c189005e01643ff88490d7a134c2d688691096317a434c54f0a9a325477b862910cb1e04324484b8f021aac374484980b20624269802f0fea18fc94e854f0a9610b42148c3b18ba315c976855e8fff15dc2d687f50c7e01143ff8d2101b6) (q (ReplayFast.packedGroup 6 0x3a42088a0d262a460ca3040e993fe3ae4506408788b21da43f386af0806164a017c1af0e7e19ca001c0e9010e4624074808729e6021c14580e9005e1df43c391d900061d242a781a90a5614bc0c08c0b1922323c5678c690c1a08e20c0c28b01d214ac017877d0f0e1e0c0c4854f030211cc200860d0c222e02200c54f031203a43c1877d005e1e1c239808723b2000c2008c110e9206a446544018a9e062407487830efa00bc145852b03021e1c239852f010e4764001840088e732a433c8ca688d3105c2108e5088031d242a781a90cf218346078ad704730d2c936402f805e021c14584010e9e502422880e90f0e1e0c2f3823888a316042c283d9108d08e601780e90f0e0a2c75c877d0312000c04384010ea21e0c2288eef189208e4612445188e610fc1ec83c30bce11a2200c0e90516021c0c4854f0a9a100422887510f061e1c3be8c9719ae334c75c8c7b089e183454b81e50886158427a8ebd19663b52228c087231203a2200c0e90516021c01781890a9e153422886090cf210042af91650a5a06e464c84730fcd10060c486090cf21144074828b010e00bc2a7854d0f0e1df464c8eb918fa10042218473909211ca304c54d187d114635d80e90516021c0c4854d0ea2157c98a852b0a5a182422886290cda100635d86790802113c66a484987f620e4023888f112213d442484a1092a3ab2424cd6b090e359241dc169005911ce239849d0932121c73184f51cad11ce72e849109463ab427a8eca88d311a476740e98a9e30e41458087005e06242a4873f10760ec41fe8473141a310c76c8847098a0f6422c859308061ce43f38ba703820734061850d0ed22a1c4248c5d089e30ac074927b18c219e462f87851806167ca67881f0c0a1fc48f948498a921bdc3c08c610cf2317a423ced9087e111420181c725fe164a41fc629284d20ee2a68c4d0516021c3d7883b0ebe20f63ac84372656133241dc125010e1ebc1ec83ad051600bc26687570d5e1fac3f38403141a164a3f5c1c10872143a3d7c4cb0992071c3af84448f3f078c2b346cb8d96164a37ec77d231119ce1a583568517152c0c48087079646243c1877d051511a624e8e66810f11a42a5808718a9181e21f84410ebe136e0e384d0810f1ebc043846909b6181c1d8802f07fa283437e46078a9a10fc25d8c4c89b71e7c3d78469010e00bc1fe84db075a19cc3f386070382294c37c850e8ce71ebc04384690f3e1424001802f0c52318429883c31856509c339479f88d2153462681890f3e19e423484e318bd1f9621f84410eb24b92284c5070a121d6497547d382de4a5a3d7c46907fd1e7e2348c428dfb11cc76c4469821e11a2228c54f0a9a1142339ce9b0826399a336ca8f089e32c2234c4e10a9a11a41e8852d187e19cc0c486790cd919ce2a68c508cdb1534629460998f631f433c8c7288d313842a5854d1896021c23492ed1be911a627081890a9e1534644854f0a9a325c33c84691931181e21f87e709760f640e084590a1d136e949843e88b31bf4380859281d718a43f3408788b2138407580870006062426d8ee10c0e399c20f84a318ed181e017911c89b703ac01783c3005e0ebc22c80eb0c0e021c0c486090a9e31ac2a58c7f144219b425d847508e631dc44d84db0946010c6b8466d98ee12442518eb28c13062404380eb0c0e152c63f8e631cda1c3c64286f90e5e1dec304460781d6181c20f842326ca39b2303c0eb005e0f0c04385268b9b137c293ce6308423b9226fc41f0a4d11661fe854d187e021c0c4854d08b2135e2a6810f18a1116633c81e30aca1df462940eb8a9e1534075845907f6021c26b8c97192a06242348c990cf2322226bc54d0a9e043c64a40eb88b20fec2a780eb09ae137c61e44d78a9e11641fd8c3881d711641fd8087000600bc0c484d709c2153c0758c8c89b712a42538e6289af11642a783fb09c21aec043818909ae329437c919d0bdd135e1fd854f0cf23232234c77d232d11661e884e10a9632dc2a5818908b2336c33e8bd90cf2337404384d300060bdc2348c1c895b030c22244698e8e06a439b832b0d8d116627183d081d73b8425184a71cce4d3c6bb40878312152c2a6808701d611646628537195a332c33c810f199111662a7854d0a560fec64a44519912325c33c8c9881d7021c2a5854d07fa03ac62543fd8a9a3132075c0870a9e153461a808701d613d401783c307fa062427d85590a5a1144314810f282911462a4854d088a07343b486d1187e314c33c8c5088032a6433c8a9687fb000c0c4854d1d6e399c2488c3e81d7021c2a683fd189a13f427d84f5010e000c01781890a92156c2ac83c3080210e421b8451278e4e2c0e78ceb01d600d467144518a9217142e68cf30ed110062a483dd29b2171467943fd810e0f462a5854d18950f2e2a58c5485871d7c21b84d0810f021c148c54b09c23152145cc4118b619e462c420f898610e40e7408789c2021a075c5a51d4e33c2043c189005e000c04380eb041e13d462184911d7a1084615420f89f613d41d7854f0a9214ac29883fb145a323465284a9092219e433f8eb71d7a33c46b28ca317a2082c38886e11c5a4ac4161866f0b2503ae27d84f5010e0ebc001802f0312153c2a480eb084e14ac29883fb1cce33ac72b8e6d145a323465284950e22082c33c867f1aa6) (ReplayFast.packedGroup 6 0x32d466a83c9030105fe00185cd09ea19c43a281af03521cfc2a68609030218342108adf1836395c72e834b091205fa0e6c0e91d7200bc3be87870f0601e40018695078607346238c63185e319c3068181047107360018079005e1df43c180e90e9e1a5475c878b0ce21d140d4873f29e6483c288852f09ea08e455e8bfb18620d2c1ca40e98a963154107854d005e1e1c2a580e9198e1e2c60b81cd00060b0c2d58eef0baa2cc2074c02f0f0e152c62b84e1005e1e2c10780790006152c60082c30b5e07340748c40839b000c338874703521cfc31f81cc858700bc3be820f0d7601e434a8002841f152c1e5810f18b102e60f2856080f300bc00186710cc601e410787830efa1e2c16184d309c21d1c2a581a90e7e15346658c1719920f4405c42c3805e083c3c5877d0f0601e400186630ce21d142a581a90e7e15341618ccb182e3324a798511072a0f462a5854d06560d2c1998adb224e2fd21cac71b25423082161c02f000619843a7920e841f0f2c03cc20f005e1d343a880030cc209841fd807907861732107c20f005e1d343a880030cc20b0c130420f805e1d343a880030cc209841fd807924aa142c0db87830efa1e2c2b084d30786173427087470a9a31cc63e8c7b1596508c60440798a9a083c626802f0ab201e2130c43f0fd61f9a03cc20f005e000c39385110cc21d440d7873f0a9a1e1c3c58eb90a5e01e421f844501860f441308c1b0ce62b7a130c0030ce21d140d4873f0a9a09845658c0906960e54950921084c3000c2a6844f0c1a098454743d1953233542278c7c80f300bc001855d041e19842c087550ea21d342a487eb0fce13f403c81ce84c3060476a8ebd24ce12246be420f805e000c33087510e9a1d3c2a481690fd61f9c27e83fb241e021e39387550ab2021c2a3416989b61112043c1d7041d00be0178087188500be2a68087187e13848c191d924ee1444043854b158231045fe852d005e3122043c26124ee09840b480870a9615342968c4a82d315340b4808718a505a613080870a9a0f4493581691585106646f941282d309848c4800302d21aec34c80870e8e1534269942305ee2ffa200d2e90e350ff62a68c2687a3021c1e842dd8b5e4472148c16f0e0a0c920b4c16904c3021c1fe416989ae021e0b4854b18aa021c0dc947282d3021c0dc947302d107361cb88e50d8105a60b4808704c20a4416e843f08060ebc35981cd0a92000c32f80c3000628342c985ab0c920f666158a87089e317216ec757098a1faa148c1cd038e15243b48291075a0f6421c8a0d08b208e4615429189a213fc21f4261810e07342a4800302d2197c0e381c108220fec75c927b087e0eb41ec826109c61aac3b484cd0e0213dc239842e84c3000c34c8695055216ac32480030b5616bc62f8c5d031239b477785d516b5062600185ab0b5e18fc2008e6682d31d7c04381c7087a000c21d87e5099e18a43ac81c102d23ae48a6927b18ba31845628b750c1e0d4c12c8e4282d31d7c04381c7087a134400186610762133c21d80c309c230ac31482391db229442278910810f06243a48291010e0b0c3f34087810e0a443a4818905ba0f6c25d800308d230ac31494550eb210dc287816902da1f4c28484190c6a0eb4298869904c200b401e82ed05ee09645b28ab509bf479c58c446989c6021a16ec44105870fec615418988220a4400183c3024a06242208445058613d42e6418985ba000c20883c30522062437c8087075a12ec26083db09be10dc234850f02da05a42b9802c89bf137c3f342dd8e922832130c57d0b1e1a520c4c4110e920a4404380030786062413086cd0db60b7426fc54909be1a443b484fb0a4d0b7620283af000610441e18629141a317426f83c90cd909862088003078606243a48291024a098431494550586317427a82dc84c30a440c48087088a1304130474989c2021a130c4df04c21a46675842119e919b677284f5058644dc2b9cebd1cda124c0218d7c84c3000c2a4865f0d2a1da42d584fb1dc2398c1308ee4878716bc1e144738b5e450400b859285230a4404344718b561a52145c63107b211120e4c661241d021e043854b23123152074ce6d1daa127c2428d7d246a3af2043c0e90fce0fec14583c3030203a43f383fb0516021c001842108e1021e22283d90fce100c1fd83af0006152423989ff0b26021c32e81c9099911ce1d7866109ea164c2af8a2088e31f9c1fd844507860f641d7854919d6397432f8087247a07a40f68dc51b2a37ec2fb85a308e2395c26284ff0ed111c62a48ceb0cbe152c2a683a9090619640738e6308e213ec43187690ae61aac2dd869b0d2a1a44733428b800616bc2d5864903020a2c733863f23123172145c0030b5e06042d584210b7e30ac31f855f1d9e13d42428eb6830339b476a8485092e3af427a8ee481d3000c3b38629030211d407485af0b560a2c1fd84f50abe317461582dd87920b7473643c9884218fc733428b88820f6c14540e980060604330875f281218b431880e90b250a2e00185af0b5608e414584011ca20f247334401880220ac74d863f29d110068a887b6851708e400185ab0b5e3a847368ed51dde127c24b931b2a1635f4772882d106e03449ac819d22a21f843da82a9247621fc9058f348473000c2d7818988d23a842098e6c83031d7c41e87ae81d3)))) (q (q (ReplayFast.packedGroup 6 0x136c15682b320e1136e7de82ab1f5513661548b2c89af15dc2c3869c878f10b41e34473a27a0b42234c039274911462aa92b6887b4ad4153443784d2470a201c30f054d0ffe13187a307f10ff63b881570a3a0d5a1e8c5750b021a721e5c219042e15fc9ab4055867201521e4c243012250f21e1c4f708f10e5607394fa8727183c5a643559f4a41d41568fca860f16842cd85a522350b76219817e858716142be85e8857715fc2bb85e684c307aca69417782ee09841c3838503ea020c9af8df91b860c0c5a28e1e82ef07d46fc81771c3e0b24041417784c20c0c0bb426181060aec0dd838707162cf41c3838504c2387c0cd82c906e10aee0418389070e2d441308e1f05920e241c38b5104c2387c1c28b4484c3094c73542398b76176a107c6db247d069e0918389034d073609183890d6e069e3b482e905da0c7489641898bee186a0c0c6db09cd05660c482cf02b2069c73281811d022d7c69388bb0fb6461474e8e9906aa3b9a0c0c18903020b3c0d38e651d3a3a640ac8ee7228a195a0d8c5550aae00ba0d7c5c70bd506260d394db1cc906060ac82cf0312089c01b81811a4d069e0ac85a9035e349c0d38639036223049f38831044246146d48ee71b5618646f081c98be60fe20d3c1b1035e349c0d385a90076056446093e7106e062411087e11b5208c42e391bf1dda0ad471c8e0d01a223ba0d8c5530aae06c20d7c5a9007605642a98557035e06240fb87df106a0ef40d8c411239639820d7c0db0aae16a401d81590aa2154c0d78e991ad2472c6f084111dce0ef44189185267236aa0d7c5572722072474041a78aaa155c02780511b1105660ac81b11a4e069c773823904a638e40e68e99035e399420d85550aae10bc10781ef044236a480782cb1d0210cc5e542398092013c0bc86551b51083e0d78e65039a3a6477385a90362349c9c293ba839b35a40d341b183623b9a0e4c41308664c6c416879122a22ec46d485c700b6470c6c782631bc106c601e81af049e37846b4808d01b64f5a0d7c15903530114952415982b2069e0d38de082ff104c422931a82b33bb40d882b902b206a46b48e99074e05fc2d3808d039206bc707820f0ff22ba414a85b3039a0c046d28da8841f0ae401b85a70fae07e411c820f07f236a211cc5a7057200dc3eb81f90f7e05642bf8577041e36a413192891a4e23a41138ecd059e1b9c929420f8446088416793491a4d06be04682b9006e35a474c83a702fe169c6a2830d1d6a092412185f30afe098c6d481cd0fa21efc3eb917303f205cc11081ae839b15542ab85bd07ba3a020e4ceed03620ae401b81591ad23a6473284a91dce106c46388370f8e4dc20d8ceed035206c41678d731ad20234021819b01624d4421741b19ae635a474c83a702fe169c025808d03363b9c2fa87d1264e22ac7228d26835f4c9c69341a99c72094c77341a7849e3b9a0acc0e301c205620c4c2cf044e088c69381791dda05fc0c08175057228f435e814f1d9906060a18d7282ff194c32881599c1e351475a410788520114055405585121a8c378876d0cf60b6c0bf81811002236c475839305764f0c360871b0e3200dc269849b0b2e14440c48813255e0c2418381ad035606bc0ac815b0bee093c932874b1012203431d85b5034e089c11181070f7e1f0443c84d903521f443c7865b096601520d4c97b1bba249c4fc81dd0acd069e01b81f711fa1f7a0c4c67b0de21db4144817f11d61c6438d85110d46236c36085d32786134c16d818107260aa416986bb100e0b64932822303621d2c30e863b0312377417f4189966e2c2c3c4864883030a240d3417f9006203ca38417d8a2a23620b6c361245105a639e873b08be12dc2778079910621c2017c5c507b9000e03c800309c215342a7802f1869000e017854f0a9630dc03c81e3000601e4017854f0ac214ac6118577005e4e0411c400380f206040b691d9005e000c3a2854f03521cfc2a6816902fa30340bf8ad0830314bc918417f9932322433885230696043c1ca8c9682fb000c32e81c882d301e400181e302d105b63be852d0abd05a68b2856102121c9c34a40e982da20ea043c1d702a101e61ff802f835e1cfc017874d01d205fc03c81690ef61e24601808725da08e42888c2b229a2b142cf8356810f000c03c85ab02d2021c01781cd0c7216bc074874f07f616fc2e684f5241d05a60438079000616ac2d7817f01d231740b483fb18560f240c08c4282d3021c03c817f005e317400185af01d21d343388745035e06a439f92ed047214443938c2b18860624630914d1daa1c5c7368ac511e6127c3e6817c80f3021c017874f039a50240bf80e900f21d44228820f02d228342c984030fce030c1ec4169805e01e40b48002841f00bc074807900064bc439386d90d2907362a6817f189905a63c0877b0d29021e0bf80e9005e1d443a680030e8e153426986d7010e4bc41fd914d0e4e1a6421f8261097632bc56e8ccf19a20bdca118c18810f05fc6158003005e1b5c0bf80e900f215240e6872709e61a5411c84f509ce1d443a7808702d107362e6802f01d24bb416e800282ff01e401780030f061df40bf8559039a17342d78694839b03a40bf84e11d720ff20bfc0e91d7215340e68c27039a03a4017878b0efa1e1c3c180790006153434a85af0b5608e42e6852f02fe) (ReplayFast.packedGroup 6 0x24a2119c3ad076208cc03c81690a3e285433c876d046e0bc44f59405148623c446f930c867f104c93e888111d6108438b417d80f205a428f8a150cf216342bd89530d2a0eac1d7817d21f6438420d911882fb0eb41d8823302d2285433c807908221db42c6857b12a61a541d58545034206749208333067227ac17589a3134a147c37883ab075e0ec422f817d21aa43dc440841b11d61c5a03cca1502d21db4378858d0af6254c34a837f046e0eb41d88a0f067e20241ba8a1b143e19e42a580790466287435094cb08be05f48828885103a156446f885f11461afc512861d296d01e61ba8a1b02d2283c19f8a15046e202450f89b50d4601e44248a1c86eb283c42b833f823624a203cc11d00f205f20f3c5110f6a1eba0b4c953142d046e4a9833f14aa28544a98913067e28fc1ba815502e60c0401580270aa2153422387730eea296440389eb107a204c0f3852b02e2293c38d8385046e00840138169023623222a6c3af07621bac3798a4f0a56141a223ca1506fe254c489833f147e0dd443883ad075e0ec42a78a31088e20f475c899314b2181c2a68a4f0c422294522454f942a254c489833f147e0dd443881550c3e2964409852b149e153c4c98959100d153e2a7837f0c46228c40e887c8c3f153c50a837f12a6244c19f8a3f06ea21c430f88a3103a531c2958a4f10fb236438dc84914890dd61d783b10a22145c527837514a90cfe0b983af07620cfc288883b0a3a148c51a8375a5ea141c0db874d0ac90cfe503858d0af6254c34a86f1142a1db419f86790e3623c446f817306020eac1d88971248225cc1ba838d100e08dc43e83ab0762053c361930d1e124034351949f11f925ce3b6833f0de219e438d88f510520bdc94f89ea92e31bc450a876d067e19e438d88f30f9a03fc0c1496f8c0e28c2489c95312de1bc44898a2692df254c4b7852592e214942908a3e92e3289c2918a1a92df254c50a8913144e286c3b6833f0cf21c6c47588f5101e20a494f8807131a4aac4b8491382e6242a3c9c79300e921164228912927f26244cb81ff127d229645288d892b30cc41ab4747942a0eb41d88746911328a4a2c844f121d217e3b983ad0762222445186a10d46217c50e4953941e009c00c9209129602c208ec45f02391d1e35086a30e8d23de1d683b10d421a8c47b4813a65e204a4a8c4a9033a3f424a5c0270032482494d80a89287441c86f8491223121c61d683b10d4221c2499c35f1135249e1cc8fbc922b0e648f34861875a0ec435086a310c124361b192f28a9b15342a58a4092171044a084907875a0ec44db8233145523fe3e989e890e31a8c43848fd875a0ec44a98233128523de5208233137d08de11b8a0e91d30d2c1fe4237846e281c26a810f142908de2698237141123961a4897491a71dc41c848cb8dde1dc438d48c984f2500211bc3ad076208da462c1c50ed122c62d493ea9137058c19043d5801e213c1ea48798032104443c4899856a0acc7f248938066168c8cc81f68b23224c44d8591113222c42bd858305f617b2458c8b11296230e11090209163089c4a5489992963c7c1d78f6d075a3d942bd85831131226e1768892913317ac41e947a912726744a581ef12dd22462d093ba911f16a40fb48898c42187c4c68447143108462de8210910702142fc940690ff0e34142487d87560ec47ea90dd10f73f94249910490e327241198a4490d3134ca5148578a72531a424c12510e120f61d683af0e95203641e8a54900f201c13989ea900f111c403884910ae203417b8275125221a44cf844d135521a64348959004e006429c80ac90d3215c22381ef10d113be27784da90d321a44b94879804e02b243bc2e7043921c61d683b109c2132a434c44d1301218e1d783b1139e1f4c505480d82e62032430c9c10466290a42fc2331369215e2238027003224344898275122a02a429c84491215212e30793309093201c13a8447119a4cea423c3af07621eca422c44b145d20f6499851d149120ee49985231471201e22389f1120e201c22589ec900f201c40989f490574b240544813a592203601380190151202629787b4900f241c4fd8447089a27c2223c635075a0ebc066844690030eac1d8910321ae124488847eb8f8242d4127903e8f83093412990608f6f10bc51147b582ca4bd23d7c51f0a26293a3d1c33d12e91d2e314843e8e8b1d144d0874983ae045c0d14747937208cc519474592ea07bc4a8473fa60e46da39ec6ef23ba1db433c888128351c060eb930a8daf1da427f850e8d9b539422a46a989c24762084c1e502111a46a2494008caf16a432b46739fca0abc7d3466d8aee469a32ec66108fd196e345868f0b25195e01d9333077d190e96d86431f5a12747de4643893e128484a428d8efe0a3231dcfcb09323f1230dc61b1fc612747f6461b893e12a488a4609848e090c30083248bcf07ac02e83ad007a324a2e6c421082e43222dfcfc7094243922dac0c3017a102a14ac653052915ce2d48db48acf18a4a2e44cd818603aa221c8c50c8501ee31a80cd04c20e2c2ab84432612019c5a484e1228e04948b2809711fe1d3c03d80f9099904be35b812e8ac313d4a34455f8e060ca227dc5ff09f610322aec5e50d51149e04c8603048d143e332847e8a1316042bc85e689e713d423f44ef855e0ad415c8fa289b7)) (q (ReplayFast.packedGroup 6 0x64125811b0b1a15ec34a8a15004e0eb41d783b1004210cc182833f046e19e424884a914623f5ca2c92e6846f00642c6857b0d2a0c1419f83b1046e442219fc02b075e0ec4406883b11fd08de125811b0b1a15ec34a802108660c1411b848b10020eb41d783b109ce181c50243058b1a15ec34a802b0762212410f8a1710c6532c504421f867e2852010c3ad07620084251849121d100861d683b106e90066125811b0b1a15ec34a83ad075e0ec4010821f060a07742b28751087e00642198375a1d6122c87740198032531c50c4305803200841d583af0f6d087e010802b142a19e41ba89e8804328541bf8539004219e452a40218496046c2c6857b0d2a006410f83a1007203fc1d88237220a00847bc813903ae0eb41d890eb08663b0c7638589031a443c0e791ef105a454492f8d8f20b100861d683b121d610cc01083ab221e47bc416879122a20c145d88d8f221a3e4432a9058874316342bd86950762087c0ce8fdc843f087c1bf85390496046c2c6857b0d2a124c1db83a108be0ed21dbc3ad086606747e7437f8032280210fc01900560ebc1d8821e8497006401583af0762092c1bf821f06fe092c00c8a15076e19e4513853914a90ede1bf824b0b1a15ec34a801907560eb41d783b1218643541d0845f076e28643038a1c876f16342bd869507560ec486a824b06fe0ebc1d690c30742117c29c83b5940a0eb41d783b10c0e290a1d0c019143e14e4524437f8496046c2c6857b0d2a00641d583b10f6a0dfc1ba90e121aa13aca638a1e86eb058c4d783630e91092e08d858d0af61a5450a83ab075a0ebc1d8824b06ea0dfc1d08679127250d428b90d1217e117c219896f14890e861d583b121c24354275892f0a4650d21bfc58d0af61a540158a15075627a44ef86790a2a43821bac58d0af61a540158a1507560eb41d783b10fa61f944f489d70cf2430a125c58d0af61a5450a83ab0762092c19f90d4849700ac1d783b102fa08ce2a187d313c505f6015817c823716342bd8695005628541d583af0762046c86290cd0cf212344d7849513d208cc7df87d3149e117c52281171092150a10fc5330fa6274a08dc58d0af61a541d7821f02360ec487b848b049608ca10fc11b075e0ec44d784910952045c7e8411b942a0cfc08d858d0af61a5401583af076243dc24582330a8605f64248a0908be218a08dc02b00f10066015801900f313a4431401980f2046c2c6857b02fa1a545078019082228541d783b10a8a087c1ba837f049643da1bfc3af076212444a8437587560ebc866833f8cf2285a10fc17d00f2046c2c6857b0d2a20f450a83ab0826105c10f867921cd0066208802700324cbc96e80aa82fb046c41e841100560ebc1d8833f02fa278c3e98541257a2114013858904ee091a19fc11b0822009c00c8a0f24124cbc055424b892606747e9423387560ebc1d890c721ea124487d421f949e0fa4518417d82fa14ec485417da5aa046a0b4c6a30d85046e5098411004e00640568169023615ec0158411075a0ebca2c941102fa4a8c8fc411b8822009c00c80b1046e00ac08d816910f2036c2c883ad075e51641d8853b034205f437d873103cf1d3c23b417d8892275a0b4c079142a16342bd83ab075e1a540b486790c1a440420990e682d310440138019075a0ebc2248a3128b202b208dc079142a16342bd817d0d2a079c08d81690c22261a0f3c4110a4a147c0f3893882fb05f437d88470822087c39a877d149205f437d841107560ebc10f87350efa01e428982330c22437c20990f8846716342bd85890b0625f210fc367282105f642380790056277c289817d07560ebc1d890f521a2106c883417d80f200ac42389df0a26117c4ee817d0c22259a0bec3af21f20eb41d783b107d2181c4eb416987560ec44a1411b8cf2517a03cc079147e00ac4ed890b02c60d9c3a2853b1471039e1a3835680f31044013801900f2039c4f582790159039e01589db0e8e28543b680e700f220f4514811b0896243a08dc37d107a28a41d883af0fa628d428c86ef0a9609dc4c88623113e23ac47292fc80f328ec1d683af08922222015c16900f200ac073807902d200ac08d817d142a1db44968809146a146410f823303420eac4ba833d212508ce1d590de843f24b44048a350a321bc420984f1110223ac3d192fc82fb00ac51c40e78c2625d2015c07902d216342bd89530d2a0c0450a802b0042009c2c483a10756160c1d683af076219e428f817d054e0cfc11988070496087c0738a1502d201e428f817d067e08cc4f58807060200ac2c682a7082215ec4a986950a8e0dfc1ba423390c208ca1bfc369033a0b421bac33f00f210444a9854702fa05a450a86790b1a15ec34a8418867f28544a9816900f205f44858809060200ac2c682a70a3e19e42bd86950042009c2c483a10756160c1d683af07620cfc1ba837f100e092c10f841901cf43ec88490e121de420483190290cb2039c1da83b70b7a17e43cd44198042160c10f802b07560ec40d0935924823e4419c893e867f147c33c876d0de20eac1d683af07621a8435188f71376057419f90c30c0e241a1bfc30100561634153851f0cf21db43788237075e0dd44f583692826238c46e886b11521c5c16880ff033a12bc20d90fa86eb147c119c76d046e501420c88f082fb05f408d82331012) (q (ReplayFast.packedGroup 6 0x207c3dc87f1101e2f74948830b035a0694072815b03d6291c4818911145a034c1fd8033009e0f5481d451f84c21624239822b0b1a07ac821853b29dd11ce0aa83fd0f3a11cc4e8851f13b111ce13082d707fa095c0528281259227820aac3fd0f3a162416b826104ae055430e84730c262744052827a88e70ff430e81550b1a07b401281e9002e19648379009216a0674a77918d1f7603447a782ad088e266423990928cb30ff430e81550b1a42d429c89e08c3b05542c6858904c207ac115904304c20b5c12b827b0a7716242c6826104561e7430980db014a187432c894c82ab0ff42c6879d0b120984012801702aa248c11580a901b6187432c891882ab0ff42c6879d0b120b5c13081eb0e3a272c1158155255640fc40b8815101e1f343fb88eb29c214ec48289f70e061baa38ec79d0b12098494f881f0fe2203c955871d049e009400b80a90b120ff42c687488e07005c381471d87fa163413081eb207e2f744ea904307fa1e742c48025002e183c4f280a90e07486c26646eb97ba27ba1fec58d0f3a07b40f5823706421ddc0b187030dd626f41fe89208dd71ed40f681eb06461d341908163046e1e74375851124261c6e3d189308dd707b40f5832102c6162413087030f3a1dc40a983230dd616340f483570e3a24640ff871a8e3b1dc438e88f510520e423dac1ed03d60c840b186068f471474523470385ae07ac3bb89b30b1a16240f4870305ae09840ff89468b1b1e742c482d703da07ac1a483530b1a226c492479d8b120b5c0f681eb13fa1e74197834713ce226c49b479d8f3a245c2c4826103d625743d181ff138e1ddc4f3822b0f5f196406d8f288f4716240f481eb0e051e7613082d71ae91e6ea6789108c3f09842c8c25704f516262c7857d0b161614a144443803e16141f1438382460ba219cc52313b10b5e30f84430b120ce413081e903d60b5c3cd860f0e9216440ff83828f370b5c221826103d207ac4ae89e703fe08ac7f886a584a63fea16bc4430b1209840f481eb05ae25740ff86a50e051c6e1278ff08d4b0984221833904f2162416b895d03fe07ac0f480db05fa1c5c16194210c4309447fc42d783da07ac19186eb126608dc16982610c4207a43b7860f05ae1a941c1c24d1ff50b5e130838303da07a4721900920de07fc16b89551232227c28e88eb25f9110e13085890c4207b40f481eb0e3608dc4998777137a24844a089c712c614741a9876f0c1e402411184428e37162419c82f1138e258c38d860f0e9309840f481eb2012410c06d822b1e9e08844a24589867209e4130895b14ae25fc3a481ff13861ddc4f2833d01b616223bbc1ed03d207ac19183210eae4fc23a4c1ed03d207ac36189e5126624d41a987039fe2093c80446c384c207a40f5822b067a3fc2221c44325f90ce619c861f8c3e24ea19cc1ed004a07ac00b83390e060bdc3a486c30c451d2613081e903d608ac7f881ff03de1d1617b82f113291c0e38189450e8a1d1e17889408e8b09840f681eb045640c4144873385ee24f219cc70305ee0ce238dc9c7067a26c238bc1e903d6093478a470383da00940f580170d8724cc05446a584c216441a981ff124119660f481eb04423fc2311c1ef1331187e130858f03da15f40f4898505fa0bdc4c1869712c20bc433d896303fe4004155900a8c3b09840f5833d04563ca2303c017004a02a22c8c1ed03d624ec1a9833d128a24cc48c45898afa16142c482f30bd116260f489148af715ec2c48965069a248a2c4c335066e246a2bdc96113320cec48f4339867225844cc833d13590ce62bd8339069e25922bdc985066a279a2a7c36f0e9109861308a0c8a9b537c1b8454b8ef619221c9ca471262145c51b4261931615342bd854b04e64a6c0f280c104c21d44909927322ca144429585890726036c2a7859113ee25a430789fc8b23164449a8a5707fa292a2c8c7770b2224dc526815706ad1646307891b07fa25da1c9c91912b6251c49d895d12aa074c1c94589865616241988969124a0cec4e543318b22246c19889648b230cbc1a389228b1b25a44fe833d139516260f681eb06420c8c0e0875904c1152e4c5854b0a99160e8ec82848a97152c2bd8a0312121134508457b804a005c13b882a8a9b262c4ff94ef0a9609dc06082610ea251fc06d9209262a15342a7857b12fe184c52b457b8c2218344c2454f8afa07a42c294210dce17a22a6c95b0892253a2a5c0cd0c6a098229dc76f1095149680582211ea108de0b7823689e30a6c19444b78032028495f44af8c6a512a223c5a928e9106625d8b4887d30c9419083b78c023ac21dac26304f90ec60ce808f25290ebe2b69170875b3184562851d18a90eae2dd859d044617721d0c03901c64eac1df437f9faa23b4434887a86eb1dc45d28390867f006437f870329e10c1628b852319b9092e0e981d114f508de0f681eb0e0a0ca210fc0cd043d08ce06682fd043f030c13d40198032043c50741aba93e3c220bec2fd05090476352811c82371e741f840798eb21cca015c7850f020a02013c67d28d50066507801912960dfa010c45f096e06ac8c54019940e009c0be8021003200ac03c8542804f008400c802b075e0ec41198a15142e1db41d6821f0b1a15ec34a83b121d6046c2198ec1003200ac1d7884910c628144948a09087e1a8430e94188043) (ReplayFast.packedGroup 6 0x2e5c54f844d19c21f9474784331cf61d943a981b10c911f966b48dd704a23afa3ccc78b0aa2310c3cc85510aa6145462a47998aa215542a98cd119ba117c660478b8a221d6c3a987348a9f15443cc87e5179a14440e287ed0a9e1e2a3f2c5510f321f945be48059c52380c0cd82ad1ac1200676382af1c0d1fde3dd86e71ad91fce06d87ef807a34a403f47ed8f3215442a98c7f190a145463b47e583de2c8a3dbc2b91d8d1ed63d78d87055e35223d7c2b9055a38723d1c7ab0be11e76027805108c11e6e0088d288f331e6421184151d451e662a9855723951e2e2a885530f162b64566851315c11e2e2a885531af20b5c63b477785d20bb415247498a5a484a010c8f3103a23c443980208e8f02540a494a48e8b113465e473b832a459a399c5a5094610943878799118d1c7620d8883263504a615382a3057a2d52005c00b0252132a38dc42b274d1c5e0b7870516aa0c9429391af0fa51c36558851d17b11c0e37c93d08cb3147432c4025804a2522375c78b24e51b2e0c281508d3b16ac34e46c380ca45d2357c51d10091a9e3a68759067e1922352c0cb0059196e04d80a1030919660ab918b27d24a7a317d3cd0e7253b2311c44d14cd187e2d6911c8017132496286af05450006000800b021518769c383d28c17179419f845902e107360e281cc8c0f1be439845e1811650ea2efd32127021f4a2b4c5e10ad2177a2f8c03100e917262e494d68033006432d455d8032157203dc01900f5116600c84588417006410540e9803203a22c9c019238d164600c92be8b1f0064a5a458d80322cea2bec0191db101f600c807c8a77006498f451f80324a3a1aec0190c5d095600c9250846f00648f240b3803202ca0f6c0192269061600c9132805b006401640e58032164a012c96d002f030c195826104ae009400b81850552163c17d839905920b2c176827d01ca036c05881ed03fe08dc4e289b30eea0e4441087ed04aa088429d41ed804a005c05882610afa16140f6822b0bda147a0f6c1ed03d207ac0f8835d049e3fbc7c58ffd1682129c2548ff7085a3fca1aec1ed03d23e547ff902f1682129c2549027085a404a11bc0c304c208ac4d8858d06c608dc1ae8921137a23a44d9458f830a098412b82f704f506164cd81eb03da030c1cc826104ae09ec13e80e506e20de4a6f81c50df60e1c2be8585030a19148f085ec890316844774185803207ac0f680c30732098412b827b04fa03941b8837929be07140e081bf0ef608dc1c381df0b1e00a42be802503d2005c06d80b10c924c7447d82ff0b22051c27186df090206148a0949f146d164696381508b1b030c4d88365138d15ee0708653275914ee208826103da07a40f5824f1e2a3c9c77e8f3703fe038432991550ffa1fe441a88d122ee239c795842d1e61147e0f481eb0a373fe496044f1846a152a263c85308a911ce0e188c4880715f42c285ec87fb0d2446943fb82ce13c21eac03b111d0f0e33483c2867703dc2014107811e041a19cc6a715a50cd60468314818b006412b826101890cc63308b0085af148428d42c3844e3dea0d2c1d30be1056e3ba939481cb162407280c3034202949978a2114a6184c0ad87ef104a069413c89f2834b030c19588d282b7030c195826104aa07bc11589a706c62782072c26101ca056ca1c81a5045625e20d2c15b03da47e4a1c89e082b7030c1b6861e82ab168430a40e581860db4130825704f607b48fc80c306da50e426380c3065609844f089f3145a2f743f987f11022207c1c8838f0e764a1a061c26104ae07a40f580c3067216241158ff101ca06940ff81ef0e8a09ea072c15501ca48244ab40c382aa07b40f580e524ae48244b680c3065e2782061c0c302aa039490489f2818700640ad8155014a25b4072920903da07ac92b82610b1e15f4012858b03d2161413c877f13c246348de822b066a1b2c4d3823505fa030c1618dbb05ae3fe41988716867303940f681eb24ae2732198c0e512da07b40f5925704c227944ad833503fe26a417589c285af52a451040c381861f9a0adc2610b220b5c0ad893b066a1cca0adc2d704c207a40f582fd02b607fc198822b0d490cc613081ff0b1e07b42be81e905ee258414482b50d3640020adc15b066a1d1216bc61f01ca07b40f5925705ee2594311894482ab05540728607253651fa0aac97902aa009400b82d7049e02a40f681eb01ca495c3a442d783da07ac072925704c208ac49183470af60bdc4e5415b85e2258a0aac97903da07ac072925705ae05544e583310c0e07ac0f680e524ae06944a24155804a005c05481ed03d6039492b8279128a055413081e903d63fc40ff815a85af24c419d860712ae06960f587ae82b707ac0f48ff10afa16143a3822320820bf42f4415585ee15ea072c26104ae0b5c13d80e502aa14441fe879d0b1209840ad932f034a08ac19c8922834b162407283fd0b1a1e7416b81eb2086183c4f2893513ee4aa4983929e82b70ff42c482d704c227cc4f0822b034a1e7407281550e360f541fe858d02b616221eac0e528fd06962c6879d0b1207ac821860f14a1056e13087710722207c3f8880f17ba492c4ea92ab1255039628f82d704c2095c0528281259227cc130858908e608ac0f5858d0a3e0b5c12b80a520860a04964879d02aa1c3430581ed20621bc4361879b104e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6f40a882a928490ea61f582a9000a056470584ed284a35b21d3c03309ae476a05bc0b7074e050c6b643a7896602dc1d5855702861ed41d38d870f760ea432884870b4e4e443a28d5b1a7a014c2de85491aaa00ec9da91da8a93155c3dd93911ab600140ac927f084e35fc6b085f508661872259c143016e35b41d58557074e1eec25993911ab502de22e83ab0aae1edc27680b727221524259854f85723a2a2a4c3ab08ba1edc2448e78816f13b41d587530ec21ba405b854889db0eac15c8edc816f1d4c1d587610dd21ebc15a82a9016e378c6c644d7a3a201d21d5c00502b2154c15a872d0aa2135a15ac54f09da0ad4159919e856b0ad42768179059e088c2ce854f029e11742a885551c5e1bcc71a803709121a1471183bf105e1e5459983aa8d0b00149aa81588bbb18fc2eb454f87d60aa400281590a9e342c68382b3284a33ea2a7c4ed0a9e0fac154800502b217743dd8147284a382a2eec2b50566369c71a454f89da0b3c15a8179044a012c1f5859d15f203fc342854f0bba22ac45a913b0fc2096c45d82d304a634ca2a7c2250aa2155459944ed8a9e0ad615a8e4905660fac70e84ed1b0d1d1602d898e856b0ad43a240758066013c11080748e8b0fac6fb82b909da353a39fc0051ba6056222ec45d17462e841d347339a8a3872389c02304910fae15582ad050e00140ac83eb0e261eeca7187b48e271c4c157800502b2355c1548287174220040a183ef000a05646ab819f028e3b743ad81c500860e641b88329011a02c4208842d26b239d400e84851a7e19546dc4713800a05646ab82af0fda1d4c00281591aae1d8426986e90fed0fae1f586f38a9e1a166a781471c6a00140ac8ba11c5e15442a9817926aa06747118541090a10440a18d3f1a15153e15486dd1a364b3a2a4c5510aaa507a276c0ef055200149ac815889af06842a144838562407a0c4c24f031111a65cd8e7a87d70fac72482ab1c39118e1b6828487df34dc1578d0687db12cc8d543eb855e0ad46fb43a78aa615543da8b9b0f6e359a1bec5a7055e50c2184c5550aa6380c5cd8e8e82034c9c68a40d38aaa154c70c8b9b1d7d01362349176800b034c026800502f202de11182ce800b0014288875b0ea61cd402685ab0dba0fac05b854f0a220402069c0d30aa22caa0dac745191906060fe8eba821b10cc74a40d3809a15442aa80d3091e120c08681b503024d446b641b5809a0434069848f179d057670184331bfd0436069848b0906123c6aa81471cbd04062c38eab085d034e0268ba3016e396425284971ace051c75740b78352013600285110eb61d4c3974005800a02dc0268d6e816f15442a98305016e145457140b78aa615441828ae0809b00142a88ad90aa2154c72d40058aa2001405b873317aa013405b80d31d520ae434240d3816e1ccc02686850a9e1e2c0b984111ad23aac74e8587245e034c08080e31bae093c75f4101807216a41dc88370f8e043415c83ef049e3bea069ce751cb239bc3878462816f01343428ba3016e123c2528e8f1d3a396205bc0b70d0a00142a780a50e2615442a98cb719820d9c5f986f302ba0c2205bc713009a00143c5832b0aa21c2426b8eab1d46093c5ea8dd1277e2012026c0050f1615442a987c5009a14545ec81ef1669013634287c5000a153c052878b0e26154402680b717b607bc59c40b78aa20db45db81ef1615013619585510aa6155c3f281d5009a326c6528bd106ce0ab45f8873f071d01362a8855318aa02dc1d385510a9213b41f68bc303aa0df401b81ef02020e3c41387b9036a034c02687928fcb154453881ef14cd0c261958a9117aa3304156836706da2fcc609830903aa4c1c1c747c5800a1e2c2a887e517a91a1600288090f16154c34287c51ace201c6b084eb17a607bc59448079ad2350c1278d7e8f8b1a1400288090aa215542a98d45298a1ed45ea46858a9e202405385550aa61f146b394c50d091f163dd848d0916361c96f8d54800b00141658712800b00142a8855505f6139a399c8090d0a129c24784a51d8e366c73a46859b0e12342518d671b363552002c809000a339c6c384991ad900162a781bd1012029401280a7013e0aa438982bd0d0a1b2c1b4878b02e6154439980050f8620cc3e28edd197e15542a884110eca1d4c59981f307720a1473a93490c911f160b982a9000a1f1446b880d11ce3b5c3fbc5510aaa18ca399c8090f76361c9a4880d1aaa00ec3998d7e8d0b153c40480a708221d4c3b086bb0dd2201c3fb8d870b4e1264406868511ae20d41dc92391aa9201e35d81730a9e1044403849b1022204c01b810d0f8620cc40a83bb1ce920563a987610dd2153c05392389027204424d8173101a204c01b810c90271f1446b85a70d0920462aa855301be11ec77a480d8c961944329922f1c0d201e76e8e0b094e169c01b80e10ca64e723f2c1ef16551e2e40487e5100e14542a785110eca1d6c3a985510aae029c0528a6b16fe2e5c3c5844d17261cbc5d18d67094a396496f854a9013066c38948078aa2154c5c647ed828e3b723f2c55117051e6670384b31bfd1e2e2a885550aa62e245c6845f17051c4e3c58511037a07140d18ba10a9e02942a887991c5e201c3f28b8319820d3c38987ed17a9201e2a88553171a33741a7871317b21fb61668ec68fcb15442ab8515194a) (ReplayFast.packedGroup 6 0x67a080c2d32371034e0c084210826020477d8ba31d1d012e0c0804b01a6104c04081790611034e080817901a504060c085a5007212a41df882d22a2155c03680012722012c0808179010215542a983091b1e05742198468820306040e5804b0302169401c84a9077e20cc453882d22a21e442ab806d00024e4405b81751ad20c242fa81010d0e15bc12c8433033f0fd400483d28203012c0c085a5007212a41df800502b21c441f581a102ea20bc42988370fc2060405b82310c1e155c0368001272201ac6b48309007a02348b3810101a213720bcc1cb0301012e0c085a5009505d60cf8dd680030204000404b816e5272000c18100720b3c1d48e31105e1e542cd804b00da0004751863f0bae05d40bc8ea90d7a053c74a4175859e088c1d54001859e0eac000822308c100060c08039059e0ea471888370f8e20b43c8804b016e392c0ba843300020f4a1d4c18108420ea21e6cedd17463aba12cc1810b4a20cc45388370f8e096473d8d45039637fa1d5c0b7030222c43ef8835007247bc5ad83a9882602047514259830212a401c80b7000a05642a8855322e6354490a410d83020ecc1e68485021906060c0800502b210b40c092d900d906060c08e5f029e01b20e2c5810af217aa0c0c181079a0ea20c0cba30d0a396403680b7029e050c72f8d5501c61fec01b93710f861f740c0868500da053c72f81431aaa1fec05b8ba31cb2038c9b887bf10ba155c9c885ab0dba393c5cc92a31bf906c68a78e4a83030b3c0bc8223235904365d18e7a80db043403680811a3200140ac8dd31ca606042108ea28303060400281591ba6020472985a9006a02dc1de8b5b106e08843f08d9d04623a8c129824f1c5212cc6e84181800a05646e980811ca616a401a80b708220ef45ad8ea3105a20dc11382210ff21f841678d9d0462094c1278e291ba20964046826304863aa490e8301061a0b4c12f8e02810300140ac85530aae2ed2036c00502b2374c03682cf009602dc2ce8081082600ec1de8b5b105a089c0c08ebb0f224544771843307a6363c02483ff1a05020602580b71a22089c90587d90f2a45f4737406d875600140ac8dd3016e06c40368d111c9e00cc219845d1b2e0fbc73784170bea168c0fd87d722a2363c1fa8dc70102071222ec033016e088472588430fc2523473743ef9cde093c1f78dc680db06c41d5841300da34542d4803b08660ef4416879122a2392c6c78cff1a060fbe04681c480db104c08683ab016e00d498d8b5b106e08843f0823100da17d4129824f016e104c98d88370f8e06c4002815907de10cc0bf800d010219dc22e81c51a7a36440858259095236e222ec0b7000a05646e08d4304b2042c2548df2838b1d6c0e2845c87df36647128ea51b9501b60d88e87021a0eac1f780b708264c6c41691510f222d6c036822108660f4c6c7856d02fe02043ad81c51b6637b422ec263243a09ec12182df07320c921f7c413016e111c98d882d105e454442983ef090e02dc209931b106e1f84118824f0362135c6e5808d09d90fbe0d883ef08663a1a1f7cd8f08aa37b431c91531b650eae00281591ba603441d5841107de34c42328e6e87df0eac0028159082203446e983ef036211746888e4f006601442a4948310b51526219845288bb043400281591ba603441d5841107de1b9c0d885f5013a168422e84ed912220dc3f0882d0ff206c405b800502b2111c1188253049e13b46cc8e251b96098c12c921d04863a2c16982df0602097c6ff44ed8822120a22ecd15007610cc1de817f105a20bc042879110a6340c725845519fe18e415d83f887df02dc16794950c7e11741f7931b16b620bc0c088531dc61376219845488bb02dc688879d1a190eae068800502b2374c05b87650ea6155c1d584ed059e117432494950c7e344426e9475175113b61d58417000a05646e985510aae06c427685491c9d13b60d883ab082e03442a8855709da34542a4c43318d513b644888370fc2121c26bc0b7000a0564223823104a6093c6cc8e251b9612ce0d0941707fd121e20b848380a212021d5c0d10756104c69884659c5616a4477445d882602dc2ab82cf07de2d6c0c08ee30866308a1f7c59b08261e741139382875700140ac8dd31cdd04361d58d2307de0b3c0d88e7d000a05642a8855726ee397c22e810d08563a542198c38821b154c2ab91cb021a308a22ec5530aae10442098bac87df02dc2a8855700961e74113920b0b3a01bc3ec80d10f2a4ce42ed43eb9c5e35146fb43cd8ff60f3473a8d87090a2e8476343cd8ff612742438de71aa90eae05b85510aaa18cc17d8bc2875302dc2a88555177a0bec31942b5806608846f741cb8b4a120a0dec5810d35067e6a28dbc816f02dc0a3819f016e0ae40e587ba833f067c1e680b708ba0eac2a887611b0e00dc0e582cf0b3a11dc35d814f037a089c91241cb8aa2155437384e6833f11741d585550aae072c80781b116be36343dd81bd05720ad40cf9243074d0ad62aa85571dd215d476f41cb8756153c6ad41bd875634dc15c8cfa833f0eac73a82b91aa902de15a800502b2072c0de80b702a2067c15485510aa6150420884b30e7e50941d480b708ba0eac1f58e1d1c0e0fbc6fe8465090e34fa259c0b70752117425983cd0aa20eac1f585551c3a381c3cc8487195d12ce00281590396)) (q (ReplayFast.packedGroup 6 0x93c796490ba7f609dc7584017802e2522122c1eb0bc609141ee86ab0d09197e3ba865e921310cc22a885110b645443d6914300e1241e21987fa920b18040a247af80021ebc0864903a17a424c7dd81cb20dd23fe18b872f23a5140e0df84d10a0611fa14ec29d278923f62e186b8867b084c0164245848a090c2bf9436865f0cbc603833d17cd23ee3bd8730865f0d241978bee91f3115c12c82d091ef0d041a6834f157523d662f8be528ca2b1216ec0850bf20b72479c1a111a523c68b18076836306c49cc48ed812a4eca475c30d0542161c636404d89520132469c37911a60dda472c09504912016368868483b307640c580a106122012471d283005a236645183fa8d63494c98c41798bc61a140bc83768d2f16ac22b86968bc321a47f34305a6220c1465b40d98086178206ac7570d6101f606a80d9007a01f404d8860905720ac1e448d7a0ce363c87f48d3857a0ca22c9c09b0b251ac630286b091a31c149e748c988c202c2359c09d014a00b41bb81670d65231622e922680ab2fb45f28055178522c600083e2914b172410b48a38eae0c44174489f8d46508a43dc72510f522461bb823506e1209612b826103160284412488f83020872446c14503021ac410e488b85ce0512005d1af00152226252848a9107122c25492488d670a64194445188a21acc072405580aa317a440ca9514de2a4c53a805514ed211e2bf884690fb03d4913487b8e56051243cc1a122cd21de9848d6290e30c4c0c5837690d712a425390d690d3127c250849b21c11ad62a983e08d631ad435880e490c7095c130838b04820c4c430c1850219217e1278f3290bb03a428648578492161c153484b8bfe0512424c61b21b5211e2c386b8908b1b3c36c8144907b096434f483b86260dc2415c313021920a636a86e5028920961c581850c19207609a81410219205e0468608902b022c05448138952493497148118b9e21da406c08f081602c42bf91c907d51b2604586c887d707f40dd810d03da0faa404c7790e61201e3bc8734900b08742c881ed021920069fd82488ff7168421087f78d9a23023f6c1c10372068a3d8c7ed0f622ada3f6c349068e2b223f2c197031a04323eec45510a205763c8915102ba1f422efc08d0c06485c2ef840e8f8b2b1c1a38c048f872a841a3834915491efe44584548f77075c8a344c7905e10cc26347b7830a13b23daca5d06a62a323d8c353180d1ebe26183de8f3b166c5824799829204dc2304793829204dc086478ba772470c11b94168297013c2dd939a827304e40a5810c8ed31184056476581ba035c086440182ae1bbc20047618382071c07e475d81661cba3adc4590e011d4e3ac866f8cde0d723a3c5a7006e2d8239fc5a30b4e3fb232fc6a30cbd1cce15c90b08c170964151401f803a007c00d85e30c151c4632294268e0317fc20746f78a0611ca379c2f50c3a17b42e181a68daf1b7416588d48d870c7c12446918a0a103a343c6f902e11a161c3833f028919de0b5802c8ce719cc15c82ad20fd19960b3802c8cbf07fc8b4465183b2196c0a8461d8712048c0864617a61e0c8a309cb5528d118360ef80c10219158e3be852d0ac504062918100877316a41dc45eb818a09c22ebc2630a4d1726031805f021916d6158935c891b0eac0c3810c891716d42458fdd09463f02245c48b091a3f2a2dad47d1fcd163604a810c8aab15545bb8b6b0c1a2dea2abc2b9296515569e98c2d0c263192000c0010d85154e00085c88aa300043a3454f80024d1a2a4c0010d21150600086d68a1f000428744ed80021c0226ec00122c1135e0008616879300041e4443d800210f20d3c001034d12ce0009480890f0004a7544698002433a232c0010b191186000944888bb000433244578002197a1f7c00129b10fae0009122879b00048ef43bb800253d21d5c001258d0ea60009178861300048b542cf80024ac2149c0012405096600092b4846f000498540f5800203d20e7c00111f1067e00086f683030004916417f800247820bcc001046d05d600091b482b300048ae40ed800203b20a2c0010ed1043600081ce82031db4a0140d383a60d0c3ae81a4816f1ce466f40998866014422b84548103000436183e080db000490b85270c0602640f58045085246ec97c937922b616d4990816f03b2455c984404b883e22341dc40058ada0fd2000c04b000206040368557010202dc9c880051ac2356c2098433263620b43c891511c96363c69e8d4300b60ffa002c06d028a00140ac85530aa206742a084110a861c240c0803b01b648ec0698ed70f62502c6ed40d3800a05640ce806d01b648ec5d08557016e4e440408181090a043475f8e8f1bae10cc2fa808502fd02de00080b70f75012e040804b016f050c036404b830216a4000806d0aae1eec6b093910826356c1dc8433105a1e448a88e4b1b1e34f469a8d42800302040c080010842104c7514001816e060401c800101c6124c9d283ba8003012c2ab806d00024e440c08039076602dc06981750b4247bc416879122a202040808ba31cf63a3c2198e4b0bea0fd46d0800d25660f343fd9244820302040c0803902ea47bc416804b01a63aa476381010e6505d602581751df50406070804b0aae01b400093911d1610cc05b87910ff24544725815d1b720404149417597463afa0aec5710ade) (q (ReplayFast.packedGroup 6 0x242c021819b27450cfe034864501aa178c04791310bca24620f9cd2d02fd05666f4817e81ab037432280d70052157406d806904ee1e0431c80d1002e056402293650822029404e81f3101a100c22a822115e208ac5818685067e03520f9c5e30f02247a0acc069002e0374322827901ae00a42ae80db04ee178c3c0863901a21fdc12681f3243a4a0c35683bb0022006c031815912260faa0f9c6390052157406d80d1039a1fdc03480170c8a09dc3c081f311c60884578822b16322c0c402932c839b23540e647f7a0a6412c79a90570b5210cc20987f6923f487494183eb003e0eea2aec06904ee4d7c046943f123d0356302855c805301a413b80d1049e0354492861f0a4e036c491861f049e149c06d931301ba191413c93cd04a618e4068892108621b347f9903712220884014932d16311b3621086cd23dd00a604785e50bc61e0436884dd278e3bfc18b818b0a0a05e40148170924b0354127806904ee17943c080d1099a4e4490f8011009219141228921037637346808221082e51348a0817692431e04322824501ba178c1ee86ab243e4e449e68253049e0004149801f031a062c9978f2905ba3fc206ac0d50c3e093c06d80d104ee149c49089238376340448a8176924301a489880d5011e17942f186451233005c3ad817e81ab093c06d825300d217942f187810c72034406b827704f2191406e8921123207a490e92830d5a0eec008801b00c61724342801f262e029441c80d4924306ec9af8dc90f1e373248cc0690dce2484322824f01b6094c03485e50c724cb449182dd26f63fcc48c9002924703449bd8f551e321e3c7a949218c72214e068803b084247bc417885308b5247e758860102fd246e79784331e59246619a817e8397072c7af4917922e093412f890b2125245e8258ffb121716a411093ca91ff42bc82d47c197f209343e0841f2095238ea44901291ab525c7af4455a032407411fc43308aa08fc6c7415982b2424a0e6cf691ebe07347b941f3901a00cca4881f300e61eb441b931b2182432c263901283e707cc11090132032407421987f6901b3c947b484c71ee51fd60f48429101903560f480d101aa11cc4898f29206e40e4483903a87e3115411f83f08f1f105c26346f39e5e3ca43fa8f3089fb023c21584fd08111b5e051802c8d2308442a1433b81460cea2cac0db1e29131e72584330f7d12de78c8f1b1e3a00ec26391ee880700cc7fd905320ae088404c4069a9b601a219dc09d03090b761108b1880e3104c2fc8070845b52bc22a421186f20ddc15e88d080e3021421993971c9501a6485827708064fec31c80d100d201c40fe85c7243a4f3494181bb2262004400d806300be09e4322876505ce0a4c3488913292605660ac824d20a6415c20981cd8866072e366931a82b3410c84e82dd214501c619d80691216346c06880d701ba08442e285ed0b2a16ac03881772096404c873824d28ea0abc15c9093055241cc0ac8fc880e317142f685ab0b2a09e448580d100e2097c0278221088e4e2458e8b09068219f485e407181a2242c06b82790c8a191c06e8071099a17142f685ab0396187417681cd03160dc447f83e30856505a038d21f009201c2108c0d1121601a419d80dd0c8e191413c80d7006609dc9fd8d1b2262524403890c12096404c1d2822115e201cc588822d04561e94219878f160644ec86580df0422023c20782d302522342038d3fb0b5201c412f8221088e2c249c183410822104c8e090a284bf3fec126900880e316a401993fb1a36072c169861d05da1bcc477807103163b241b885ab0822104c3d2830123821fe4880825f20f5072e2d488d50dae0aa415e82c9056a3ffc7ca81cb205d0cee034890b04ee100c9fd863901a21fec12684b703fa171c9459253279a4a0c0dd8f5f1e9e16ac8988f690022006c031805f04f2037408681d9276e104498d882f10a61154219833b1ee512de48580690ff6093413b80db1ebe3d3c06b82790c8a191c06e84b70b8a17b42d589170c3a0bb40c581cd06e20f8c1ee88ff282e10ac26644b781ba035c2018d1b122e514430e812305da1bcc04584b71d920dc42d58f3d11c63e240e580431e21245e46a86d7057a0b247c48f3d03963c423fdc0db1e6901a6485827708064fec12782530ff607f42e3921d279a4a0c0dd812b2262004400d805f04f219143b28069206e0b9c1498691122501a63fd890b04ee4a0c12780db04a64c4c03480490b46034421088ee922707f40dd81d912264eda3fdc24f04a618e448580db262601a468d80d1122e17142f685ab01ae03743fd81771fe640dc82691d505520abc15c90331f36056676481588ff703443fd91ef086220dc90f87ad009201c248bc24f04a6242c13b80db262601a48988279122e3fcc1108b1d16122bc4588877517be0e4248bc5a3049e034421089151eae3fd248ac04f044250b2034c90b04ee100c9fd863901a23cac6808f2901ae09e4322864701ba47bc210882d105e1e444298455086201a42e39253243a4f3494185ab02563cb400d85c903b210cc797833ba702103c348919d281d01a606e8d0108064fec68d80690b8a02041ee85ed0b563cdc0e688d506760b2479381cb1df901a678a80d71a023cb47258f2f2382023c20780a3030a1d9403480e892270c5c217887b06ed24461278f2a921f) (ReplayFast.packedGroup 6 0x192413b941d0c4a44c431c80d100d20b74038809902ee026402890fd0066093411f84152172104488b81a1282e521ca10902b00e63a4472540999f0a3dcc2ce824d047e10547a784111f020684a0b9487284206c4792407181a21fec0bb906480d3007c06d806f0052192413b80dd01ae189c312913104f218e4068801700d205dca0e949501321d9c06890e3049a42e403885cb290e04ac008801b0b9207649db8891082205bc11f91e321f901c6028942120564e0c038841102f101a6a0e9495013203447c28f5f0b720734126808f2382478c7a78411014a028c03488911e4a05bc1f5409981a21fec06a906480df007c014864904ee507406e80d701b6189c3b3875904f218e404c890f295a07cc2e5948702560044024801b0b9207a42cb80d1049e094c0198227207201cca16806f03b24edc3d490470e124be420891851da2413a0f9c01f0052192413b941d013252b406d890f0c7203442cb824f0066052c7fa4099803e036c014864904ee507406e80d70c4e18943b3913104f218e406882950b96521c095801b0b9202642cb85b902ee07a43b380d1048a0764448816f23c60cfa04cc639003e09dc13c91310052192431280db052a1d9c06e94870b92006c00885cb025607a4a0e80d70c4e034442f824f0b4600cc14483e703b24edc16e8891082210b482a816f265e07cc82f85f50866026411681ef05961c321f3c1e90ece034412780330512412436681d90866224482a816f23c50a56a0e80d1052a165c2dc83e705ba05dc068833f849e0cfa1f3c2950b720f9c068817687cf50744888421077601a601d80688777093c2ca4295a83a0344a45829505ba093c3c7905485bb10a48e04295a83a522c42f80d10397093c48a9048816300ec2dd806984461e72014d131003e09e413b86390e9a1d543bd878701b600a40348f6907e643c2034c0d100d202c40e58177008a0344832824d21720eec87e823f082210549db88f3222d072e00b80d102ee438c8328035049a42e470881f51fd21d940c581cb06f20ddc84182a905960c04070911b10260a520bcd1c121f902c603480d11e6a02c4022824d1e9e0eec7b9823f082210549db88f31f0102c67c285b900d20e947af80170b363cd4068824d039a3d3c0478e1103ea3c443b2818b039608441bc83771e7a103c15482cb060217cc2bd8f8880d3037406b80d103d602342938eb1262e17cc2c3806902f201140c28765046e02c42168177082243f488b843307e213ac9f6910a82f33ac42bf9317163250840bc878b105608dc20887b103de4a620bbc59d01a901a698b83011d62161c2f98527011a07ac06e80d701a207347c280450b7216740c28765105608dc18c8f4f11ee3cf473493ed1eed00a600f80db0f0e1dec3aa913104ee18e4034802902ed01be068818b276e0de435982a9009201ba0bbc90f049e2c64113905080d318e400f827704f244c43a687550ef61e1c06d802901ba035c068817705ba0eec0348051049e168c06a9055082e2422034c2dd065601a442f43bb808a10a49db91c10eca162c0fa40698b72165c022824f067e0f9c21487f50de63c542118068867f0e94797891b0bea105c3ee42dd848a0a2612785a304a603548204245849e094c79441f3849e168c82a906720be17d4219870f045905de31c801f04ee44c43bd878701b61d5401481f301a252540bb41f5837e196c4694179837e0b940bc417780a2093c06a8177209107ce429891083e31ec40b1832e8397062c1878376805300a406e80d701a2094c0e583f31d6215fc98b909b10560c3470893b920ee3f3480b82ad23a9072e758857f0a4e02340f58f631ece3d0c20b882b2772061478d80a300d3088c59140299d6215fc2f993170a4e02340f580dd01ae03442d18253005201a40228185105608dc0588411085a035485090b308660fc4116851d15a9035601980d480d3094c29382dd1632089c03493b91056424448390a080d3406c48390108053094c758857f262e149c04681eb01ba035c0688029008a072c0c287651056059c7a2802d082e10cc02487bf112d00a6129852700d22c640f8822303e64ee44158f4500523d020f9cf19084212da0f6c0330295072e29381eb1e9a3dc44158417098e07b49f08f2280d33d740348f70829708940a5417983be22920bbc421090105662ba85810d290356113922080d300ec014c4330d99007e322801f011e035430f806904ee00a42f285e30c72034413c80db002e056421881cb02f20e241c381bb02ee07d411084471c2a2bfc1448b0282f3034431c80690bc61794014827701aa4f3400f861f011e1e0406d801704f2056421881cb0a4e05fc3ab85ff08b246ec20880a502f2245a0e5c1f3039617fc22c84110819056600b8527011e187c2f285e30f020f743ad86ab02b207cc1498685049a06ec0bb80831c82111c0cd82a906e102061268f4e803f035403485e5099a487c00891410c8a01a413b80d5099a09149e6802901a2037419f801f03763a7c0bb84131215007e2f183dd0d56487c0408293003e06340c587c1122d0cfe03480dd04ee03542668245243e4e4401485e31a5a1fec0f98081049a007c0c58f4e848b487c00d8781287e091206ac02900d217942f180d12262157406d864501aa023c30f80170eb6056412681f3067e06ec72081770106)))) (q (q (ReplayFast.packedGroup 6 0xec8ed43b188560ec2039c66b00e513ae27a84270aee1034011857908fd06060fe818089b7005c13d44cd82ce1d8a263c0f929f112de11293c8882b125c20a445588aa21a431d445b9f3a12a482e4455a1ae43742538fc288a32d545cd44478122154220ac49d0bc1100e35885ec87e7123c44490d487e303dc08643eb818614ea1f3c8f518050a6614c8320877745b47da82ad20d10e468568f490586426202ac05518c109e630282788713181c0b8434ba492220c92e848a852f2abc5d9834b17910a5607a850e84f311440a242778b1e05fa05dc0bb154e2da212dc62b0b9507ce18882a0839719841684177882e3d52041c4f70a7d005e14a801704f22d8c0f9932f0106005c0bb825b077607cc1c4808306564cbc0bb825b285609e413b81cb27f60a5c5594389802e020c0f9932f02ee069c12dc389031a0f9a0bbc1f3002e09dc0418787265a50ac26984e104f2096c0bb85d30721096e0d3874904b61dd455481d3072e208c4398b6f16a62dc408e8b7284b72d0c5c28b8b16b22e3c0ff880b023905de0f9932f002e16240bb825a87cf048c3b243e588ae4b3a14bc29721110eee5a5834315510eae37d88fa84ab1a2c34782550c910dee3bd94bb0e69096e04d80a1031a06143b241cb8f0e072a0f8cf1f044e230a0d3cb7b06962aa205dc34506862ab2041c01715d6096c13c8277002e02ec12d837b1a36191c3228083002e0eac1c4812305da07c40a392cf0776069c3b243bb8eae0b8c47d8b4b14b6136a1d5c25b04f20dec2e98277002e07c42698b7509c20e465bc8b63167e2d4c32f8b7086f7096c13c8277002e02ec06d808323cd02ee0fe93cd226202ea19fc4a9092a422a16ecf0104423e3214ec775072102ee5bc8b63167e2db43ba80bb238a0e4214ac01715d508fe2a68378845b521c32441cb846a1922041c1f1010613840f9408384b607c411681cb0106005c13c877b09ce1d245b18aa916962dbc0698b728107096c0f88147039608d4176823f1a3623f414a932f263a21ec9b28082852b096c27381f0851307f410c81818376060212dc01728562dd211fc4f1039508b60e5943903e7005c5ba41cb83e204ec13c801703960de417d81df03e64cbc3c384e10a2208b45bd8b7915522dc45b7873d16e508b613c8377070e09dc10888e1287e091c0fad3fb0c9107ce0f884d304f2072c1bc82ed05f6005c5cb8b6716ae2aac5ca889f170507c600b932d16e907b633d86ef06e9072e05281ca83b31e1c8fb41cb8396051c09d81cd253a020a0e6c18b0ec9072e00b858901b63844328419f8aa622c20bccb7b16c62aa44748b7282971e0432286d30d0904ae1d680dd9e96089c85940d585a211f41bf4073863a03dc1534071864e059c3058322805304a4168401f98fe31dc28b8acc80330e1c0864017803e09dc00b87810c92507406d8029279a18e406880d5039618e400f8279005209dc9e680db002e1e043248627283a03543ac862500320344a1080710f864b5c197407180e2167403940198186006439840d5803e005c3c086490c4e447c0bb80dd01ae036c034802901aa1d940c5814b02a204ac032414b89c6514a095c2cb0dd1005e00f817701b609dc01493cd04f218e406880170186052c0228179025650840cf87c3013606140f88764833f50847a790b9201216740cf412b802e007c06d827700524f3431c80d10256072e04082450362165c0f641b184a6093c82041798ef619243ac94988297005c061801f01ba035c06d827700524f3431c80d1292a052c04d80a1030a08dc98b8179010209140f681ca8297007ca4a801701b609dc01493cd04f218e4068814b036250843e18f4f2172067c80441b18296007ca4a801701b609dc01493cd04f218e4068812b010209140d8862123cd06c63e1819f122a42420cfc5bb11e1052e00f9495002e05dc06d806904ee00a49e682790c720344384877b033e447c3248eb10eb208d439a82ff27020b4c0a58179a84201c412f85bb11e201ba0a5c081048a088403b87a50f5244ec8c2930104b615b42e6861480e701c412f81ed1e9d019602183aa802f007c0bb8065013602840c58765002e0612032c01f04f200a406d80d700ca09dc9e6942101ba05dc0d8814b065605e40e6815300e507360bb800111a6159ca5c41b1811a3ac44158cdf0afe0352032c01f02ee01943b2818b0256054c19580db04ee00a49e680730362093c7fc41b18776088c42f407384f201cc58c8511265d052e00f817700ca1d940c5812b029501960d8812b003e00a413c80650ace19243a6877b002e07d20d8c12b003e05dc06e80d701b609dc01493cd04f204948a3818b029605e60928e1104220544270854316320eb479041778eaa1d9c32441759f3e419c253905e8297007c06e80d704ee00a49e682790a9613c4448829d05fd04ae00f80dd01ae036c034827700524f3413c935f011a3ac498b8cdf0afe067c0ba878701aa20ac3b28b1903e2479a06ac065024a0f9204cc2250b761f8c12d4081849e094c7f84073963a2c241bd8aa280e3419412690b880df020479a40698e9e1f2a014c01f04ee18e401486490c4e036c06b80dd00de01a48788f69283a414c3b380d100661674113824d0296427480c81e9290e0044024801b00c601cc0ec88c90f52104442a845a80d3007c06d806f0052) (ReplayFast.packedGroup 6 0x1c60ef801705e209cc1cf850300e601c2335c66b11c5250e71f80768d031af43404941a236093c8334503821a03cc281451996d62dcc28c8b7a927f048c0a8493da342317249dd1b105c60a4228dc24f206d0946a10851b04a2479a0bbc1771ebd002e962800a9273013c10648e191c20d2a48ac4bb069503f6012802d01fa02a2305c9150c1506460578043032124de17b8284926b022406749338de22fda498cf01044e3ee2366c6cd2009125685890a5092a3ed23b0c2710ec217aa2cac0930b2924be071848f1c1118863108fb686b746b42ce835a8c430ab483543598f560d6207ec59101f9105626984148a070254310428d86c20a32137c5fd04dd125e3ab850288031474200448d80861232025c497009515ee158857a925b132418d41b5836a2a421a8c34d06a22e1a495c4c9028924a607793af0b4e0a7a18dc31b028906660cc8762924b033414049238e26089c78448f591ea3c2207bc2a3054203dc90c426f84de4ffa490c26d05010b5e16b8bd48923124490a489981e60a7a399c8990e663ed248fc7e7088218c41f1446b80b611aa344d12f0d11032e39c93cd0195246e24484a12151246615184ee81f303e4016431185c60c440a24917818e111248ac387053d244e3be92128417082c97b466b853e19ac193491195222a7c28a8a9a8cb311e41bf421384260bfa311c4ef0cb1121e2ac8622837707f40dd8581264a121a289c1d70a3e1b2a00fc513003d032e220843f0196521a487c1bf061e0ba2484c2e105c60c74239810c866f4cdc19b93ef15910cde1a8833717dd241e7c382212059240696190908d4b1ba433d8a9c818f031c35240798ea201e2228c45112010e0e1c182fe920b2f14536844f177123fe2778bc291fb113c54048fb84423caa47bc2d10c260dfa47ac2b51f2123ce47a88f28b4f19ac96b431d821a0c741c54307860e169c2ce90e491d33124560851d18810b5e4748bcc803f0b5c00f48f591ea125c24c909491eb42c4251908c8d0b2d54a34868491e742ac85b849d211d1a1619183210cd24fb2290c2ed0d0a0b42289c01f0a26148457047a99b5e1ea2478cf6104424052342c2bf0c260d2a2e7d3cd043222942e585cf037e070434284d091d3144c5ec48e38d3e0a8c08f81508f53086445280730301140607c850080e301c415086370a9d01c61938071038218dc3d448e1a35e13ba00cc01905452356984912f0ec5230e52d869901760eb42a190b68c27184c9b541cba8d2072c23f489783fa06ec0cb818d0b9215220c8c1910ed115260cb818d0a91224672a86188d0f08640c086fb03fa06ec10c8217114a060400d801d0d0d1c4ea6190d31fb212447e346c3812a1b0a18dc60106361c4c21e48898c8a1622441c0c504f51f7602785bb0fb921d63bd9284896f095c25b487384fa2072059c0b30e6121ae2e2820e90d32c2458e8aff163e2a8c44f8b1290bf2dbc5de81ef16251636048858c90ab45243ed4853802a4e82425c34b17792096053809f0309204e09a880d88c24b9a405c0ef08d11ec646885270fa50cce1978b6316ba0ccc5bd41a78f62069a0aac4a30e1e0552402c4211f75150625e85408ff71e043dfc0170d6509563c0802504a90a5e18d87be80df0914037412d825a0a5a3e5c5f70f951fde78584a91ef905560aa88c6852f032ca3140bb81760a5a3fad35f120a31b23f1c09308190ebe1de83af0f3905568c381548fbb488c2ed40ab88c202aa32cc65917791f2e2d1919903f51f0e22e8478805f4f9401747c1963a2c5426a8b128f7f180438347a981e60a8a3d2c27b0f0e4a123c7c76715d51e2e0cd81e48f0b17144584783a6124cea22cc4590a1d1dde16780e48ec718d43b1476791fe094c127903c8ec70334138475b84c60f2c3aac2eb04f51d26138827a8e7b023c38043cb84c60f2a2a9c1450aa61ae239ac27b050a03041384689887e1ce42e5468381e60a9a2b5c6890ad61a0a357c60f0ede1aba386c2752799199604684c984ce50fa1c2d16f225e132426585cf27c109f61c2827c8afb1e143c08284871703cc15243258afa10fa120c323064a0904332427d871609ee13e827a882b105422a46f7a42e1ce2379c6fb02e10cb699e832d179119665e08bc917662efc557845f0cb11ba66708a9f089a329216bc2d715b11b3611190b28d6709ec942828484fb005c13e46b186062bca0ccc70b0e71063e0cc818f021918b622084ad0c5a347a245c195031604321f9c57510e90fc601c91fe81e703cc1f8434b8696122c25383f28d5b1e0c3be86988d571bec167469595d62de42ea8b7689e74b842c384f28d0b1bdc14a465fa8b6198c00cc0f701e60064150465b978e2bd42ea8bc48ca317ec206463b8c0a4c6a2fdc5fb109517fe2fd85ff1051189e30085fd1089187e30f8526834f069c5b1462389f60512310c319271e0a9a30fd30922b5183686c8fe10952444a303c7570e9a1ba2302d1951761178659b8623164d16562be84448b1742c47da84a721550aae2c582b305563ea22c5d06d055a3ee22c4c7810d0901b66cf806c8927048c3bb402789aa009a010c51500410e8624983a088cb075c23240bb91ee02ea2b6c4a110d5159e04d88248313168c0c441698eea05a20f2c0c30cb501ee0f2807a83e719ac0f9455d8cc63bc22a8c38b0c1915363be874889e3)) (q (ReplayFast.packedGroup 6 0xf820bcd46f0d2605e421785df051648f20bcc7270e4211ca0bac31310f64b32096c0e9070504ae9af86d50dca20a4094c31f0fe901c6965854d282e1c2c038401f801e0234264935f03d6035c97c804526f61f9c0c285750aee16bc26b8c6d1d620fe4476831f06320904139882905a2515c17f83830d6e0f72007c017003e13942f7800e80ef2ff45f08ac128ca311a007c147001d01c648f83de8063079c57a4029988a1124619400f83be01c4176827d003e139427080d709a6005c09d84d705ee11840a9800f282e082494e807710d21554a10821d0b0205640d38031042200a203bc27d0efa153444586f3111d003e03882f7003e077c96584e101ae09ec343800f034e0bb427284d310d2104413e84d702a6005c06880770596120c34a822700dd01de17b81df2596069c20882a9002e0344018852b04221484241909f253100c6259892317fa311c3ba8076801f077c00f92cb0822138406b807105ee09ec343825704fa135c0a982ed05521394269801701a24be49bd87bd0aea15e42d7856510fa1dac3a687510a0e1cd410e8049001e21a40d3807712620374247817a801f0bdc17682a906560af4434817900ee00c4007824f02e900c60688129025600c2094c0a30252129c1138f1080ef2ff456088e906ad01c600f8077253a51fc104941704fa139427080d703be005c09d84d708c204b435681bd0d32484c1f1854d240218b40b892570cbe0b7c038839303ce479c12883432049079e5848aa31626034c58b412d84fa077c00b85b103ce0bc41cc8273073e233410b83890a8a05bc44c83370259079e13e827b05fe079c13c877d0e6202cc37a831d042909e605d8a5b0aaa42f20f3c37906e21df418b81e680ef007c27281df25961a64208827d09c2035c00b813b09ae0fd424b82f1073209cc1cf88cd085601dc3d484ef14b609e203bc01707321a6413e80d114b609e427780710862114c428885b22a21eb446b869500de094403b44978d32005c068827b06f202ec343868114b61a5485e824f20890fd634c827d25f24dec3de85790aca233443e874d0ea20de428387351c26188a1a8c5a923ad007e00f830f802e257a144cb7518060d1c56241e7861e154495641bb83d2019c016417ba12e3d1c16190a6825b13bc8f3890315ce251457d412b844e093c79b84a71df900c611380311e1a3cc47c18dd91edd00c6113824f1e61003e83290f1210643f47c28fe9074a03842fc8085086600c4007884f07e904a67c482c321e5028e7c090ed0586445a03cd3cd0b960a240dd849680e7300c56281d302f61f24410929f24de338200fc0d703be005c0a3813b003e138c37282f50dbe0bf417d827d04f61d9446a812911fe03cc00c8073053e44943058579101205bc051826b2282150c03c412984ae098436f86e50daa215ca21837906e21ef443d872502de4f04337401f89a604ac00f812d05da0bdc09482c103ce0cf60d392571565079e13d88d5002e034419e912f224a104449e84828253007c09682f705da04ec13e8765028e0b4430980730252069c4458731225e079a094c12d05da04ec13e8765003e051c16880730c26035c0ef80f309a60bdc19e912f08ee1d3c3338731025221a41d6854301b90cf6445816ba3ce21a2096c01f028e077c096816b05e209cc1cf833d09be0d441c9caf504a22d2a1a8c947060b09445ba42358c2e2f0a0b5c2ff178605ac16f861709bd05ae5e18017127a0aaa096c01f018604ac09d827d0eca077c23084e7028e035c00b85b102d60bc4139839f0b9e08d4145812d0166296c13c84ef01e600b418280a30a8d0c1600b88e115820d444a442798cb625045a5423584fa01c447f416b85fe2f0c27782df0c2e252200fc12b027609f43b281df08c2139c06b801707320a9c12b8261003e0bb416582bd11aa16c40b5830509fa1a4411a87250e5609e2182c32b02a644945628c5f180610bc60f8357060a0ddc280924708ed05ae12b8261097653b4260875304e1007e1538399065609f43b2815309ce035c17f816b06e21adc008801502de0c5c487801f0aa21dac6018357158904ae0ef814701ae4dec2bc85af02560bdc1788399003223fa095d37b0b5e15e43de8045027609f43b2814701ae134c0ef83930e6e069c33b82ed05a221a40798129025519de47f88c301e605bc152439384f6005c195816b05da24f41f3430582de0d94182401f87261b5c00f40ed826a07ac076881d0cee0f22282c5050819222e00b82f7046a1cd2205c587081506f62ba81bc82d7095c130816a90af0de41b883170e5d1c4e3898f090356250c7c84095812a03cc18c885687130a341c4455184d6222a074c095063224741c540798d0e095c130855103be09c4a2b807901d202ec25991e706962c4a337c4b30cdd03de33180f692030aac480434386862d8a4a5cab32452069a4a4c5ef09bd251e575834d15450d061a0834d156d251631f81b0927b24f458c416b82d60bfa3b0c5870aa51a1e5a482710ec6514a241c48321711a0605d86810907426c84884831e991a0605d90b8867b086434383f282d70dc4189816702d60c3c19e92ac8c2f2b141a68b74854f0e6413d41c389da185c0d181c302be0e2c17682a68c2f0af40c5861d0541181e1b982ff10c6181c30b459980ce0f74a29857f04921d82281c5990d01) (q (ReplayFast.packedGroup 6 0x3943558c6c81ab0ac458640c9988606ac58c40c1985a29f42268c22817f30cc2268a8080ff005400e807e817b015c06740b985ce0862052c75b03e1028e29e8736814324b4304409d8c02091a04dc8990032058c37f8095064d01f640b8163262d01ee3878c4880f31d04a094077808a1b243b2407385be0062032c2e101d20432014c4bf10f9007e12c82970289003e13e801f001e077c00b836b00ca01cc0a181110f16468c24680c3005101ce032800f013602840ef8073018601f43654065861e007a014c00f017a02fc28f928c803f036c00b8065001e045c17682f70142029404d929d03be007c04e807304f604ec06b84ed0fca1d940af816501861644897819905f600a403b855d03961664270912480ef03041a584e108f5007e03282f7001e0294154801701a201cc0f280d70eca09ec27687e502ca4c2403b92090aaa028c00f832f0a3101de00b912480e701cc0074065801e077c03b811500c901de03b800f03be005c05080a50136027403c80c301721b7c34c920909ce035c03d8592817301e406181df001e028403b809b013a04ec06b876509da1f940af81650b2202e427182fd05ea11ec13d88990062166205cc00f0142026c0af81bb0186164406b81df013a029494e801701a202e413980c124121384a6082790d0d03062738915188502e613d88cd09ce01ee1ed912480f3077c00780a100ee026c060809c80cb04440324077801e026c05280a100ee04443c580d92346051c18480c30a2501de03b800f03be04ec03c86df0d32482427380b90186035c2c9807b28ad01e609d800f03be032403c84e505ea035c276889911fd01e606480c3001e04ec05080d70eca1f940af859128ae03541788273119a0e7c03c84e681ab084c13d40c9801e030609d81cc81730734007409d8d964ca4221407b837a01ec139821280f709ec178821880ef003c0ef815103ca01ce2b382a680cb1e2c24691a307d5003e13e80db00ee095c13080c100e6003c0ef8017038a17bc1b586dd00ca054419d936502e901de039801727be09ea039c0db001e077c00b80c905ee01dc061807b008a4a749bd842d013a0cec2d780b90e6e1b2c07f81130a7604340a981a700e501ee03b80c303be032417b82ed05f60aa4007801700f604cc02182cd02260afc23088c90a7604340a980d510b24c54a79852b034e1d34288817102d60ed419140d5801e005c0688b1902520ed48978c43067a0e444798633098e0e1203dc00f00ee030c0ef80c905ee0bb417d801726520544946920d067609ec084885901aa155403d942102f22c22084c633163208240f88ab3034e0ed4a42407783be032417b82ed05f6003c00b80d106560b24165932902a24a34090827b04ae098419d929d00ee2164a7980d50aaa151403d891f284213d43898b1280ef18cc49e80768193079c00781df01920bc417e91d902f604ba064c1df02f6079c061800f03be005c0a8920d023e048c19d82ff02122c64104894b017603240c2420984f6479c1da88d52249079e1cc81df06e20de437d817b030b003c42c81df002e4ca40a8920d02460bfc13d80250ef20cec0cf9309224905ee06b806482f32c4c5518b1b163e2c7438f8b0e82eb4ca4946887d06fe217a097d32902a22f0c319811f0e6615741dd40d5801e077c0a8812305fe0aa49949205023e483400b80d1293600a409780d505824e4c4a5817b07221224498412f85960dfc43e84b30b02158c9dc8555284104b619c88e280ef183403b412b8a124b3a07acb2f0cf22bf2038c0970a0a11ca007c0db001d00c637b88d4805300a4612400f828e003a00fcf4f21720b0c84e400f801e4d7c06b81df002e01c401884e1228e007c4af80f505ee0bc41cc83cb046a137a07ac08d099212b49af80d7002e2c6413d83b51886095c07a81298512479a07ac1df002e0344189883b11da0b2c90b85870e26449407a847f09f210ba04aceb1102e161c00c4031801e0234264935f01ae135c095803105e209cc12088471d6100c6007808d0992035c9af84d70256054c03884ad09a6077c00b801f025200c417683b5012a0a2c2ef812f12be0bb400b812d263a244c288816b2942508481281750d2a17345b541758f8a0d1c3088bfa82d7479c5848aa3051e2c6a096c1a702d500c60ef80d7001e0234264935f09ae04ac00f812900e212b400b80d1025e257c1da812d0e9e159427e8175263a153401891e7204a50840bc865b0b9a2ee20bcc341068505d60d38278825f003c9af80d709ae0234264812b09cd04a69af883b11da0bb42bf858710fa1ae40ba4071801e0234264935f01ae077c00b801f00e2138c2709147098212ec4af8241056e05d40949417030a2c648f38ab3224a05bc0cc412981ae4d7c0ef91470482005c04684c902521e340ba82b7025e0bb404a8178825f035c9af81df228e03a409781e682f305e416841e784820bfa0bad35f011a21c40ba820903cd01c6007808d09924d7c06b84d7025601c41788273073e3ac41db876085170cc41684071801e023426480d726be135c09582b7003e134c0ef801701a2257c2738071034e21c413c82ed02d509e69af8a5b0d3203a485d8f51201642542cd804f11de10844814129825211ca120c08d099209cc1cf8215876e11ca0f3c31310f6485c3d98170830b02347588cdf0afe) (ReplayFast.packedGroup 6 0x2f600c80bd010e047c090928d05fa0bec17a8163033e157416183290eb20f4410e8748858703640cf86d905fa09ec1338648833f0bf400782850032206a06cc2fd02d502f6088811505fa04cc44184ec81070244137809d02fd00ae0b189290641006605e84e5001e009400c811102c60e1c40e8115018e53da00cc0bd09c613941c381d7001e036404182c3003247e429f87050fa61ec420284af1051006600780d9033e4c2401580bd09ca0b0c0eb80d9033e0b3429f800f09c6020c3e98163070e0c2417a80188613096421d84d680330e1c05e84e50586075c06c819f059a14fc382800f09c6020c3e9861f29ba006421d8828859b058c1b38535257a473c11b419f858602f427184e502c60e1c0eb82cd0a7e1de437d819e859b0364271816303ae0e1c45886310e0a20a2161c00f03ae139427180bd01b2020c0b18387121a068c9b6932106be0d9c16182cd11620bd46bd42cd801e138c16685ff23750b363cd891f087e1d2c49042c3a6420b0c166870b046d0b36991855f0eb246ec21f42c3a6420e1c0128b49116206642bf8eb126461a9c13f408382c60e1c23e91f901064db423d92270e0a234494085811162187a041c47d070e020c29f84f506521ce411b88b1000215fc9ff891e846f10fc137844081b302f427280c9801e53da05ec1d7004a02f44128236817b003c06480bd019a0bf414040c9817a0bf406684da817b03640b181d7017a068c1af80c90dce1fea064c00f03ae03640b180bd03460d7c14240bd817a0d7c012816b0f021efc3688888817b02f413480d9014e02f406281c709c6133423e87bd09ca053c06440bd81b2058c04f87bd038e138c272800f112e0fa405e847d01931b7c06440d9822a058c1c3881d022203140cd811707d20bd449493af0b0e0362158c8fb1fe505ee12c817a847b17dc8c98daa809317dc3cb40098012012411e825723850a5e3ab874f030202e214ac74f05c6182a031c26307fe09ec02f8063073620aa145c19d01f90a263c092848323071c0c88769007a4a320a0ca81184a112c61941358f36152405741058f3e18ca055c00f028204d405540ed820a42140769001044616ec1448f3f00ea1eb445a917d210d0a26144803702863eaa144c00f01da400408290850b76088c2ce803d210e18fc2ed88b50fc238ec8d6824f04a60aa481a90710e7621e419a839927b60a9c706919d029e099430e8606820b003c076900105163cfc0278221020a0a5483a85a905124dd214ad35102090a2e0a181048513107c2099081076241f2082cfab020a0a2479f934920ea127c0a7907e851303b48008221009e0a2420894db29fe41d2144c28b01da4004027822129fe10848434105820a3cfc14494db20e90a2e9b29074851303b41d39000820b041413cc00f039f00f44b5410581da400483c80531f56041413c8f3f0442073c83a82890f461f7a144d0870b46005c0128fab006e386c0fc93e309de093c1539035008a4f6c132808d0e76218213ccfab020a421c83c85a30c8e00dc07690012692053c83a83bf039e20b43c88e4b20fa09e40f7918916e909e6961824f04a640d4838803d011e221c3018eb124be218c1244105a0f2041483a827920f24d2479f80ed2002014c7d585f10f4e1f6414485a3210d0a26076900100a63eac01b81f909de0a9c1cc8257050a2b94068936884f303b4800822126923cfa082cfab006e03b480085a9077e20b43c88e4b20fa073c1108f3f001e041484341cf806e16a41df882d22762b942b98257054e13ba082c105049e094c142903520e200f430193d4820b4b0c07cce0d09dd03b608282691c3603b407c8f3e81db03b484281cf0bde073c08280ed210a171c843803304c640d42fb824f0c72090483a85ad0bd9073e0828263206a421c127810f16e903f60a0827881db0414131903501da093c84340ed81fa3cfc113810504c640d412b88bb0fae452c2ce90870bee08f400480ec81fb04141348e1b01f3016c0f4803d01b6050c09b81490f3203f407c810c820b0a9c0e7908505123eac277828b02e6041479f934105e209ea082c0370b3a089c9058105051f0d643ef428b854e0a24277800f20e2073c8428e1b015e10441458f3f24161f7c3ed8835230a4c1483a8045085a459c8439081206a1c540c4428b801e1e649814289801e0a9c83881cf210a386c0218289102a4b9c057923b011e0224208903520fa0934554828b07523cfa145c24d0b3a22ec3eb87db229646149cf908685130a2402181e91c36075c0c385c9005a04cc2304289801e04444294279801e204a0e7c5c704321d540e78273801e09fa0e7d0872506017c031801d003600449e681e91c36005c1398d4b039e225c24592dd09de41c41298b4e84e7191448b42418b4210844484235807a4f6c8bd8887079908563a787890705084e2e494e6841316ac36d81e508e1079e088920683cb1c9c39084570eed077e9f98658839b0f5c02880531e31072e260819e805300a408641c5a68a48d437a872e837709345a341858dbe4a8a0bdc909003105e62bc857508dd05d601286d304ee16241b9417189ee0a520b5c00f050904be1e4831f042a17f49a54129813a0512089c315125504260a282e30a9d03b60198d3881b304d408a811103ae07ac06c801b0122119407640d98492091c06284ec81af))))) (q (q (q (ReplayFast.packedGroup 6 0x3eec5ad94770552093c7cc808d0dce0e9c02484d9075620021d3c27d07c901d603a8f8c8737128c02441af835e3eea1cac3b30c8613bc96143939f1a3ebc15b8f988723003c8a9438984d64a0a031c27d00c5034613e80d083a34c740f1810f017e4a9c288852b03a20e441c98c15198632ec3ba838887270e440e881e3017e4a9c295851117fa31043b8815701ce2dba017c629005e1d2a1c8d4bd15810746a5e8ac1017e078c953852b021e4c740078c491502311c6208b6f03a21db41a9840105ee296a1c4c15701ce2e1a05fc387263a52f40078c491582311405f8eb918821abc5b74387801e2a02137c27d04de04a2147c2b9051d0ad62d182b4862b109c18a43858bee08da1b5c00b08a10c86190949286b73e3c0a782211e050d66a17854a868713a423f4341806209ea19fc33f24810cf61e1837e8673003c4b584c707990cde22a856d082a129488843318b16128424d90b6865f03841f84327870212c49ad4291a42e149c148887686470b94452432184a6146a18ec6bd0a0615bc2ec431589d620e4009801509e50a3e01b8747051e4d4a181c411253a173214cc00f015d0a5613e848c845f08bc41e40fd84fa03f2145c27d051503b63be80ec83cf1d7c14a411f823e079a02fc05f086d059e0b382988483165c1d7423b8a82231211bc5a11121089613e880c82ab10940aa402f8b8a00ba059c0c3016507a60078a6082bb113c2258c3a81f3447c31483e481db1be4a3340d18b1a091a065c40d0b2a101a05ccc5f0eea300a03bc1b50dd214544888c9b089a3362024cfed02ba3f2c05c804901f23c4c03b80cb28ee094c1988fbd1f2e3834068890a8197057418e8fca80933fac0ae8fcb03d23fb42d080b9044a3c4c06d803d1c1a3ef412980cb04463e5c8a9804881973fb47de825301963f940ae8fcb28ee195c208841b06fe10549bc8fd30d0a15847d080ed09de0b4435842259fda05747e5822706420cc40d7c42128ed032e7f682251fd618fc0d78fd302ba3f2c21080b9064e3c4c0e78f970c5e032c7418fce844b02e44af41e982ba00ec7e541af817206bc4af8fea835f3fb40ae8fcb084207a40d78f1283d305747e580b9064d073e02785a1044a4dd20ddc7a1118106be7f6815d1f96089c1909477049e175c7d0415da9b6003c0d78f1302ba06bc7898feb044611ac7cb41af835e0c8c7f541af9fd606bc19083311fd906be7f580b9044e2bba05cc0b91e2606ec7e580351fda47bc41b87e1084216840d781f706620ce20ddc01703763e840229379011a3fb420881af08523f4c2fa80b91e2618e444982531f7a0c5405492c91b060cc41908feb0526073c7e7823708662c9a0e7c6d3236506ee0d78fed049e2baa0d7c1af1fd602e4789807780ee08847cb41af8172089c78940b9802e03e47f581af00ba016c7e78f970172088c0ae41af835e3f3c19b80b8835f005c0e740b99f9600ec07c8feb002e18e42dc80b90f3a10443f740b981f23fac111832e80ef03e478981e90172098c0d78fa10c723fb42fb8033066201dc12081bb1f96052c2d6925281733fb411d82a71f7a171c10c82df01da0b4c941801d017207a407c8f131b061914323829309de00cc2d1825303f61f5c3ef87f9106a0e548f78fdd1f9616b422c41af835e03e478982631f423fb40198076835f3fb40d7823b8b8e086417a85ee835f03e4789825704c63e842fb80330e7e093c11d914b0fae07ec15481af02f20cec27741bb84c63e84134826b22be095c6c1834306063ef416884ef03750c0e07c8f130066360c1cc848b06e23fb439f82a90bee093c0fd91e9047501de12785f722be171c6c18301067a09ac134834301da0c0c7de8341091610442118421015e3f9c03b8fca86870b7c4c79335003a10f43718647249d0d062d18d831f7a249c245837106ee0aa4384927903f50cf610c82df01da0c0c1538fbc8677003c70643398b423c4c46088370f5a01d47cb43319b06093c1298fa100c63ef2193c33101f23fac0078327064630b219bc04108d90cc62088fed065e03e47f5863f044602c47e580db02bb03e47f5859d25b2104420e8fcf074a16e42148fed1fa617d48bf843302ba22aa024c42100923e8207cd3491f96003c07c83278822104c1938fd281f309e407c843126923f2c2d4803b1f9e4c2494583bd0c0a3e5a07cd3491f9616a401d93911f9e03e47e9841308660ef4416879122a2392c6c78f971a6a3e8207cd3491f960c740078fed007a023c07c824f04a602a47d08fbd032a180c90b925f10c6149a07cd3491f964e447e78da3001e053c7f2803b0b520ef441687911fda03e47cb91ab096a2ec421a83ed0b7a20c48c283a3007a023c1988fa126f202a421594d1082a2e0a198cd851b0217dc0c48dab0fa21dbc31c86ed1142383444e828709dd03e69a48fcb007616a41de8831230a003c02d86550e8a3e841278dab1b4618e407c432f8b6e3e5a193c03d03650c8e31f8fec86433e5c11285bb1fda45f445987ab00e90c762108fec863316ec1ad4313838244a448f430f8db61a5a002d1510f220144219800507a50c260ce8736859b0a1413d862b04e10b0e2749468833f24cc1ba4019803200940a580d8825b099415340198032003c0eb8163070e00f41e6412184ca09ea05ec53d26d9006617d801903ae0bd405e812d23f1) (ReplayFast.packedGroup 6 0x14bc0b2926b119a1d34a36850b011e4db414092272612102a0c3c43709c252f4007818726da11ea0c3c437241213940c3869905ee05040b54187a97a482421b84e5030e050494e8173001e155449b830714b60a4488783a121cd050614187a525ba0a0c0a0843709ca4fec00781c3059a04ec18d84ed11c9070e2e393b907e9050692d94bd086e13940308787062613843228405241208bc9b28283030e003c1c1826903861fbc0d581408387139411784e109a6003c0e187ef001e0d4499f82a911e90e0e13d82838f0e496c030843709ca52f414183138c521d2c88f844527f61f8a141c43704ea4b74a5e800f027604d20e1cb251642112c5324061886e138490481d700c214bc2ac81c305060f941df86310a5210dca5e81d709c201842ac92090a5e2d240e182dd833209ca148ca5b00910a0e0c68060838710d41ee829102c647f2030d4bd253a10dc09d81d70aca1d443a792dd09c22d240c384e5241252f40078283003a0004030816302ca062c16e83130fce44a42c393a90386124c1a582d1110230942278c44862710dc141806109c2075c000818b027615943a788cd1692061c272920907ba16040ac81c305a20e0a141c43709c252f41ef83e30afe0c4c21b84e107be04ec0eb92dd119a003c492810c830f061c0ce800f086e044408a8873018a233496e8282887b4964043443b806e380221cc03d031a09e221bc00f0f3e160a21ac00107bd109e000921e825704ac13ec77b074d04e6044808b027103e613e80f8867309f419c432384fa0c8a212c27d0f25107e13e8682861f09f4187441d84fa1e62055c27d015504d613e8134825f09f4097441b84fa16320c8c27d032105c613e817083cb09f40f241cb84fa072a104c27d041105d613e8174842709f4109411384fa044a050c27d0141042613e810880cb09f4032417b84fa05ea04dc27d013503a613e80e8882f09f42a8441384fa2262188c27d0621103613e8486847709f411d440584fa1f0a200c27d0a910fd613e87e487e309f43b443ef84fa154a1f5c27d11890e2e13e838a87cb09f43c243e184fa1942079c27d01e5063e13e818e87b709f431343d784fa21f21e8c27d09150f3613e85fa84ef09f413b43c984fa23e21e1c27d0f5d0efe13e88b0827309f409c43bd84fa1ad21ddc27d111d0ed613e8844876309f445243af84fa1eea1d4c27d0b910e6e13e8764800309f4000439584fa111a1c9c27d0a9d0e0613e850e863b09f426e431b84fa135a170c27d08790b7613e84b2859f09f423442bf84fa118215dc27d08b90a4e13e8456852309f41f7427984fa0f32137c27d059d096613e8292828b09f40a2410d84fa0432120c7870a5649da11cc27d111900a613e8028846b09f43bd86f9059d08be68d847083d712941cd41cfa44e09f431b845c82ff19f4024414b84fa052c268810d10320f820a5c1c72881020e00c8372803f09f40bf401b84fa03bc15f81e702961b8c041801b063605fc405801f05c2228a041c14b04ce020a00fc27d0dc60afc0bf880b0df609f415f80ef03ce08bc405893b003d052e15f80ef03ce04fc0a582bf039e0e7c17f414b84fa0b84032858d24be099413786470575020e13e82bf03d609ec04182f3073a003c44c814b04fd073e34f822f0c8a14220dac439036906ce13e8234835f010467440d7893a127c024406d89523c3a01ac0351f5a01b4a6d8fb8816310a40d9406d81ae3edc0588f011f76168c01a8fad0c7e108c02281cf1176093c7cc806d1f6217d40d788af230a185438792a5009106be0588f01039e22ec2e989311f76093c7cc863f0b4645fc11c81ae839f174c05889311f76035c7db84230c7e168c3ed87d9230a1e54094917f04720e4a0d7cfaf056e3e3206bc0d7035e3ec401a8fad001e01140d941af9f7618fc2e980b112623c0401a8fad001e17d420b8893049e3e64022937881af00d42168fac816300d47d680b1085a00d47d6800f01ae02c42088fbb0b4600d47d68fb708523ec42fa863f035e0124387861511721e5445e88a7039e053c7da41cf89320c720d7c035269a3eb206bc22308d63e32058c03525b23eb2039c5a108361fa44564035806a3c042db8f8d1f7601cc7dc8075884201d2039cf8d00e63ebc2de8053016220b43c883810962392c7d880d7006a053c78040d79f6a0fb47d98fbb084211f406b8da3072a0aa433094c50d3a4b3c9ad84ff100d035e7dd824f05223e62058c03b23de3eea03ac63f016101ce01a82791e0100d60398fb901ae4c14417879500d624c45ad82a91f7601d41278f99006a003c0e78f8d04c60fe413f8639048215a438486bb0cf619b402440d79f7601d41278f9900e63ee42d0841b0c223ec42eb8527096e3e3203ac07300d624c40d7407384fa01ac1d9800f1f760ea403a80d704fe0a147cc839d073e093c0d782dd0b8e017c13591bf0c860e549618259055201ca06bc075075201ac0078fbb04fe0a14132826304ce0e741cf8f8d05ba035c15482b481af09f41d980c302f6035c32184ef0ae5035e13e85ab0dba498c22b82bb01ad01d601a8fbb0b4218e43228647084247bc41b88310f5a46140948f99003601d21d4c03500d63eec2d0880523de20c48c2895f0c72191432383a905ba006c7cc8129849e36aa00dc27d0caa098c00d829702510ea63238645100a)) (q (ReplayFast.packedGroup 6 0x1e2417882fd03c2003c0a7813b057e0fc40548411025607043f683b1085a14f40a581c527fa2d2c5758049056614920e2c35101020c84037804f04424dd2095c00f057e02a404dc09b11fd03e6008800f00c202a440a808906364762008c03d0021025632283a6802713243244011812a010c1c184e1008a0054008827507321e2417b82f105fa003c0a5801301f202bc21781c51a36191409592cf0476212a0e2c275042e1e2432481c5163104ae68d92cf123103e600a8789014e0f0408a812b09de03e4064412b85ae1fac5a5401385fa1e2413a814b012a010c1c184e1024a01141788011042e00541cc82f703c2003c00980a708020f0431480f9223e04ac57a8bbd03564d0c11d843e80271e2413a814b008a010c00980ae82973ac4a0e81f4802709d40088217002a1e24012801315ea0714305864927f6346c10481e70a620e040d58bbc80270054009878903e214c40f98313037a157407c865d00d2495c0a541f38f1213bc146813c83e31a642a184ef0e2e04f204ac045008609d41788011042e00541cc878905ee0bf40f0800f012a0184057824127ea476423d8699054210ac017944503e20e8432281d10522248c0818aa283e31a641a888f503a100be0179510812b010c13a82f107320bdc17e81e109ce18cc906928d012a1d9c5ba41e78c920c3c47f41c58c8a0c120cec2531b45066e00783d882db00040a0413d827a0e4a0a1c001247504f614f81dd082504c620e9302810f000404341198c021b0a01fc001027a04c401f800f057e02a2077c0ef0002046209fc4e10df904ce000890c82574e9c277401f84d6007c031823f06e20a1418b864702ea105c17f401f85be07cc00f921c822f0004968411583b6059400081a282231ce457640c7801e04fc059c133044902861568f38812302cc0d0875c805703648ce858f030d000621d82f1005600040b1816c8003045c14a843b05e2045c0078399073e075c01591bd05fa050c0a381330222045401281c1018a031c04883b1033a066c49a9233038a4ae4000812b09a20b940f8402b88760e7c17882fd0732045c088811500c210d406281c105c2015401583e903ce028221dc111022a09ec0628435822e0a52202c62b0bd50eae24284048253168c0944323837e0c8a0c8c00f032105c63a6817083971d5c0e54071879a01c2121c367075502460488242858300ec16040e9838203a20eec01703b906460dc819082e31d640b8410589a604120f2c5ab03c9072e3a781ca8157010c05540e9836e03a220fc41f05a1106e7ed863f1fb10eae8fc801700460eaa050c11301410f1617f81e3127d0c1e0469446830b16bc0c242e5a41218ca0b6c28d225605b2151c8490c363f2425090e681cb1914072407b893201ea141c28305460e6400b82cb0d661dec3c0869885471b7491f4283811e005c676871b01620cdca8a8c42845b4a0c11641af83aa06ba0eec62b0c524fda0d7c771281a232a097c1dd0a72068a05fc3c109dd015e1e5826304f60b9417382df073e0e7420d812f0c110106007933a8017003c1518143008245042bc83c5269a04dc0a4814f035e11b413c805700160b44176841f27da132c216816f02c61cdca798633075a42aa005c46b035e053c151814300820f149a69349060e0a0c21a84ef001602fa21ac73715ee2f5ca3c86cd0e1e529a183c041035e053c0a481370546050c1e2934d0672132c1838bbd017f1ccc08280bf0c650a8e0a1934d05f60bd402091410af201fc15184ef021e2f0a10cc21904ea0bfa1eec6db041e08bc32e82350bdd0c762e284bb26860f7400e92270af219a468d883f0639105636d9365041e17142e18159263a11da205c00f0f0609ca202cb99232213c21f7c39f05090f8e1258ab88333066413188d4823f11d408f426fa3fa09ba1e0c29f0b4e0a8a1d0c2a907410e2e7ba84331ed50e1612787ca8163011405841b381b606ca186c42107090a96007857c8283076c0a04127861a31b404688eb0b0e090c1528ec907160054093839b0e750d761a583c1066d0c2636783090d161a3c1ae43d781ae116a1e0d343097600741f586e109cd0db62c7831c862311ec5cd8405003a049ca4382e8830306049dc42e387ae0dfa170c08905290b1e17082d0858b168c3a3870f10a90b06019948e854349dc273427d84fa1a62136c5a507810986046930284bf0b04032865e8313461c0c440818102097a05ec00f0179042626083ee817b02f41b08285004602f442983610e521acc33182c50546191418840bd8cc60b1401188530549008e05e866306de0d9c15282a1003a008c394872306da1f54171810902260b34136840b1241090e1328242817b198c130869307c60a940af82c703ae02f40d1440b8c52033a1f1c163257a0984349857703ae497c30e865e84c30364951425584ae09841ae40d98dba095406c43df81c610ea001c0031a550c2639487230289066e0cd8308866f105422a833703d63f7a0f8c1f10f1d0a56099813f05290d261a48c02877f0f441bb43a182f613ba072c5ab052603921c1c1e126510cc613785ec805313e40144313a7f6346c06184710b564b3ca5881e4803f384c135801e860f00d448d849485070cc401a41c38f7e05aa0c3d4bb233905060b1835f034501860a0843709ca17bc0a08061086e1384a5e800f030e) (q (ReplayFast.packedGroup 6 0x60e01a9177106e1f1c254800f21720ae467c81b1040a09820bbd47702ee2d6a0bec28b006905de0d8804f816a0aa401a82ab057203a485d8663009e4dcc1cd404f857242ec0f782a9009d05c616f83ca809f013c92f83db25a5013e332808d04be0e7402783b7048e0a041da854b0cd9013e12f80b5006a02342d1825704c6401c0b89355032e424442993030842516c6ae8f4d0376013a0b8c25f011a42cc21181712122511c2d780231a0905c6859808d076612941dc882d227605c42179217009e15740eb8852809f2b9484d82d3053608342f3804f1e9905c69b6936728b63d34169893882d3198c92f857707b61a6a0aec3a907fd05668f390b9036203c61318297013901ee0c488c6808f479c02390b92122108403d909b02b2000407841598552368c3ad81b081e3010c0a39121109a42b4078906d0756429a03dc421279a0adc13481b11b460aa414a4047808e4f7400590b9008e03740a390ad254a1cdc03d90ba8107005c0488082824f0924166411b873e0bdc178860a80c7018c0938214822700f4046802504ca10943db818d259903f6012885d2502352a06bc00101f9032e15493fc80db31841a48b7480cf0bf43fd405f83ae0ebc1f24053867e00d200fc0d700a60cdc7c9811b044e01b400f85c722be017c03380cb243a539c13188f7031e03560078d4a8197019c19b82e7258a0bbc19e82590bdd019e2e3805f06fe0cdc033811301960b9c96280d504d60e24188801d09ea11040e740cb80ce044c1bf921d29ce09ac00e80d507d61b4c1c182fe80cf171c323864501aa0b9c3698218803f046c113806d05460cdc2e893cd239a44bc9dc80cb00be019c00b870d05da007c32182531695007e0c7801e80cf044c2e8805f0436019c408837f066e05140b8814b873a05aa08dc1591ec23c0c2508f588227003c1f740d7829e044a06ac37f066e0aec0a284f703bd01b630680d70b7d014e0fe822100a601b406a811386fe0cdc0a4803d067103567ac8f7f11e101b61a88223044207f40a7835b03560b047ae88f10dce129c7ad895f0442088c7ae831d1ea616f41d28f5f0c8a191c15d806d08fa11e49ad8f3b09d23d540a586530bea10cc08d406d8442088c7ae8647063a3d4c2de81fd096212f412c84f728d23cec036830101aa47ec13785ec81ab1c948d58f4110861f848d2406d874a15ec06a85f70bea1ff41588f551082358c21881cc80a7035c111822103fa01b4029895f054610840078e0d01ae0572029c03b01ae088431c86450c8e014c1bf82a302b20aec21091ef1062461409483d7072a044c0aec6430e660672089c37f066e04b40898149084a0b8c26284c680a700ec0f5822103fa053c0d582bb063a05742548f111e1a3c1421091ef0b7a014c31d882d08661e441938f0682bb00ec7b58f891f0616f4029842123de18ec416838b0f220c9a036c60d029e01b4483415981ae1fda0a8c0bb02c60cb2014c02908fd03be02380ee827301549ef409d811a0272092c41d264d0276332827b013a0e7c0a240138f12004a082c29d1046237c0b4410182724c0a03cc0790201032e1aa80d70ce5025636e8095001e142449b92ce812b00540128094802b032c1658055001e009436e80150b5619c42e993fb0bda0c4c2e287ff041618cc62f8151150d032e36e85ab254616ac02a86dd05fe048c20140958dba16ac0ac93a9012a17a200ac01501961b6c1178105085e023c0924151a992300a092c0cb0db616ac2f7871100aa054413d40cb841e1b6c0ac86db019617bc10786db0b8216149fd85810412191c09240cb841e16142c086db27f621ac2d585ef064a08d40654015a54a105400a83dc82a300941b693fb0ef616ac04a81e510d60cc411a842f26121c020a5d49702ed04de16382fe82570bac20f4125a4ee0322082c72d062503fe1a68b7681f30d5c0c181ad01fe49a4035932881cb003c43f40d1801e118a05ac001018d02ce0a387fe8153057406040a3802209ea04dc05504f5025632380e4812305f4012809501b21de42f185e50121025606c88650c560a9c1ac408183c61384994407f9622298c2268b1a80ab004400081e1001e02ca008c27507321e2417b82f103c2015404a85d3010201fc0088649297618949a594328023020404a80a304ea0e640f0801102a2026c3b34011810202542e980a300220e6417e800f026e25ac05481050ecd02a603484ce8137174c17e81e1024a04dc19182510f81020604a80a300aa004413a83990f120bc40f0814f02764a942e98639292a1924312825b01a20204128806f064200ec3ee407f801e157432f807f2519025605480a303de2c64054805505ee0e643c482fd0136025415540a985ee2bd417e82f7178e028c02a867104ea0e64178800f14da2eac5ce86a3016a07fc05486c111b623743f888031152233c12e82d90e8608a4126822b049e0a1c5d7871924ae2f22054c2f705fa2f1c007876d17922f0c9fa8061015d028e5ba8789231201545ba82f700220784007813b27624fd41f8409b84ea0bdc17882fd03c2003c2ae865f03ba4fdc13e951080ab03e417b827507320bc40f0800f0152015405781910135015605480f905ee00441cc82f105fa078400780550262214c40a91670cd623fa02ac00f004a2094043827902c6028c02a40a981f20bdc00882750732) (ReplayFast.packedGroup 6 0x3d2c251826d0e1e20cc03d88a71e520df479c801b006a0ae447384910ad615c4325864d0c9e3d1c0aa80fb0c8218f4001834300950036003800b1e823d3c21080951ea216a401d83a3002e10ac7a28023048a0234009802b118e3c5c416883722a21f1c3f080b5006a0ae43a3802d1e72042c00680e307ee0b0c7a3402d8ff203842da8653040e2ba2011c42119f202d401a4017800e002c7a08f4f084202547a88c2500271274254817d1e91002ea6d8007800e002c0098069002e00147a7863f0b3a01149bc8665060e00540588143082210b443281731e8a00d47a585f50046479c131809c80470b147a885af26de3d1c49782a9055a39c479c4013802e0014003800b1e9e18fc5bb8045011a4de418380b1028600ac208842d1e8a00d43f691e71e2e3d2c2fa8037058a02dc7a8801318da161c1ed831905524aea009c163002649c40978076802f005c0028f4f0c7e2ddc00b80051e9e18fc015802280173d3c7a0800500ea3c5c0158f410076001403a8f17084218fc00381c9046d001e0028f29000e3d0401d8f4f00de18fc18640079e9e06a4002859d1e52091431f83cf000e17dc30c88b711721e547a8802d006616e47a187f9225e47341698f39001645641c240338bba0012016c59d0bee186445f87e1112a00d435e81471e91001e002859d0bee186445c8795117e1f848f38f1723024f8c71d85bb006a001c11e85d90cea364c7a8400b9ea20aa400582af05723ce401a82df02f2000497d83c716aa3d2ca798737075900ae07882448017002c0158f51028e0614050803480570aa400582b9055e00d40778f38802b00ac00a877b002e02bc6a58537005a4a142a58b750cca12e458c822d054e0942016c02b002e005405785310a6e1444012809b0c5609d45ba8c03158a31541a3815706ae09dc05c402b80aa1dec00a81a1237a482429e802504f618ac942827701924fec8dd8738802b0054919803d0e6d005600a8017015e005c00a877b004a090c01582a7032a062c1b7936d0c5600fc167861d024609a41748033248d005600a818729b6005439b80b5054e467419a877b0e0600b421793090ec617441418419069607446214015802a00e4153837a807f015417f403d812a152a01cc09510e900ce3bd8015250a0a9a016c73d085d009e62a8c430a2a318200ecc5d00c2009c17d8ac7003a009c1cc8c05188a00945e2837906e2034c62b852d01da05bc93880bd0612149c11f4027803a00b4013806123a5009e9048ac7005a2f146228033180a034c62b852d0166009c4898a88804f318c00e832b180a0a7441387b90f9a31140168bc50206009c8118c4f00d60202019c399003900b600e8c4505960bdc602944f005a0dbc1b280ed158e315c5f58b770a2e039a016c061003a318c6228c6506560bdc602829d104222a441387cd1046237ca278ac70a4601e400784d309aa078c54480f9189d007600e82f701ca301200ec01d158e018462e401d978a03fc00e4023a3ce2c6a00ecbc502e6311408180c70069004e8fc836700461cda004c0db020100160098009000a002c84885a9001e04c43f9816b217209fc01f81730822076c0d8804f04ca00d401c814f217642b412f849f065e41b2009c009000a00f4005800f217206c4046937922ce004c089827a8013001401e800b212200ec007801d001218e403490b9084208dc2fb904126f2459c089809c803b00fc0024009800a002c84880350aae42ec0a790b9215a108424f8da312020aa400481690296097a004c0050016424401d90b923de20b43c884211b460aa401a814f215a127c48090410012426c1b585b7214e0fb48034009a17217dc0048005029e002c8488035215a127c0078901003a00ec8f7882d083a00f42d480c300ba473401690070292074407d80f3214e06d485080730e3a0214100820308cd0076002800b212242e42108c2480130014005909107aa1f7c41a803b23de42e2002d0b90012479c00e8005001e011401981b104fe0a140589379060e1ce437585e08067007402c800923ce001458d800f03d21134088827e801300742d180051e9a00cc00780471636454c82081b10bee07dc3eb914b22a200248d4844f089a01f2023c047006a056400e85a3000a3d34019800f22a6410402b81fb0fae452c8a8805100fa0c0c2118107216605cc18a83df214d01f60078d8f02e1015e01a82a905560ae416f8179217603dc682405180b24284456843304ae4f3484d401d8b463d348488421118205dc4168837106205648f3914b0f221f848c2823100ae41042fb8129001200742268480803b42448f3805121360f4c2d98047055600e416f82d5217600742ae4051a3ce47340c4400980a200242e8909a80af4244210817723ce0e44002cf4d006618e485c85a3000a424421088c102ee20c40ac91e7230a08dc6d585f307f24102002d0b9001e00142fa8170800b003c85c8183031e3d34002863900ae013c03e8263056a401a02bcf4d1126015c8f3418f800a42e431c8f4d006641040d885f7070a224c0c4c047055501f6007807d060d001685c800502b206c433286490f0e2c62002c00f2172060c002817181624282002d0b90b4618e47a685f5231e224c45b91e702e24734820909b010a00120c1c0b1060500e601a818322ee20dc3f085a500720ae467c815903f1)))) (q (q (ReplayFast.packedGroup 6 0x2c054405380160242003c00b000d0076005801c809f002c622404d801601fa025c00b01a1011e005840a8047002c01140458016066a020c00b00dd00ee005806a806b002c19d403380160102017c00b190500b600585ee8053002c3858093012e04340c080a104e5005600587270a5a14dc06c84370ab61c849698d1f080e1f8c086818105b9004e0058272801f05ac005c00f00160492008c3c90255003e00894db00aa00cc0058035029a003c022803501ae00443228647012a0e843738d1b09a6174c00a80690026011c0e880290075004e5e1806d05da0f9a007c02f008a004401a86e71a36035c04a80150372004c023802d001e020414c852b03a211e401dc1a700a500b604481c704ea00ec01680728027004401a86e709a600546308c5f0eda174c02a800f0026300c1cb86c5104619ec46f8bc302b60bb45f2402f809600d4008802f0066191406b809501d61114215835d1885012e02a821e805f00cc0088647006a035c93b8081085600ba022c00b0732011415e82a70022191c322809d065600d437380d709a602542e9801506ee01a402581c10372071c0968269019a109c10883290eae228c1c084d1009e015c601804d1611015e02b81d303aa003202bc38f1046237c363815b0d422f8a027cb1d18be01360d581d0809700443238645006a005418d80d507320ddc1538871062e00de03a8270806b01543cf8b19006a00dc022c01500160de201bc011012a00d4a6d82c9003d00d605a879f00220254a6d80350c86310a01ac00f002a167a008c0110067002c14c401180aa1e9458c801500aa002ca5d80330022011421692f900fa026c02783ad11a60372008c033006e015405a801500220bec00582ed0596007c2698c4318c2317c6018be5113e2b12019c01500aa002c0d34025844e0012008c00b00aa005405d801500aa0de401282ff05a600440a380330c7200d400180050b3a026401b8b1d0096384c2778af48097402c07a828e806f00141138002804b004402a801505ea1394144886504b6002c05d82a709bd0046019881b00aa004414c80b500aa0044906803329760f1400a80bb006e10b4214850d075a009201bcb19003f007c6214033802a019c34c402da5920352015cb7716da1134016401b803a01bc227800d003600ac22f84ab10ce21b443787cf023a069401982f1006d011e95385ee806310dc00080aa804f04240a24011800210f2007c16b0017002c0d0800b03ae01e400782fb0016023428880010022018401380c91786300c6308533068a315437783750cfe310a013c781000208cc314911f088a1b9c906805e801f075c007800b00f20634030802701920bb40008011163209ec06688d52612017c18d83af0c660292013c00f004e000401a800b0a6614f420882a90a22004403080a7085a00645ba8c6104f6048406281670642037c601804d033d009e005853d00020044030806c801f002c0008011001e14cc29e851100c201b4012cbc318be300c62a81ed18c1006602b83f4801f0004008925900c2032400580010022087c1fa400b8002004403080190016045c00a802505ea00c40b08165002a1fb49fd8d1b0e0e0964173800e804b0004005801900c2075c012878105f604f4013809511fd009e005801500c200c2012c02500020044005811702be005400c80610c5600c404a8647026d009600080a280170094030800b002a012a005c02500c20dbc005809d0366015c04340258032075c01282ed05f64fec636809d031606cca6d809f014e015c109808727b20bec9fd82bd05da0004008806104f60d042028047081d009600c8001002200541b94019800200440eb801902c624340d1809d013e029c02b802505fe09ec090826911b20312005c0010022012c0a7813b00620af40eb813305f6027400580a71106011c013827b04d23c8458c4047823e139a018c0010022012c0eb813305f60bb408b87ed02a60ccc00087bf04f61d4401880c918be2dd46018c6117ca2fb41fe80a70d461bc440f804705b6203c143830b05a208a43388271020a016c269920c80970004008804b0656054408b404b8096027402b83d1014e0004008837301060bfca5d87bf04f6018c1fd80c48097000408b81650fda00440eb8bc30f7e09ec3a8878105fe012c03282df04e1012e01386208027012c009407b85fa139a009c01300f502a6179816a8047008c00e409191aa0102009c1d5002501d620b83ba8047024403a84490045028612a8270813b0cec153862b0732027414482fb02e9027604e82a70fe60e6414c818b0002065405080cd0191028618d861d087a0d8c01880c8813b0cec0ec8298801f003c0934007801e001a04dc00f01f9024600780a880ff003c03f408d801e0242042c00f0f6901f6007830680f7003c1f14025804a1eda03cc00f087101de012823880eb003c0604073801e04d2037c00f120901ae00786a480d3003c429405d801e089202bc02510490146007879a809f003c40a404b801e092a023c0250b2100fe007936c807b003c056403b801e033a01cc00f14d900de0078a788067003c539402d801e29a2015c00f1509008e0078a7e8037003c5414017801e2a2a009c00f14bd00360078a5c801700541df400783a2311447e8c248007342400385d300163d0401d85a91e9e108404a8f51001a) (ReplayFast.packedGroup 5 0xbdc008800f0006005434482fd003203540de821c80330184019401585e2003a008c00f002602d4000826b04d200d41cf839d0021000e001800f002610ac46685d705e2014a008c3a10022006a001c5d7001e004c135826900060e7c047829900a2204401b801507c1000e00c801304d2003c001829907a20da402583f327710066009826904d6003c00182a507320ed41ce86cf016a01c40478299021a13ec91b4003811e0a640288059000600b42d8800f07320e7c4088013079a0f841358077002b13ec08a400b85fa003a001c08f007a010c14c803f0bae0154001801b013a02fa001c2f9001d000600080d70005002617b801a8007004c000800303b6058c0a08009001618d406693090e72064c1fa81cb081a130c03d400b800605040118009804210ac014400380160a6400192750002002401a8139002a1ce421588cd075a2dd479080f10fd5002e14c80030e7210ac4668b1880070134000800301aa53b401a921f00120e741cf83bd00320944005401980620c7c1e140038002002401a8015261201340058005003a000c0428353089a2afa001c0030066005c0168024800300040b181b7037e0174045932724190006000812500d20bdc0f082f1016a006c00c803509de19ac332811a80330bdc17e802a800300540ed835f02da000400f82f7003601841cf815d0cca00c41d08019084a025458c802f284100c61328012803f0bdc1af92d70e9a004c3ac889b000205b40ed817b019a00c404a91d916320324216801e80630bf41af92d70e9a076c3ac889b02f600548b28013019a09a400d8699163200ec5ba8c61069e51e2015c699002b00341b086fb23ea004c3bf8731002a00a639c80328043058c1af8001025d006e5e1801d0036043c5e3401b80722f0c22787730d7600340158bbb177200145df8eb90d422f040148bb323b21bac2698aaf177a296c8ee8021110a36b446f801a80571aec5dd844f17723ae45e080290d522eca014c00d000a0e3403080bb155e147452d81ae803718fc35f401789ca4762006d31d086e043c014800d003a113c00b400d8efa49dc2968511027e00c401484d30056482400e844f0082003433e8103003500c60278029089e0e1a014c1e30efa1594296802b2412043c09f8031005a309402b8029177205fc6174057a98a309400e80291852309c22f841a808b0014307801c800b003c00e8b1f05fa319c2ea813905ee2f24630806115920e64002834d16f500ae17b800e802b10ac00a804480532af461281031771005604a85370a5a1c8439384370ab60054349868d005210240e1801305d60662005c00b0055006e005801a80ab)) (q (ReplayFast.packedGroup 2 0x60078005001a000c01987630e72000490b4005808a0054002400b801e0bc4007826704ca002c35d831b073e0bdc0a3811901d2006c27782930022009c023400b801600340028045001e005c58e80158732006400194a705ee005200cc139001d002e0058c5e802b0d3c00d4011801a139434c4003801e) (q (ReplayFast.packedGroup 1 0x2dd48ec8b75000a003c0a38017001a01840018aa9019601240818006800b0024007400385520042000c0130002003c0018399009a2c643b1800b23b1) (ReplayFast.packedGroup 0 0x1001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33763 : (runProg 6 (evenMask 217) (s33763,get4 s33763 0) p33763).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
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
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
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
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5923 := (m.poolC false [36] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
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
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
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
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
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
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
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
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h36 h40 h48 h70 h76 h82 h84 h86 h88 h92 h100 h104 h106 h118
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u28 := (R u92 Z1394 92)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s33763 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3563,Z7331,(R u1 Z3 1)⟩,⟨Z923,(R (R Z4556 u36 36) u100 100),Z923,Z923⟩,⟨Z1905,(R (R Z5712 u36 36) u100 100),Z1905,Z1905⟩,⟨(R u113 Z2744 113),Z6418,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z194,Z3733,Z7629,Z194⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R (R Z4861 u36 36) u100 100) u106 106),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2135,Z5810,Z2135,Z2135⟩,⟨Z2986,Z6588,Z2986,Z2986⟩⟩,⟨⟨Z469,Z3886,(R Z7817 u118 118),Z469⟩,⟨Z1447,(R Z5247 u84 84),Z1447,Z1447⟩,⟨Z2339,Z5970,Z2339,Z2339⟩,⟨(R u127 Z3164 127),Z6737,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z695 u6 6),(R Z4304 u86 86),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5396 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2531 113),Z6165,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3295 127),(R Z6879 u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3615,Z7389,(R u65 Z27 65)⟩,⟨(R u18 Z973 18),(R Z4606 u48 48),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨(R u40 Z1936 40),(R Z5749 u48 48),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u63 Z2815 63),Z6495,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u70 Z284 70),Z3773,Z7709,(R u70 Z284 70)⟩,⟨Z1283,(R Z5062 u84 84),Z1283,Z1283⟩,⟨Z2152,Z5831,Z2152,Z2152⟩,⟨(R u63 Z3024 63),(R Z6623 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4138,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1494,(R (R Z5278 u84 84) u106 106),Z1494,Z1494⟩,⟨Z2366,Z6011,Z2366,Z2366⟩,⟨Z3209,Z6775,Z3209,Z3209⟩⟩,⟨⟨(R u70 Z717 70),(R Z4396 u106 106),(R u70 Z717 70),(R u70 Z717 70)⟩,⟨Z1659,(R Z5436 u106 106),Z1659,Z1659⟩,⟨(R u49 Z2547 49),Z6272,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3328,Z7081,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3649,Z7441,(R u65 Z65 65)⟩,⟨Z1063,Z4676,Z1063,Z1063⟩,⟨(R Z2025 u104 104),(R (R (R Z5769 u36 36) u100 100) u106 106),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u40 Z2873 40),(R Z6526 u118 118),(R u40 Z2873 40),(R u40 Z2873 40)⟩⟩,⟨⟨(R u79 Z334 79),Z3823,(R Z7739 u118 118),(R u79 Z334 79)⟩,⟨(R u92 Z1318 92),(R (R (R Z5150 u36 36) u100 100) u106 106),(R u92 Z1318 92),(R u92 Z1318 92)⟩,⟨Z2223,(R (R Z5849 u48 48) u106 106),Z2223,Z2223⟩,⟨(R Z3093 u28 28),Z6669,(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨(R u76 Z604 76),(R Z4202 u84 84),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1511,(R (R Z5320 u86 86) u106 106),Z1511,Z1511⟩,⟨(R Z2396 u106 106),Z6111,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u63 Z3237 63),Z6829,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4456 u48 48),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1737,(R (R Z5546 u36 36) u100 100),Z1737,Z1737⟩,⟨(R u113 Z2621 113),Z6308,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3413,Z7131,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3701,(R Z7484 u118 118),(R u65 Z127 65)⟩,⟨(R Z1154 u24 24),(R (R Z4768 u84 84) u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2086,(R (R (R Z5785 u36 36) u48 48) u100 100),Z2086,Z2086⟩,⟨(R u113 Z2946 113),Z6554,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3861,Z7765,(R u1 Z414 1)⟩,⟨(R u92 Z1370 92),(R Z5183 u48 48),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R u76 Z2275 76),(R Z5870 u48 48),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3114,Z6691,Z3114,Z3114⟩⟩,⟨⟨(R u79 Z646 79),(R Z4258 u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1530,(R Z5358 u86 86),Z1530,Z1530⟩,⟨(R Z2502 u104 104),Z6140,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u127 Z3258 127),Z6847,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4498 u48 48),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R Z1814 u100 100),(R (R (R Z5610 u36 36) u100 100) u106 106),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2673 u36 36),Z6336,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3496,Z7164,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3577,(R Z7351 u118 118),(R u1 Z8 1)⟩,⟨Z934,(R (R Z4568 u36 36) u100 100),Z934,Z934⟩,⟨Z1919,Z5719,Z1919,Z1919⟩,⟨Z2757,Z6430,Z2757,Z2757⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3742,Z7689,(R u70 (R u65 Z221 65) 70)⟩,⟨Z1236,(R (R Z4865 u36 36) u100 100),Z1236,Z1236⟩,⟨Z2140,(R Z5817 u106 106),Z2140,Z2140⟩,⟨Z2991,Z6599,Z2991,Z2991⟩⟩,⟨⟨(R Z482 u12 12),(R (R Z4010 u36 36) u100 100),Z7839,(R Z482 u12 12)⟩,⟨Z1470,(R (R (R Z5258 u36 36) u84 84) u100 100),Z1470,Z1470⟩,⟨Z2343,Z5985,Z2343,Z2343⟩,⟨Z3177,Z6742,Z3177,Z3177⟩⟩,⟨⟨Z703,Z4316,Z703,Z703⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5404 u48 48) u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2535 113),Z6234,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3299 127),(R Z6883 u118 118),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3619,Z7394,(R u65 Z31 65)⟩,⟨Z1023,(R Z4624 u106 106),Z1023,Z1023⟩,⟨(R u70 Z1957 70),(R (R Z5756 u36 36) u100 100),(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨(R u127 Z2840 127),Z6504,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R u70 Z294 70) u86 86),Z3792,Z7722,(R (R u70 Z294 70) u86 86)⟩,⟨Z1288,(R (R (R Z5078 u36 36) u86 86) u100 100),Z1288,Z1288⟩,⟨Z2156,Z5836,Z2156,Z2156⟩,⟨(R u127 Z3049 127),Z6628,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4152 u36 36) u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1499,(R (R Z5293 u84 84) u106 106),Z1499,Z1499⟩,⟨(R Z2372 u48 48),Z6018,(R Z2372 u48 48),(R Z2372 u48 48)⟩,⟨Z3216,Z6782,Z3216,Z3216⟩⟩,⟨⟨(R u15 Z730 15),Z4410,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5509,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6280,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3353,Z7104,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z88,Z3665,Z7450,Z88⟩,⟨(R Z1074 u86 86),(R Z4696 u48 48),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u40 Z2033 40),(R (R (R Z5773 u36 36) u100 100) u106 106),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R (R Z2906 u104 104) u118 118),Z6532,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u79 Z343 79),Z3831,Z7745,(R u79 Z343 79)⟩,⟨(R u92 Z1326 92),(R (R Z5156 u36 36) u100 100),(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨Z2236,Z5855,Z2236,Z2236⟩,⟨(R Z3097 u28 28),Z6674,(R Z3097 u28 28),(R Z3097 u28 28)⟩⟩,⟨⟨(R u92 (R u76 Z608 76) 92),(R (R (R Z4214 u36 36) u84 84) u100 100),(R u92 (R u76 Z608 76) 92),(R u92 (R u76 Z608 76) 92)⟩,⟨Z1515,(R Z5329 u86 86),Z1515,Z1515⟩,⟨Z2401,Z6120,Z2401,Z2401⟩,⟨(R u63 Z3244 63),Z6834,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z752 79),Z4468,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R Z5550 u36 36) u100 100),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u113 Z2632 113),Z6314,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3452,(R Z7135 u118 118),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z139,Z3710,Z7583,Z139⟩,⟨(R u88 Z1161 88),(R (R (R Z4789 u36 36) u86 86) u100 100),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2104,(R Z5789 u106 106),Z2104,Z2104⟩,⟨(R u113 Z2955 113),Z6560,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z429,Z3868,Z7783,Z429⟩,⟨Z1393,(R (R Z5196 u84 84) u86 86),Z1393,Z1393⟩,⟨Z2295,Z5895,Z2295,Z2295⟩,⟨Z3118,Z6698,Z3118,Z3118⟩⟩,⟨⟨(R u79 Z657 79),(R Z4270 u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1538,(R Z5372 u86 86),Z1538,Z1538⟩,⟨(R u49 Z2509 49),Z6150,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3263 127),(R Z6854 u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4512,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1873,(R Z5659 u48 48),Z1873,Z1873⟩,⟨(R Z2695 u84 84),(R Z6342 u118 118),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3517,(R Z7170 u118 118),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3591,Z7359,(R u65 Z19 65)⟩,⟨(R Z941 u17 17),(R (R Z4578 u36 36) u100 100),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z1924,Z5731,Z1924,Z1924⟩,⟨Z2769,Z6438,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z232 65),Z3747,Z7694,(R u65 Z232 65)⟩,⟨(R Z1257 u17 17),(R (R Z4885 u48 48) u106 106),(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨Z2144,(R Z5822 u106 106),Z2144,Z2144⟩,⟨Z3004,Z6610,Z3004,Z3004⟩⟩,⟨⟨(R u76 Z486 76),(R Z4034 u48 48),Z7845,(R u76 Z486 76)⟩,⟨Z1480,(R (R (R Z5269 u36 36) u84 84) u100 100),Z1480,Z1480⟩,⟨Z2348,Z5992,Z2348,Z2348⟩,⟨Z3195,(R Z6746 u118 118),Z3195,Z3195⟩⟩,⟨⟨(R u70 Z708 70),(R Z4344 u106 106),(R u70 Z708 70),(R u70 Z708 70)⟩,⟨(R (R Z1628 u24 24) u28 28),(R Z5411 u86 86),(R (R Z1628 u24 24) u28 28),(R (R Z1628 u24 24) u28 28)⟩,⟨(R u113 Z2539 113),Z6252,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3318,Z7062,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3635,Z7412,(R u1 Z37 1)⟩,⟨Z1031,Z4648,Z1031,Z1031⟩,⟨Z1977,(R (R Z5760 u36 36) u100 100),Z1977,Z1977⟩,⟨(R u127 Z2849 127),Z6514,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R u70 Z298 70) u86 86),Z3797,Z7726,(R (R u70 Z298 70) u86 86)⟩,⟨Z1298,(R Z5111 u48 48),Z1298,Z1298⟩,⟨Z2189,(R Z5840 u106 106),Z2189,Z2189⟩,⟨(R u127 Z3057 127),Z6658,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4174 u48 48),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1503,(R Z5298 u84 84),Z1503,Z1503⟩,⟨Z2382,(R Z6024 u118 118),Z2382,Z2382⟩,⟨(R Z3225 u118 118),Z6789,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u15 Z737 15),Z4422,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5525 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z6287 u118 118),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3365,Z7120,Z3365,Z3365⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3689,Z7458,(R u1 Z92 1)⟩,⟨Z1085,(R Z4710 u48 48),Z1085,Z1085⟩,⟨(R (R u40 (R Z2051 u36 36) 40) u48 48),(R (R Z5777 u36 36) u100 100),(R (R u40 (R Z2051 u36 36) 40) u48 48),(R (R u40 (R Z2051 u36 36) 40) u48 48)⟩,⟨(R u49 Z2920 49),Z6539,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z353,Z3842,Z7755,Z353⟩,⟨(R Z1339 u82 82),Z5166,(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2241,(R Z5859 u48 48),Z2241,Z2241⟩,⟨Z3105,Z6680,Z3105,Z3105⟩⟩,⟨⟨(R u76 Z613 76),(R (R Z4228 u84 84) u106 106),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z1519,(R Z5340 u86 86),Z1519,Z1519⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6130,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3250 127),Z6838,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4478,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1787 u36 36),(R Z5562 u48 48),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2636 113),Z6320,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3463,Z7146,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3718,Z7587,(R (R Z163 u12 12) u36 36)⟩,⟨Z1181,(R Z4822 u48 48),Z1181,Z1181⟩,⟨Z2109,Z5795,Z2109,Z2109⟩,⟨Z2965,Z6566,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z441 65),Z3876,(R Z7794 u118 118),(R u65 Z441 65)⟩,⟨(R u92 (R u76 Z1426 76) 92),(R (R (R Z5212 u36 36) u84 84) u100 100),(R u92 (R u76 Z1426 76) 92),(R u92 (R u76 Z1426 76) 92)⟩,⟨Z2319,Z5931,Z2319,Z2319⟩,⟨(R u63 Z3128 63),(R Z6704 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z669,(R Z4280 u86 86),Z669,Z669⟩,⟨(R Z1547 u86 86),(R (R (R Z5376 u36 36) u86 86) u100 100),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u49 Z2518 49),Z6155,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3268 63),Z6860,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u18 Z876 18),Z4524,(R u18 Z876 18),(R u18 Z876 18)⟩,⟨Z1892,(R Z5683 u48 48),Z1892,Z1892⟩,⟨(R (R Z2699 u84 84) u100 100),Z6347,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3536,Z7296,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3596,(R Z7368 u118 118),(R u65 Z23 65)⟩,⟨(R Z965 u84 84),Z4592,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1929,(R Z5739 u48 48),Z1929,Z1929⟩,⟨Z2776,(R Z6444 u118 118),Z2776,Z2776⟩⟩,⟨⟨(R u65 Z239 65),Z3765,Z7700,(R u65 Z239 65)⟩,⟨Z1267,Z4893,Z1267,Z1267⟩,⟨Z2148,Z5827,Z2148,Z2148⟩,⟨(R Z3014 u106 106),Z6616,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4122 u84 84),(R Z7851 u118 118),(R Z510 u106 106)⟩,⟨Z1490,(R (R (R (R Z5273 u36 36) u48 48) u84 84) u100 100),Z1490,Z1490⟩,⟨Z2356,Z6000,Z2356,Z2356⟩,⟨Z3199,Z6769,Z3199,Z3199⟩⟩,⟨⟨Z713,Z4374,Z713,Z713⟩,⟨(R u92 (R u88 Z1643 88) 92),Z5418,(R u92 (R u88 Z1643 88) 92),(R u92 (R u88 Z1643 88) 92)⟩,⟨(R u49 Z2543 49),Z6260,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3324,Z7071,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3642,Z7435,(R u1 Z44 1)⟩,⟨(R Z1044 u17 17),(R (R Z4660 u48 48) u106 106),(R Z1044 u17 17),(R Z1044 u17 17)⟩,⟨Z2016,(R (R (R Z5764 u36 36) u48 48) u100 100),Z2016,Z2016⟩,⟨Z2859,Z6520,Z2859,Z2859⟩⟩,⟨⟨(R u15 Z314 15),Z3811,(R Z7730 u118 118),(R u15 Z314 15)⟩,⟨(R u18 Z1308 18),(R Z5144 u48 48),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2214,(R Z5844 u106 106),Z2214,Z2214⟩,⟨Z3068,Z6664,Z3068,Z3068⟩⟩,⟨⟨(R u76 Z600 76),Z4188,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1507,(R (R Z5309 u48 48) u84 84),Z1507,Z1507⟩,⟨Z2389,Z6106,Z2389,Z2389⟩,⟨(R Z3229 u118 118),Z6807,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4444 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1733 u36 36),(R (R Z5542 u36 36) u100 100),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2597 49),Z6292,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3397,Z7125,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3694,Z7478,(R u65 Z116 65)⟩,⟨Z1141,Z4728,Z1141,Z1141⟩,⟨(R (R u40 (R Z2055 u36 36) 40) u48 48),(R (R Z5781 u36 36) u100 100),(R (R u40 (R Z2055 u36 36) 40) u48 48),(R (R u40 (R Z2055 u36 36) 40) u48 48)⟩,⟨(R u49 Z2932 49),Z6548,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u70 Z390 70),Z3854,Z7760,(R u70 Z390 70)⟩,⟨(R Z1363 u28 28),(R (R Z5174 u48 48) u106 106),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R (R Z2264 u12 12) u36 36) u48 48),(R Z5863 u48 48),(R (R (R Z2264 u12 12) u36 36) u48 48),(R (R (R Z2264 u12 12) u36 36) u48 48)⟩,⟨(R u92 Z3110 92),Z6686,(R u92 Z3110 92),(R u92 Z3110 92)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4240 u48 48) u84 84),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1525,(R Z5350 u86 86),Z1525,Z1525⟩,⟨Z2492,Z6135,Z2492,Z2492⟩,⟨(R u127 Z3254 127),Z6843,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z786 79),(R Z4486 u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1808,(R Z5577 u48 48),Z1808,Z1808⟩,⟨Z2669,Z6330,Z2669,Z2669⟩,⟨Z3489,Z7160,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z3726,Z7604,(R (R Z167 u12 12) u36 36)⟩,⟨(R u88 Z1228 88),(R (R Z4849 u36 36) u100 100),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z2130 u106 106),Z5802,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2977,Z6572,Z2977,Z2977⟩⟩,⟨⟨(R u65 Z450 65),Z3881,(R Z7813 u118 118),(R u65 Z450 65)⟩,⟨(R u92 Z1433 92),(R Z5229 u84 84),(R u92 Z1433 92),(R u92 Z1433 92)⟩,⟨Z2328,Z5958,Z2328,Z2328⟩,⟨(R u127 Z3153 127),(R Z6711 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z690,(R (R Z4298 u48 48) u86 86),Z690,Z690⟩,⟨(R Z1552 u86 86),(R (R (R Z5380 u36 36) u86 86) u100 100),(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R u113 Z2527 113),Z6160,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3291 127),Z6873,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u18 (R Z888 u17 17) 18),Z4543,(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨Z1897,(R Z5704 u48 48),Z1897,Z1897⟩,⟨(R u49 Z2719 49),Z6410,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3553,Z7304,Z3553,Z3553⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3572,Z7343,(R u1 Z4 1)⟩,⟨Z924,(R (R Z4558 u36 36) u100 100),Z924,Z924⟩,⟨Z1911,(R (R (R Z5713 u36 36) u48 48) u100 100),Z1911,Z1911⟩,⟨(R u113 Z2745 113),Z6420,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3735,(R Z7630 u118 118),(R u1 Z211 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z4862 u36 36) u100 100),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2137,(R Z5811 u48 48),Z2137,Z2137⟩,⟨Z2988,Z6592,Z2988,Z2988⟩⟩,⟨⟨Z478,(R Z3959 u48 48),Z7833,Z478⟩,⟨Z1452,(R (R (R Z5248 u36 36) u84 84) u100 100),Z1452,Z1452⟩,⟨Z2340,Z5972,Z2340,Z2340⟩,⟨(R u127 Z3165 127),Z6738,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z696 u6 6),(R Z4306 u86 86),(R Z696 u6 6),(R Z696 u6 6)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5399 u48 48) u86 86) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2532 113),Z6166,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3296 127),Z6880,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3616,Z7391,(R u65 Z28 65)⟩,⟨(R u18 Z974 18),(R Z4608 u48 48),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R u40 Z1938 40),(R (R Z5753 u36 36) u100 100),(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨(R u63 Z2826 63),Z6496,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u70 Z286 70),Z3774,(R Z7710 u118 118),(R u70 Z286 70)⟩,⟨Z1285,(R (R (R Z5063 u36 36) u84 84) u100 100),Z1285,Z1285⟩,⟨Z2153,(R Z5833 u48 48),Z2153,Z2153⟩,⟨(R u63 Z3025 63),(R Z6624 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4142,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1495,(R (R Z5281 u48 48) u84 84),Z1495,Z1495⟩,⟨Z2367,Z6012,Z2367,Z2367⟩,⟨Z3210,Z6776,Z3210,Z3210⟩⟩,⟨⟨Z720,Z4400,Z720,Z720⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5447 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6274,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3345,Z7096,Z3345,Z3345⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3651,(R Z7442 u118 118),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z1070 u86 86),(R Z4680 u48 48),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2027 u104 104),(R (R (R (R Z5770 u36 36) u48 48) u100 100) u106 106),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2881 u24 24),(R Z6527 u118 118),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u79 Z335 79),Z3826,Z7740,(R u79 Z335 79)⟩,⟨Z1320,(R (R Z5151 u36 36) u100 100),Z1320,Z1320⟩,⟨Z2224,(R Z5852 u106 106),Z2224,Z2224⟩,⟨(R Z3094 u28 28),Z6670,(R Z3094 u28 28),(R Z3094 u28 28)⟩⟩,⟨⟨(R u92 (R u76 Z605 76) 92),(R Z4204 u84 84),(R u92 (R u76 Z605 76) 92),(R u92 (R u76 Z605 76) 92)⟩,⟨Z1512,(R Z5325 u86 86),Z1512,Z1512⟩,⟨(R Z2397 u106 106),Z6112,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3238 63),Z6830,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4458,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1759 u100 100) u106 106),(R (R (R Z5547 u36 36) u48 48) u100 100),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u113 Z2622 113),Z6310,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3417,Z7132,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3703,Z7485,(R u65 Z128 65)⟩,⟨(R u88 Z1156 88),(R (R (R Z4774 u36 36) u84 84) u100 100),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2095,(R (R Z5786 u36 36) u100 100),Z2095,Z2095⟩,⟨(R u113 Z2947 113),Z6555,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3863,(R Z7766 u118 118),(R u1 Z415 1)⟩,⟨(R u92 Z1371 92),(R Z5189 u48 48),(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨(R u76 Z2278 76),Z5875,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u92 Z3115 92),Z6692,(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4262 u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1532,(R (R (R Z5363 u36 36) u86 86) u100 100),Z1532,Z1532⟩,⟨Z2503,Z6146,Z2503,Z2503⟩,⟨(R u127 Z3259 127),Z6848,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4500 u48 48),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R Z1815 u100 100),(R (R Z5611 u36 36) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2678,Z6338,Z2678,Z2678⟩,⟨Z3498,(R Z7165 u118 118),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3578,Z7352,(R u1 Z9 1)⟩,⟨Z935,(R (R Z4572 u36 36) u100 100),Z935,Z935⟩,⟨Z1920,(R Z5725 u106 106),Z1920,Z1920⟩,⟨Z2762,Z6432,Z2762,Z2762⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3743,Z7691,(R u70 (R u65 Z225 65) 70)⟩,⟨Z1247,(R (R Z4866 u36 36) u100 100),Z1247,Z1247⟩,⟨Z2141,(R Z5818 u106 106),Z2141,Z2141⟩,⟨Z2992,Z6600,Z2992,Z2992⟩⟩,⟨⟨(R Z483 u12 12),Z4016,(R Z7840 u118 118),(R Z483 u12 12)⟩,⟨Z1471,(R (R Z5264 u48 48) u84 84),Z1471,Z1471⟩,⟨Z2344,Z5988,Z2344,Z2344⟩,⟨Z3186,Z6743,Z3186,Z3186⟩⟩,⟨⟨(R u70 Z705 70),(R (R Z4330 u36 36) u100 100),(R u70 Z705 70),(R u70 Z705 70)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5406 u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2536 113),Z6242,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3300 127),Z7053,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3620,(R Z7395 u118 118),(R u65 Z32 65)⟩,⟨Z1025,Z4628,Z1025,Z1025⟩,⟨(R u70 Z1959 70),(R (R (R Z5757 u36 36) u48 48) u100 100),(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨(R u127 Z2841 127),Z6510,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u70 Z295 70),Z3793,Z7723,(R u70 Z295 70)⟩,⟨(R u18 Z1293 18),(R (R Z5084 u48 48) u86 86),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2159,Z5837,Z2159,Z2159⟩,⟨(R u127 Z3050 127),Z6654,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4158,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1500,(R (R (R Z5294 u48 48) u84 84) u106 106),Z1500,Z1500⟩,⟨Z2376,Z6020,Z2376,Z2376⟩,⟨Z3219,Z6783,Z3219,Z3219⟩⟩,⟨⟨(R u15 Z731 15),Z4412,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5511 u36 36) u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2569 113),Z6282,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3357,Z7106,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3666,(R Z7451 u118 118),(R u1 Z89 1)⟩,⟨Z1075,Z4698,Z1075,Z1075⟩,⟨(R u40 Z2034 40),(R (R Z5774 u36 36) u100 100),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨Z2912,Z6534,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z344 79),Z3832,(R Z7746 u118 118),(R u79 Z344 79)⟩,⟨(R u92 Z1327 92),Z5159,(R u92 Z1327 92),(R u92 Z1327 92)⟩,⟨Z2237,Z5856,Z2237,Z2237⟩,⟨Z3099,Z6675,Z3099,Z3099⟩⟩,⟨⟨(R u76 Z609 76),(R (R (R Z4216 u36 36) u84 84) u100 100),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1516,(R (R (R Z5330 u36 36) u86 86) u100 100),Z1516,Z1516⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6126,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3247 63),Z6835,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4470,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1763 u106 106),Z5551,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2633 113),Z6316,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3454,Z7136,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z141,Z3713,Z7584,Z141⟩,⟨(R u88 Z1162 88),(R (R Z4795 u48 48) u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2105,(R Z5792 u48 48),Z2105,Z2105⟩,⟨(R u113 Z2956 113),(R Z6562 u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3873,Z7786,(R u65 Z434 65)⟩,⟨(R u92 Z1421 92),(R (R (R (R Z5198 u36 36) u84 84) u86 86) u100 100),(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨Z2300,Z5915,Z2300,Z2300⟩,⟨Z3124,Z6699,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z658 79),(R Z4271 u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1539,(R (R (R Z5373 u36 36) u86 86) u100 100),Z1539,Z1539⟩,⟨(R u49 Z2511 49),Z6151,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3264,Z6855,Z3264,Z3264⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4516 u36 36) u100 100),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1881,(R (R Z5667 u36 36) u100 100),Z1881,Z1881⟩,⟨(R (R Z2696 u84 84) u100 100),(R Z6343 u118 118),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3525,Z7171,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3593,(R Z7360 u118 118),(R u65 Z20 65)⟩,⟨Z960,(R (R Z4580 u36 36) u100 100),Z960,Z960⟩,⟨(R u40 Z1925 40),(R (R Z5734 u48 48) u106 106),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2773,Z6440,Z2773,Z2773⟩⟩,⟨⟨(R u65 Z233 65),Z3749,(R Z7695 u118 118),(R u65 Z233 65)⟩,⟨(R Z1259 u17 17),(R Z4887 u106 106),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2145,Z5823,Z2145,Z2145⟩,⟨Z3009,Z6611,Z3009,Z3009⟩⟩,⟨⟨(R u76 Z488 76),(R Z4036 u48 48),Z7847,(R u76 Z488 76)⟩,⟨Z1481,(R (R (R (R Z5270 u36 36) u84 84) u100 100) u106 106),Z1481,Z1481⟩,⟨Z2353,Z5995,Z2353,Z2353⟩,⟨Z3196,Z6747,Z3196,Z3196⟩⟩,⟨⟨Z709,Z4368,Z709,Z709⟩,⟨(R Z1629 u28 28),(R (R Z5412 u48 48) u86 86),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u113 Z2540 113),Z6254,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3319,Z7063,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3637,Z7413,(R u18 (R u1 Z38 1) 18)⟩,⟨Z1032,(R Z4652 u106 106),Z1032,Z1032⟩,⟨(R u40 Z1978 40),(R (R (R Z5761 u36 36) u100 100) u106 106),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u127 Z2850 127),Z6515,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R u70 Z299 70) u86 86),Z3799,Z7727,(R (R u70 Z299 70) u86 86)⟩,⟨(R u18 Z1305 18),(R (R Z5128 u36 36) u100 100),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2191,(R Z5841 u106 106),Z2191,Z2191⟩,⟨(R u127 Z3061 127),Z6659,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u92 (R u76 Z594 76) 92),(R Z4176 u48 48),(R u92 (R u76 Z594 76) 92),(R u92 (R u76 Z594 76) 92)⟩,⟨Z1504,(R (R Z5299 u48 48) u84 84),Z1504,Z1504⟩,⟨Z2383,Z6026,Z2383,Z2383⟩,⟨Z3226,Z6790,Z3226,Z3226⟩⟩,⟨⟨(R u15 Z739 15),Z4426,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1712,(R (R Z5532 u36 36) u100 100),Z1712,Z1712⟩,⟨Z2594,(R Z6288 u118 118),Z2594,Z2594⟩,⟨Z3366,Z7122,Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3690,(R Z7459 u118 118),(R u1 Z104 1)⟩,⟨(R u18 Z1094 18),(R Z4718 u48 48),(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨(R (R u40 (R Z2052 u36 36) 40) u48 48),(R (R Z5778 u36 36) u100 100),(R (R u40 (R Z2052 u36 36) 40) u48 48),(R (R u40 (R Z2052 u36 36) 40) u48 48)⟩,⟨(R u49 Z2921 49),Z6540,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z374 u6 6) u24 24),Z3843,Z7756,(R (R Z374 u6 6) u24 24)⟩,⟨Z1341,Z5167,Z1341,Z1341⟩,⟨Z2242,Z5860,Z2242,Z2242⟩,⟨(R u92 Z3106 92),(R Z6682 u118 118),(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨Z618,(R Z4232 u84 84),Z618,Z618⟩,⟨Z1520,(R (R (R Z5342 u36 36) u86 86) u100 100),Z1520,Z1520⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6131,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3251 127),Z6839,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4480,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1788 u36 36),(R Z5567 u106 106),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2647,Z6326,Z2647,Z2647⟩,⟨Z3464,Z7151,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3719,(R Z7595 u118 118),(R Z164 u36 36)⟩,⟨(R u88 Z1216 88),(R (R Z4828 u36 36) u100 100),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2121,(R Z5796 u106 106),Z2121,Z2121⟩,⟨Z2968,Z6567,Z2968,Z2968⟩⟩,⟨⟨(R u65 Z446 65),Z3878,(R Z7796 u118 118),(R u65 Z446 65)⟩,⟨(R u92 Z1427 92),(R Z5223 u84 84),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨Z2321,Z5943,Z2321,Z2321⟩,⟨(R u63 Z3140 63),Z6707,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z671,(R Z4284 u86 86),Z671,Z671⟩,⟨(R Z1548 u86 86),(R (R (R Z5377 u36 36) u86 86) u100 100),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6156,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u63 Z3269 63),(R Z6861 u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u18 Z877 18),(R Z4538 u48 48),(R u18 Z877 18),(R u18 Z877 18)⟩,⟨Z1893,(R (R Z5689 u48 48) u106 106),Z1893,Z1893⟩,⟨Z2700,Z6348,Z2700,Z2700⟩,⟨Z3538,Z7297,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3602,Z7374,(R u65 Z24 65)⟩,⟨(R Z966 u84 84),(R Z4596 u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1930,Z5740,Z1930,Z1930⟩,⟨Z2778,Z6446,Z2778,Z2778⟩⟩,⟨⟨(R u70 Z275 70),Z3767,Z7702,(R u70 Z275 70)⟩,⟨Z1273,(R Z4894 u48 48),Z1273,Z1273⟩,⟨Z2149,(R Z5828 u48 48),Z2149,Z2149⟩,⟨(R Z3015 u106 106),Z6619,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨Z512,(R Z4126 u86 86),(R Z7852 u118 118),Z512⟩,⟨Z1491,(R (R (R Z5274 u36 36) u84 84) u100 100),Z1491,Z1491⟩,⟨Z2357,Z6006,Z2357,Z2357⟩,⟨Z3200,Z6770,Z3200,Z3200⟩⟩,⟨⟨(R u70 Z714 70),(R (R Z4382 u36 36) u100 100),(R u70 Z714 70),(R u70 Z714 70)⟩,⟨(R u88 Z1646 88),Z5419,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u49 Z2544 49),Z6262,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3325,Z7072,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3644,Z7436,(R u18 (R u1 Z45 1) 18)⟩,⟨(R Z1045 u17 17),(R Z4664 u106 106),(R Z1045 u17 17),(R Z1045 u17 17)⟩,⟨Z2019,(R (R Z5765 u36 36) u100 100),Z2019,Z2019⟩,⟨Z2860,Z6522,Z2860,Z2860⟩⟩,⟨⟨(R u15 Z320 15),Z3813,Z7731,(R u15 Z320 15)⟩,⟨(R Z1311 u28 28),Z5147,(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨Z2217,(R Z5846 u106 106),Z2217,Z2217⟩,⟨Z3071,(R Z6666 u118 118),Z3071,Z3071⟩⟩,⟨⟨(R u92 (R u76 Z601 76) 92),(R (R Z4190 u84 84) u86 86),(R u92 (R u76 Z601 76) 92),(R u92 (R u76 Z601 76) 92)⟩,⟨Z1508,(R Z5312 u84 84),Z1508,Z1508⟩,⟨Z2390,Z6107,Z2390,Z2390⟩,⟨(R u63 Z3232 63),Z6808,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4448,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1734 u36 36),(R (R Z5543 u36 36) u100 100),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2598 49),Z6298,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3405,(R Z7126 u118 118),Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3696,(R Z7481 u118 118),(R u65 Z117 65)⟩,⟨Z1142,Z4732,Z1142,Z1142⟩,⟨(R (R u40 (R Z2056 u36 36) 40) u48 48),(R (R Z5782 u36 36) u100 100),(R (R u40 (R Z2056 u36 36) 40) u48 48),(R (R u40 (R Z2056 u36 36) 40) u48 48)⟩,⟨Z2935,Z6550,Z2935,Z2935⟩⟩,⟨⟨(R u88 (R u70 Z391 70) 88),Z3858,(R Z7761 u118 118),(R u88 (R u70 Z391 70) 88)⟩,⟨(R Z1364 u28 28),Z5178,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R (R Z2267 u12 12) u36 36) u48 48),(R Z5864 u48 48),(R (R (R Z2267 u12 12) u36 36) u48 48),(R (R (R Z2267 u12 12) u36 36) u48 48)⟩,⟨Z3111,Z6687,Z3111,Z3111⟩⟩,⟨⟨(R u15 Z632 15),(R Z4242 u84 84),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1526,(R Z5352 u86 86),Z1526,Z1526⟩,⟨Z2493,Z6136,Z2493,Z2493⟩,⟨(R u127 Z3255 127),Z6844,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z787 79),(R Z4488 u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1809,(R Z5583 u48 48),Z1809,Z1809⟩,⟨(R Z2670 u36 36),Z6332,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3491,(R Z7161 u118 118),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3727,(R Z7610 u118 118),(R u76 Z172 76)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z4855 u48 48),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R Z2131 u106 106),Z5805,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2978,Z6580,Z2978,Z2978⟩⟩,⟨⟨(R u65 Z452 65),Z3882,Z7814,(R u65 Z452 65)⟩,⟨(R u92 (R u76 Z1436 76) 92),(R Z5232 u84 84),(R u92 (R u76 Z1436 76) 92),(R u92 (R u76 Z1436 76) 92)⟩,⟨Z2329,Z5960,Z2329,Z2329⟩,⟨(R u127 Z3154 127),(R Z6712 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z692 u6 6),(R (R Z4299 u48 48) u86 86),(R Z692 u6 6),(R Z692 u6 6)⟩,⟨Z1553,(R (R (R Z5381 u36 36) u86 86) u100 100),Z1553,Z1553⟩,⟨(R u113 Z2528 113),(R Z6162 u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3292 127),Z6875,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u18 (R Z889 u17 17) 18),Z4544,(R u18 (R Z889 u17 17) 18),(R u18 (R Z889 u17 17) 18)⟩,⟨Z1899,(R (R Z5708 u36 36) u100 100),Z1899,Z1899⟩,⟨(R u113 Z2738 113),Z6411,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3559,(R Z7305 u118 118),Z3559,Z3559⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3574,Z7349,(R u1 Z5 1)⟩,⟨Z925,(R (R Z4560 u36 36) u100 100),Z925,Z925⟩,⟨Z1912,(R (R Z5714 u36 36) u100 100),Z1912,Z1912⟩,⟨(R Z2750 u118 118),Z6426,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u1 Z213 1),Z3737,Z7631,(R u1 Z213 1)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R (R Z4863 u36 36) u100 100),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2138,(R Z5813 u48 48),Z2138,Z2138⟩,⟨Z2989,(R Z6595 u118 118),Z2989,Z2989⟩⟩,⟨⟨(R Z480 u12 12),Z4006,Z7836,(R Z480 u12 12)⟩,⟨Z1464,(R (R Z5251 u84 84) u106 106),Z1464,Z1464⟩,⟨Z2341,Z5978,Z2341,Z2341⟩,⟨(R u127 Z3166 127),Z6739,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z697 u6 6),(R Z4310 u86 86),(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5401 u86 86) u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2533 113),Z6167,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3297 127),(R Z6881 u118 118),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3617,Z7392,(R u65 Z29 65)⟩,⟨Z980,Z4612,Z980,Z980⟩,⟨Z1941,(R (R (R Z5754 u36 36) u100 100) u106 106),Z1941,Z1941⟩,⟨(R u127 Z2834 127),Z6500,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u70 Z288 70),Z3787,Z7718,(R u70 Z288 70)⟩,⟨Z1286,(R Z5072 u84 84),Z1286,Z1286⟩,⟨Z2154,(R Z5834 u48 48),Z2154,Z2154⟩,⟨(R u63 Z3037 63),Z6626,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4146,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1496,(R (R Z5285 u84 84) u106 106),Z1496,Z1496⟩,⟨Z2368,Z6015,Z2368,Z2368⟩,⟨Z3213,(R Z6777 u118 118),Z3213,Z3213⟩⟩,⟨⟨(R u15 Z726 15),Z4404,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5457 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2549 49),Z6276,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3351,Z7097,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3661,Z7443,(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z1071 u86 86),Z4692,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2028 u104 104),(R (R (R Z5771 u36 36) u100 100) u106 106),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u88 Z2892 88),Z6530,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u79 Z340 79),Z3827,Z7742,(R u79 Z340 79)⟩,⟨Z1321,(R (R (R Z5153 u36 36) u48 48) u100 100),Z1321,Z1321⟩,⟨Z2229,(R Z5853 u48 48),Z2229,Z2229⟩,⟨(R Z3095 u28 28),Z6671,(R Z3095 u28 28),(R Z3095 u28 28)⟩⟩,⟨⟨(R u76 Z606 76),(R Z4206 u84 84),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1513,(R Z5327 u86 86),Z1513,Z1513⟩,⟨(R Z2399 u106 106),Z6118,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u63 Z3239 63),Z6831,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4462,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1760 u100 100) u106 106),(R (R Z5548 u36 36) u100 100),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u113 Z2623 113),Z6311,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3418,Z7133,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3706,(R Z7486 u118 118),(R u65 Z129 65)⟩,⟨(R u88 Z1158 88),(R (R Z4777 u84 84) u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2096,(R (R Z5787 u36 36) u100 100),Z2096,Z2096⟩,⟨(R u113 Z2952 113),Z6556,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z423 1),Z3864,Z7767,(R u1 Z423 1)⟩,⟨(R u92 Z1375 92),(R (R Z5193 u84 84) u86 86),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u76 Z2287 76),Z5883,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u92 Z3116 92),(R Z6695 u118 118),(R u92 Z3116 92),(R u92 Z3116 92)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4266 u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1533,(R (R Z5366 u86 86) u106 106),Z1533,Z1533⟩,⟨(R Z2504 u104 104),Z6147,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3260 127),Z6851,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z793 79),Z4502,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1817,(R (R (R Z5613 u36 36) u48 48) u100 100),Z1817,Z1817⟩,⟨Z2684,Z6339,Z2684,Z2684⟩,⟨Z3505,Z7166,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3579,Z7356,(R u1 Z12 1)⟩,⟨(R Z938 u17 17),(R (R (R Z4574 u36 36) u48 48) u100 100),(R Z938 u17 17),(R Z938 u17 17)⟩,⟨Z1922,Z5726,Z1922,Z1922⟩,⟨Z2767,Z6434,Z2767,Z2767⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3745,Z7692,(R u70 (R u65 Z226 65) 70)⟩,⟨Z1248,(R (R Z4867 u36 36) u100 100),Z1248,Z1248⟩,⟨Z2142,(R (R Z5819 u48 48) u106 106),Z2142,Z2142⟩,⟨Z2998,Z6607,Z2998,Z2998⟩⟩,⟨⟨Z484,Z4020,Z7841,Z484⟩,⟨Z1478,(R Z5267 u84 84),Z1478,Z1478⟩,⟨Z2345,Z5990,Z2345,Z2345⟩,⟨Z3191,Z6744,Z3191,Z3191⟩⟩,⟨⟨(R u70 Z706 70),Z4336,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨Z1606,(R (R Z5408 u48 48) u86 86),Z1606,Z1606⟩,⟨(R u113 Z2537 113),Z6244,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3316,Z7057,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3632,Z7396,(R u65 Z34 65)⟩,⟨Z1026,(R Z4634 u48 48),Z1026,Z1026⟩,⟨(R u70 Z1968 70),(R (R Z5758 u36 36) u100 100),(R u70 Z1968 70),(R u70 Z1968 70)⟩,⟨(R u127 Z2846 127),Z6511,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R u70 Z296 70) u86 86),Z3794,Z7724,(R (R u70 Z296 70) u86 86)⟩,⟨(R u18 Z1296 18),(R Z5087 u86 86),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2160,(R Z5838 u106 106),Z2160,Z2160⟩,⟨(R u127 Z3051 127),Z6655,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4164 u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1501,(R (R Z5296 u84 84) u106 106),Z1501,Z1501⟩,⟨Z2377,(R Z6022 u118 118),Z2377,Z2377⟩,⟨Z3222,Z6784,Z3222,Z3222⟩⟩,⟨⟨(R u15 Z732 15),Z4418,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5514 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2570 113),Z6284,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3359,Z7118,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3668,Z7452,(R u1 Z90 1)⟩,⟨(R u18 Z1081 18),Z4706,(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R u40 Z2040 40),(R (R (R Z5775 u36 36) u48 48) u100 100),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u49 Z2914 49),Z6535,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3837,Z7747,(R u79 Z346 79)⟩,⟨(R u92 Z1330 92),(R Z5161 u48 48),(R u92 Z1330 92),(R u92 Z1330 92)⟩,⟨Z2238,(R Z5857 u48 48),Z2238,Z2238⟩,⟨Z3100,Z6676,Z3100,Z3100⟩⟩,⟨⟨(R u92 (R u76 Z610 76) 92),(R Z4218 u84 84),(R u92 (R u76 Z610 76) 92),(R u92 (R u76 Z610 76) 92)⟩,⟨Z1517,(R (R Z5333 u86 86) u106 106),Z1517,Z1517⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6127,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3248 127),Z6836,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4474 u36 36) u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1765,(R Z5555 u48 48),Z1765,Z1765⟩,⟨(R u113 Z2634 113),Z6318,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3456,Z7142,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z147,Z3715,Z7585,Z147⟩,⟨(R u88 Z1165 88),(R (R Z4816 u36 36) u100 100),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2107,Z5793,Z2107,Z2107⟩,⟨(R u113 Z2958 113),(R Z6563 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3874,(R Z7792 u118 118),(R u65 Z437 65)⟩,⟨(R u92 (R u76 Z1423 76) 92),(R (R Z5200 u84 84) u86 86),(R u92 (R u76 Z1423 76) 92),(R u92 (R u76 Z1423 76) 92)⟩,⟨Z2304,Z5918,Z2304,Z2304⟩,⟨(R u63 Z3125 63),Z6700,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R Z4274 u36 36) u86 86) u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1542,(R (R (R Z5374 u36 36) u86 86) u100 100),Z1542,Z1542⟩,⟨(R u49 Z2514 49),Z6152,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3265 63),Z6858,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4520,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1886,(R (R (R Z5668 u36 36) u48 48) u100 100),Z1886,Z1886⟩,⟨(R (R Z2697 u84 84) u100 100),(R Z6344 u118 118),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3528,(R Z7172 u118 118),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3594,Z7361,(R u65 Z21 65)⟩,⟨Z961,(R (R Z4584 u36 36) u100 100),Z961,Z961⟩,⟨(R u40 Z1926 40),(R Z5737 u106 106),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨Z2774,(R Z6442 u118 118),Z2774,Z2774⟩⟩,⟨⟨(R u65 Z237 65),Z3756,Z7696,(R u65 Z237 65)⟩,⟨(R Z1260 u17 17),(R Z4888 u106 106),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2146,(R Z5824 u48 48),Z2146,Z2146⟩,⟨(R Z3012 u106 106),Z6612,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u76 Z496 76),Z4040,(R Z7848 u118 118),(R u76 Z496 76)⟩,⟨Z1482,(R (R (R Z5271 u36 36) u84 84) u100 100),Z1482,Z1482⟩,⟨Z2354,Z5996,Z2354,Z2354⟩,⟨Z3197,Z6764,Z3197,Z3197⟩⟩,⟨⟨(R u70 Z711 70),Z4370,(R u70 Z711 70),(R u70 Z711 70)⟩,⟨(R Z1630 u24 24),(R (R Z5413 u48 48) u86 86),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2541,Z6255,Z2541,Z2541⟩,⟨Z3320,(R Z7066 u118 118),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3639,Z7422,(R u1 Z39 1)⟩,⟨Z1037,(R Z4656 u106 106),Z1037,Z1037⟩,⟨(R u40 Z1983 40),(R (R Z5762 u36 36) u100 100),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u127 Z2852 127),Z6516,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3800,(R Z7728 u118 118),(R u15 Z308 15)⟩,⟨(R u18 Z1306 18),(R Z5134 u48 48),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2197,(R Z5842 u106 106),Z2197,Z2197⟩,⟨(R u127 Z3062 127),Z6660,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u76 Z595 76),Z4178,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1505,(R (R Z5303 u48 48) u84 84),Z1505,Z1505⟩,⟨Z2384,Z6027,Z2384,Z2384⟩,⟨(R Z3227 u118 118),(R Z6791 u118 118),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u15 Z741 15),Z4436,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1729,(R Z5535 u106 106),Z1729,Z1729⟩,⟨(R u49 Z2595 49),Z6290,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3392,Z7123,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z113,Z3691,Z7465,Z113⟩,⟨(R (R Z1100 u6 6) u24 24),(R Z4720 u48 48),(R (R Z1100 u6 6) u24 24),(R (R Z1100 u6 6) u24 24)⟩,⟨(R u40 (R Z2053 u36 36) 40),(R (R (R Z5779 u36 36) u48 48) u100 100),(R u40 (R Z2053 u36 36) 40),(R u40 (R Z2053 u36 36) 40)⟩,⟨(R u49 Z2927 49),Z6546,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u70 Z380 70),Z3847,Z7758,(R u70 Z380 70)⟩,⟨Z1355,(R Z5168 u48 48),Z1355,Z1355⟩,⟨Z2245,Z5861,Z2245,Z2245⟩,⟨(R u92 Z3107 92),(R Z6683 u118 118),(R u92 Z3107 92),(R u92 Z3107 92)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4234 u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1521,(R (R Z5345 u86 86) u106 106),Z1521,Z1521⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6132,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3252 127),Z6840,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4482,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1789 u36 36),(R (R Z5568 u48 48) u106 106),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2665,Z6327,Z2665,Z2665⟩,⟨Z3465,Z7158,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3722,Z7596,(R (R Z165 u12 12) u36 36)⟩,⟨(R u88 Z1217 88),(R Z4831 u106 106),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2122,(R Z5797 u106 106),Z2122,Z2122⟩,⟨Z2969,Z6568,Z2969,Z2969⟩⟩,⟨⟨(R u65 Z447 65),Z3879,Z7804,(R u65 Z447 65)⟩,⟨(R u92 (R u76 Z1430 76) 92),(R (R (R Z5225 u36 36) u84 84) u100 100),(R u92 (R u76 Z1430 76) 92),(R u92 (R u76 Z1430 76) 92)⟩,⟨Z2326,(R Z5947 u118 118),Z2326,Z2326⟩,⟨(R u127 Z3151 127),Z6708,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z677,(R (R Z4288 u86 86) u106 106),Z677,Z677⟩,⟨Z1549,(R (R (R (R Z5378 u36 36) u48 48) u86 86) u100 100),Z1549,Z1549⟩,⟨(R u113 Z2525 113),Z6158,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3271 63),Z6862,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u18 (R Z886 u17 17) 18),(R Z4540 u48 48),(R u18 (R Z886 u17 17) 18),(R u18 (R Z886 u17 17) 18)⟩,⟨Z1894,Z5693,Z1894,Z1894⟩,⟨(R u49 Z2706 49),Z6406,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3539,Z7298,Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3613,(R Z7375 u118 118),(R u65 Z25 65)⟩,⟨(R Z967 u84 84),Z4600,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1932,(R Z5743 u48 48),Z1932,Z1932⟩,⟨Z2806,Z6448,Z2806,Z2806⟩⟩,⟨⟨(R u70 Z277 70),Z3769,(R Z7703 u118 118),(R u70 Z277 70)⟩,⟨Z1274,(R Z4899 u48 48),Z1274,Z1274⟩,⟨Z2150,Z5829,Z2150,Z2150⟩,⟨(R Z3016 u106 106),Z6620,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4127 u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1492,(R (R (R Z5275 u36 36) u84 84) u100 100),Z1492,Z1492⟩,⟨Z2358,Z6007,Z2358,Z2358⟩,⟨Z3201,Z6771,Z3201,Z3201⟩⟩,⟨⟨(R u70 Z715 70),(R (R Z4384 u36 36) u100 100),(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R u92 (R u88 Z1649 88) 92),(R (R Z5421 u36 36) u100 100),(R u92 (R u88 Z1649 88) 92),(R u92 (R u88 Z1649 88) 92)⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6264,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3326,Z7077,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3645,Z7439,(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z1046 u17 17),(R Z4668 u106 106),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z2022,(R (R Z5766 u36 36) u100 100),Z2022,Z2022⟩,⟨(R u40 Z2862 40),Z6523,(R u40 Z2862 40),(R u40 Z2862 40)⟩⟩,⟨⟨(R u79 Z328 79),Z3814,(R Z7732 u118 118),(R u79 Z328 79)⟩,⟨(R u92 Z1315 92),(R (R Z5148 u36 36) u100 100),(R u92 Z1315 92),(R u92 Z1315 92)⟩,⟨Z2218,(R (R Z5847 u48 48) u106 106),Z2218,Z2218⟩,⟨Z3085,(R Z6667 u118 118),Z3085,Z3085⟩⟩,⟨⟨(R u76 Z602 76),(R Z4198 u84 84),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1509,(R Z5315 u86 86),Z1509,Z1509⟩,⟨Z2394,Z6108,Z2394,Z2394⟩,⟨(R u63 Z3233 63),(R Z6816 u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4450,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1735 u36 36),(R (R (R Z5544 u36 36) u100 100) u106 106),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2610 49),Z6300,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3408,Z7127,Z3408,Z3408⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3697,Z7482,(R u65 Z118 65)⟩,⟨(R Z1150 u24 24),(R (R Z4758 u36 36) u100 100),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2083,(R (R (R Z5783 u36 36) u48 48) u100 100),Z2083,Z2083⟩,⟨(R u113 Z2940 113),Z6551,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u88 (R u70 Z393 70) 88),Z3859,Z7762,(R u88 (R u70 Z393 70) 88)⟩,⟨(R Z1366 u28 28),(R Z5179 u48 48),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R (R Z2268 u12 12) u36 36) u48 48),(R Z5865 u48 48),(R (R (R Z2268 u12 12) u36 36) u48 48),(R (R (R Z2268 u12 12) u36 36) u48 48)⟩,⟨(R u92 Z3112 92),Z6688,(R u92 Z3112 92),(R u92 Z3112 92)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4250 u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1527,(R (R (R Z5353 u36 36) u86 86) u100 100),Z1527,Z1527⟩,⟨Z2496,Z6138,Z2496,Z2496⟩,⟨(R u127 Z3256 127),Z6845,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z788 79),Z4492,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1812 u100 100),(R Z5591 u106 106),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2671 u36 36),Z6334,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3493,Z7162,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3729,Z7611,(R u76 Z178 76)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R (R Z4859 u36 36) u100 100),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R Z2133 u106 106),Z5806,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2981,Z6584,Z2981,Z2981⟩⟩,⟨⟨Z455,Z3883,(R Z7815 u118 118),Z455⟩,⟨(R u92 (R u76 Z1439 76) 92),(R Z5234 u84 84),(R u92 (R u76 Z1439 76) 92),(R u92 (R u76 Z1439 76) 92)⟩,⟨Z2330,Z5966,Z2330,Z2330⟩,⟨(R u127 Z3162 127),Z6733,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z693 u6 6),(R (R Z4300 u48 48) u86 86),(R Z693 u6 6),(R Z693 u6 6)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5386 u48 48) u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2529 113),(R Z6163 u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3293 127),Z6877,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z917,Z4550,Z917,Z917⟩,⟨Z1900,(R (R (R Z5710 u36 36) u100 100) u106 106),Z1900,Z1900⟩,⟨(R u113 Z2739 113),Z6412,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3560,Z7306,Z3560,Z3560⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3575,Z7350,(R u1 Z7 1)⟩,⟨Z926,(R (R (R Z4564 u36 36) u100 100) u106 106),Z926,Z926⟩,⟨Z1918,(R (R Z5716 u36 36) u100 100),Z1918,Z1918⟩,⟨Z2755,Z6428,Z2755,Z2755⟩⟩,⟨⟨(R Z218 u6 6),Z3739,(R Z7632 u118 118),(R Z218 u6 6)⟩,⟨Z1235,(R (R (R Z4864 u36 36) u48 48) u100 100),Z1235,Z1235⟩,⟨Z2139,Z5815,Z2139,Z2139⟩,⟨Z2990,(R Z6596 u118 118),Z2990,Z2990⟩⟩,⟨⟨(R Z481 u12 12),Z4008,(R Z7838 u118 118),(R Z481 u12 12)⟩,⟨Z1469,(R (R Z5254 u48 48) u84 84),Z1469,Z1469⟩,⟨Z2342,Z5980,Z2342,Z2342⟩,⟨Z3175,Z6740,Z3175,Z3175⟩⟩,⟨⟨(R u70 Z702 70),(R Z4312 u86 86),(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5402 u86 86) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2534 113),Z6168,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3298 127),Z6882,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3618,(R Z7393 u118 118),(R u65 Z30 65)⟩,⟨(R u18 Z986 18),Z4620,(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z1955,(R (R Z5755 u36 36) u100 100),Z1955,Z1955⟩,⟨(R u127 Z2837 127),Z6503,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u70 Z291 70),Z3791,Z7720,(R u70 Z291 70)⟩,⟨Z1287,(R Z5077 u86 86),Z1287,Z1287⟩,⟨Z2155,Z5835,Z2155,Z2155⟩,⟨(R u127 Z3045 127),Z6627,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4147,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1497,(R (R Z5288 u48 48) u84 84),Z1497,Z1497⟩,⟨(R Z2369 u48 48),Z6016,(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨Z3215,Z6780,Z3215,Z3215⟩⟩,⟨⟨(R u15 Z727 15),(R Z4406 u48 48),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5469 u36 36) u48 48) u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6278,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3352,Z7102,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3663,Z7444,(R u65 Z70 65)⟩,⟨(R Z1072 u86 86),(R Z4694 u48 48),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2029,(R (R (R Z5772 u36 36) u100 100) u106 106),Z2029,Z2029⟩,⟨(R u88 Z2903 88),Z6531,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u79 Z341 79),Z3830,Z7744,(R u79 Z341 79)⟩,⟨Z1324,(R (R Z5154 u36 36) u100 100),Z1324,Z1324⟩,⟨Z2230,Z5854,Z2230,Z2230⟩,⟨(R Z3096 u28 28),Z6672,(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩,⟨⟨(R u92 (R u76 Z607 76) 92),(R Z4210 u84 84),(R u92 (R u76 Z607 76) 92),(R u92 (R u76 Z607 76) 92)⟩,⟨Z1514,(R Z5328 u86 86),Z1514,Z1514⟩,⟨(R Z2400 u106 106),Z6119,(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨(R u63 Z3242 63),Z6833,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4466,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1761 u100 100),(R (R Z5549 u36 36) u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2624 113),Z6312,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3420,Z7134,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3707,Z7487,(R u65 Z130 65)⟩,⟨(R u88 Z1159 88),(R (R Z4780 u48 48) u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2102,(R (R Z5788 u36 36) u100 100),Z2102,Z2102⟩,⟨(R u113 Z2953 113),Z6559,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3866,(R Z7768 u118 118),(R u1 Z426 1)⟩,⟨(R u92 Z1376 92),(R (R Z5194 u84 84) u86 86),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R (R Z2289 u100 100) u106 106),Z5890,(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨(R u92 Z3117 92),(R Z6696 u118 118),(R u92 Z3117 92),(R u92 Z3117 92)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4268 u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1536,(R (R Z5369 u48 48) u86 86),Z1536,Z1536⟩,⟨(R Z2505 u104 104),Z6148,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u127 Z3261 127),Z6853,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z794 79),Z4510,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1871,(R (R Z5653 u36 36) u100 100),Z1871,Z1871⟩,⟨(R Z2694 u100 100),Z6340,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3506,Z7169,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3589,Z7357,(R (R u1 Z18 1) u17 17)⟩,⟨(R Z940 u17 17),(R (R (R Z4576 u36 36) u48 48) u100 100),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z1923,Z5730,Z1923,Z1923⟩,⟨Z2768,Z6436,Z2768,Z2768⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3746,Z7693,(R u70 (R u65 Z227 65) 70)⟩,⟨(R Z1256 u17 17),(R Z4883 u106 106),(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨Z2143,(R Z5820 u106 106),Z2143,Z2143⟩,⟨Z3002,Z6608,Z3002,Z3002⟩⟩,⟨⟨(R Z485 u12 12),(R Z4024 u106 106),(R Z7842 u118 118),(R Z485 u12 12)⟩,⟨Z1479,(R (R (R Z5268 u36 36) u84 84) u100 100),Z1479,Z1479⟩,⟨Z2347,Z5991,Z2347,Z2347⟩,⟨Z3194,Z6745,Z3194,Z3194⟩⟩,⟨⟨Z707,(R Z4343 u106 106),Z707,Z707⟩,⟨(R (R Z1627 u24 24) u28 28),(R Z5410 u86 86),(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,⟨(R u113 Z2538 113),Z6250,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3317,Z7058,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z35,Z3633,(R Z7397 u118 118),Z35⟩,⟨Z1027,(R Z4636 u48 48),Z1027,Z1027⟩,⟨(R (R Z1971 u104 104) u118 118),(R (R Z5759 u36 36) u100 100),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u127 Z2847 127),Z6512,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R u70 Z297 70) u86 86),Z3795,(R Z7725 u118 118),(R (R u70 Z297 70) u86 86)⟩,⟨(R u18 Z1297 18),(R (R Z5105 u36 36) u100 100),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2162,(R (R Z5839 u48 48) u106 106),Z2162,Z2162⟩,⟨(R u127 Z3056 127),Z6656,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4172,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1502,(R (R Z5297 u84 84) u106 106),Z1502,Z1502⟩,⟨Z2378,(R Z6023 u118 118),Z2378,Z2378⟩,⟨(R Z3224 u118 118),Z6785,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u15 Z734 15),Z4420,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5522 u36 36) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2575 113),(R Z6286 u118 118),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3361,Z7119,Z3361,Z3361⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3670,Z7453,(R u1 Z91 1)⟩,⟨(R u18 Z1083 18),Z4708,(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R u40 Z2046 40),(R (R Z5776 u36 36) u100 100),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u49 Z2917 49),Z6536,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z349,Z3841,Z7754,Z349⟩,⟨Z1333,(R Z5165 u106 106),Z1333,Z1333⟩,⟨Z2240,(R Z5858 u48 48),Z2240,Z2240⟩,⟨(R u92 Z3101 92),Z6679,(R u92 Z3101 92),(R u92 Z3101 92)⟩⟩,⟨⟨(R u92 (R u76 Z611 76) 92),(R Z4222 u84 84),(R u92 (R u76 Z611 76) 92),(R u92 (R u76 Z611 76) 92)⟩,⟨Z1518,(R (R Z5336 u48 48) u86 86),Z1518,Z1518⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6128,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3249 127),(R Z6837 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4476 u36 36) u100 100),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1786 u36 36),Z5561,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2635 113),Z6319,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3458,Z7144,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3716,(R Z7586 u118 118),(R Z162 u12 12)⟩,⟨Z1171,(R Z4819 u106 106),Z1171,Z1171⟩,⟨Z2108,Z5794,Z2108,Z2108⟩,⟨Z2961,(R Z6564 u118 118),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z440 65),Z3875,Z7793,(R u65 Z440 65)⟩,⟨(R u92 Z1424 92),(R (R Z5205 u84 84) u86 86),(R u92 Z1424 92),(R u92 Z1424 92)⟩,⟨Z2318,Z5923,Z2318,Z2318⟩,⟨(R u63 Z3127 63),(R Z6703 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4276 u36 36) u86 86) u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1545,(R (R (R (R Z5375 u36 36) u86 86) u100 100) u106 106),Z1545,Z1545⟩,⟨(R u49 Z2515 49),Z6154,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3266 63),Z6859,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u18 Z875 18),Z4522,(R u18 Z875 18),(R u18 Z875 18)⟩,⟨Z1887,(R (R Z5671 u36 36) u100 100),Z1887,Z1887⟩,⟨(R (R Z2698 u84 84) u100 100),Z6346,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3531,Z7294,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3595,Z7367,(R u65 Z22 65)⟩,⟨(R Z964 u84 84),(R (R Z4588 u36 36) u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u40 Z1927 40),Z5738,(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨Z2775,(R Z6443 u118 118),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z238 65),Z3763,Z7699,(R u65 Z238 65)⟩,⟨Z1262,Z4892,Z1262,Z1262⟩,⟨Z2147,Z5826,Z2147,Z2147⟩,⟨Z3013,Z6615,Z3013,Z3013⟩⟩,⟨⟨(R u76 Z497 76),Z4046,(R Z7849 u118 118),(R u76 Z497 76)⟩,⟨Z1483,(R (R (R Z5272 u36 36) u84 84) u100 100),Z1483,Z1483⟩,⟨Z2355,Z5999,Z2355,Z2355⟩,⟨Z3198,Z6768,Z3198,Z3198⟩⟩,⟨⟨(R u70 Z712 70),Z4372,(R u70 Z712 70),(R u70 Z712 70)⟩,⟨(R (R Z1631 u24 24) u28 28),(R (R Z5414 u48 48) u86 86),(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨(R u49 Z2542 49),Z6256,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3322,Z7067,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3641,Z7434,(R u18 (R u1 Z43 1) 18)⟩,⟨Z1038,(R (R Z4658 u48 48) u106 106),Z1038,Z1038⟩,⟨Z2015,(R (R Z5763 u36 36) u100 100),Z2015,Z2015⟩,⟨Z2855,Z6519,Z2855,Z2855⟩⟩,⟨⟨(R u15 Z309 15),Z3810,Z7729,(R u15 Z309 15)⟩,⟨Z1307,(R (R Z5138 u36 36) u100 100),Z1307,Z1307⟩,⟨Z2212,(R (R Z5843 u48 48) u106 106),Z2212,Z2212⟩,⟨(R u127 Z3063 127),Z6663,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u92 (R u76 Z599 76) 92),Z4186,(R u92 (R u76 Z599 76) 92),(R u92 (R u76 Z599 76) 92)⟩,⟨Z1506,(R (R Z5307 u48 48) u84 84),Z1506,Z1506⟩,⟨Z2388,Z6028,Z2388,Z2388⟩,⟨(R Z3228 u118 118),Z6792,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u79 Z742 79),Z4440,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1730,(R Z5538 u48 48),Z1730,Z1730⟩,⟨(R u49 Z2596 49),Z6291,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3393,Z7124,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3692,(R Z7466 u118 118),(R u65 Z115 65)⟩,⟨Z1129,Z4726,Z1129,Z1129⟩,⟨(R (R u40 Z2054 40) u48 48),(R (R Z5780 u36 36) u100 100),(R (R u40 Z2054 40) u48 48),(R (R u40 Z2054 40) u48 48)⟩,⟨(R u49 Z2930 49),Z6547,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u88 (R u70 Z382 70) 88),Z3848,Z7759,(R u88 (R u70 Z382 70) 88)⟩,⟨Z1356,Z5170,Z1356,Z1356⟩,⟨(R (R Z2263 u36 36) u48 48),Z5862,(R (R Z2263 u36 36) u48 48),(R (R Z2263 u36 36) u48 48)⟩,⟨Z3109,(R Z6684 u118 118),Z3109,Z3109⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4238 u48 48) u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1522,(R (R Z5348 u48 48) u86 86),Z1522,Z1522⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6134,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3253 127),Z6842,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4484,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1791,(R Z5571 u106 106),Z1791,Z1791⟩,⟨(R Z2668 u36 36),Z6328,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3488,Z7159,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3725,Z7602,(R (R Z166 u12 12) u36 36)⟩,⟨(R u88 Z1218 88),(R Z4842 u106 106),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2125,(R (R Z5798 u48 48) u106 106),Z2125,Z2125⟩,⟨Z2972,Z6571,Z2972,Z2972⟩⟩,⟨⟨(R u65 Z449 65),Z3880,Z7807,(R u65 Z449 65)⟩,⟨(R u92 (R u76 Z1432 76) 92),(R (R Z5228 u84 84) u106 106),(R u92 (R u76 Z1432 76) 92),(R u92 (R u76 Z1432 76) 92)⟩,⟨Z2327,Z5951,Z2327,Z2327⟩,⟨(R u127 Z3152 127),(R Z6710 u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z683,(R Z4294 u86 86),Z683,Z683⟩,⟨(R Z1550 u86 86),(R (R (R Z5379 u36 36) u86 86) u100 100),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2526 113),Z6159,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3273 63),(R Z6872 u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u18 (R Z887 u17 17) 18),Z4542,(R u18 (R Z887 u17 17) 18),(R u18 (R Z887 u17 17) 18)⟩,⟨Z1896,(R Z5698 u48 48),Z1896,Z1896⟩,⟨(R u49 Z2707 49),Z6408,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3540,Z7303,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3614,Z7387,(R u65 Z26 65)⟩,⟨Z969,Z4604,Z969,Z969⟩,⟨(R u40 Z1935 40),(R Z5747 u48 48),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u63 Z2814 63),Z6494,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u70 Z282 70),Z3771,Z7708,(R u70 Z282 70)⟩,⟨Z1282,(R Z4900 u48 48),Z1282,Z1282⟩,⟨Z2151,Z5830,Z2151,Z2151⟩,⟨(R Z3017 u106 106),(R Z6622 u118 118),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4134,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1493,(R (R (R Z5276 u36 36) u84 84) u100 100),Z1493,Z1493⟩,⟨Z2365,Z6008,Z2365,Z2365⟩,⟨Z3203,Z6774,Z3203,Z3203⟩⟩,⟨⟨Z716,Z4392,Z716,Z716⟩,⟨(R u92 (R u88 Z1650 88) 92),(R Z5424 u106 106),(R u92 (R u88 Z1650 88) 92),(R u92 (R u88 Z1650 88) 92)⟩,⟨(R u49 Z2546 49),Z6270,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3327,Z7079,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3647,Z7440,(R u65 Z63 65)⟩,⟨(R Z1048 u17 17),(R Z4672 u106 106),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R Z2024 u104 104),(R (R (R Z5768 u36 36) u100 100) u106 106),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u40 Z2871 40),Z6524,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u79 Z331 79),Z3817,Z7737,(R u79 Z331 79)⟩,⟨(R u92 Z1317 92),(R (R Z5149 u36 36) u100 100),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨Z2219,(R (R Z5848 u48 48) u106 106),Z2219,Z2219⟩,⟨Z3092,(R Z6668 u118 118),Z3092,Z3092⟩⟩,⟨⟨(R u92 (R u76 Z603 76) 92),(R Z4200 u84 84),(R u92 (R u76 Z603 76) 92),(R u92 (R u76 Z603 76) 92)⟩,⟨Z1510,(R (R (R Z5317 u36 36) u86 86) u100 100),Z1510,Z1510⟩,⟨(R Z2395 u106 106),Z6110,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u63 Z3235 63),Z6817,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4452,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1736 u36 36),(R (R Z5545 u36 36) u100 100),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2619,Z6306,Z2619,Z2619⟩,⟨Z3412,Z7129,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3699,Z7483,(R u65 Z126 65)⟩,⟨(R Z1153 u24 24),(R Z4764 u48 48),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2084,(R (R (R Z5784 u36 36) u48 48) u100 100),Z2084,Z2084⟩,⟨(R u113 Z2943 113),Z6552,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z406,Z3860,(R Z7764 u118 118),Z406⟩,⟨(R u92 Z1369 92),Z5180,(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨Z2274,(R Z5869 u48 48),Z2274,Z2274⟩,⟨(R u92 Z3113 92),Z6690,(R u92 Z3113 92),(R u92 Z3113 92)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4255 u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1529,(R (R Z5356 u86 86) u106 106),Z1529,Z1529⟩,⟨(R Z2501 u104 104),Z6139,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u127 Z3257 127),(R Z6846 u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4496,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R Z1813 u100 100),(R Z5601 u106 106),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2672 u36 36),Z6335,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3495,Z7163,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3732,Z7626,(R (R Z190 u84 84) u100 100)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z4860 u36 36) u100 100),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R Z2134 u106 106),(R Z5807 u48 48),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2984,Z6587,Z2984,Z2984⟩⟩,⟨⟨Z459,Z3885,Z7816,Z459⟩,⟨(R u92 (R Z1442 u84 84) 92),(R (R (R Z5237 u36 36) u84 84) u100 100),(R u92 (R Z1442 u84 84) 92),(R u92 (R Z1442 u84 84) 92)⟩,⟨Z2338,Z5968,Z2338,Z2338⟩,⟨(R u127 Z3163 127),Z6735,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z694,(R Z4302 u86 86),Z694,Z694⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5393 u48 48) u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2530 113),(R Z6164 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3294 127),Z6878,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z922,(R (R Z4554 u36 36) u100 100),Z922,Z922⟩,⟨Z1901,(R (R Z5711 u36 36) u100 100),Z1901,Z1901⟩,⟨(R u113 Z2743 113),Z6416,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3561,(R Z7330 u118 118),Z3561,Z3561⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33763 ok33763)
