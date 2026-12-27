import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s35566 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3449251) (lf 1062947375842918450) (lf 57349)) (node (lf 10805813401) (lf 8265069170114444247064) (lf 10805813401) (lf 10805813401)) (node (lf 133605361377491) (lf 105012756086796) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577650871) (lf 120952453464072) (lf 16577650871) (lf 16577650871))) (node (node (lf 7453250302387237781643) (lf 548908) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1433647) (lf 1135007169977434156) (lf 1433647) (lf 1433647)) (node (lf 6510321693) (lf 860285396368900132) (lf 6510321693) (lf 6510321693)) (node (lf 1007735) (lf 1098955282677366796) (lf 1007735) (lf 1007735))) (node (node (lf 1946361877) (lf 7600743184681767469072) (lf 1946361877) (lf 1946361877)) (node (lf 93696104730988573316399126) (lf 9298167915131978907694) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 7852564517) (lf 6979838000) (lf 7852564517) (lf 7852564517)) (node (lf 3424537) (lf 1098959680724041748) (lf 3424537) (lf 3424537))) (node (node (lf 14698373275) (lf 131951059927056) (lf 14698373275) (lf 14698373275)) (node (lf 1581247) (lf 119861129461846) (lf 1581247) (lf 1581247)) (node (lf 16040943791) (lf 129755190755398) (lf 16040943791) (lf 16040943791)) (node (lf 3195205) (lf 93463186374698) (lf 3195205) (lf 3195205)))) (node (node (node (lf 7158066364012550996100) (lf 3506559) (lf 120952453644356) (lf 7158066364012550996100)) (node (lf 1400995) (lf 1116978477548273692) (lf 1400995) (lf 1400995)) (node (lf 7852498965) (lf 990868890211549196) (lf 7852498965) (lf 7852498965)) (node (lf 17249018041) (lf 111057654333448) (lf 17249018041) (lf 17249018041))) (node (node (lf 85771571798148) (lf 1008913530592428078) (lf 85771571798148) (lf 85771571798148)) (node (lf 26941189365777) (lf 13825065004) (lf 26941189365777) (lf 26941189365777)) (node (lf 778331) (lf 105014367158308) (lf 778331) (lf 778331)) (node (lf 2023647) (lf 9002956940865608237068) (lf 2023647) (lf 2023647))) (node (node (lf 3691192343) (lf 8855139796094808195088) (lf 3691192343) (lf 3691192343)) (node (lf 8120639543) (lf 131953610063926) (lf 8120639543) (lf 8120639543)) (node (lf 13282196226605860044900) (lf 1004423675128807474) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3178789) (lf 765702101304426532) (lf 3178789) (lf 3178789))) (node (node (lf 88521223348365) (lf 6862891440528599253016) (lf 88521223348365) (lf 88521223348365)) (node (lf 680003) (lf 8855446074954330406990) (lf 680003) (lf 680003)) (node (lf 13577380161132188991536) (lf 1062972121699680338) (lf 13577380161132188991536) (lf 13577380161132188991536)) (node (lf 3457359) (lf 1062942977796128810) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1105927) (lf 1116982327450206224) (lf 9003074068540780544074) (lf 1105927)) (node (lf 8486322024707295297670) (lf 8855301932278463594524) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 2040033) (lf 81370236190740) (lf 2040033) (lf 2040033)) (node (lf 16846250203) (lf 666609715362562060) (lf 16846250203) (lf 16846250203))) (node (node (lf 7600842263877932630150) (lf 1008911876090257472) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 63225878470707) (lf 1117012562409111596) (lf 63225878470707) (lf 63225878470707)) (node (lf 17248821469) (lf 105014769352746) (lf 17248821469) (lf 17248821469)) (node (lf 17249050873) (lf 7748380189865518874644) (lf 17249050873) (lf 17249050873))) (node (node (lf 18143619751945) (lf 7084333429808762830864) (lf 18143619751945) (lf 18143619751945)) (node (lf 136902151184537) (lf 136351925076026) (lf 136902151184537) (lf 136902151184537)) (node (lf 16846250187) (lf 105015709335608) (lf 16846250187) (lf 16846250187)) (node (lf 3440943) (lf 801730900605157412) (lf 3440943) (lf 3440943))) (node (node (lf 221199) (lf 1008889885857513496) (lf 221199) (lf 221199)) (node (lf 120410416439435) (lf 105013292728328) (lf 120410416439435) (lf 120410416439435)) (node (lf 16846315731) (lf 738667307118723080) (lf 16846315731) (lf 16846315731)) (node (lf 3375457) (lf 101162049536048) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1138699) (lf 878304192388087836) (lf 1138699) (lf 1138699)) (node (lf 837765199679471754) (lf 837765192095219756) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 120410684874907) (lf 990896931314827284) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980599021) (lf 9002758782482003574796) (lf 16980599021) (lf 16980599021))) (node (node (lf 5570207763) (lf 1008926176385433690) (lf 5570207763) (lf 5570207763)) (node (lf 7852154917) (lf 9150422825756193669166) (lf 7852154917) (lf 7852154917)) (node (lf 1892515) (lf 105015708942384) (lf 1892515) (lf 1892515)) (node (lf 3318163) (lf 1098959680723877908) (lf 3318163) (lf 3318163))) (node (node (lf 1269787) (lf 102264245534736) (lf 1269787) (lf 1269787)) (node (lf 16845856923) (lf 9298086860234290741312) (lf 16845856923) (lf 16845856923)) (node (lf 139104396091621) (lf 122610311200836) (lf 139104396091621) (lf 139104396091621)) (node (lf 3424567) (lf 9003001990056021557284) (lf 3424567) (lf 3424567))) (node (node (lf 1564823) (lf 102264782405656) (lf 1564823) (lf 1564823)) (node (lf 1843407) (lf 120952655151112) (lf 1843407) (lf 1843407)) (node (lf 138554908754148) (lf 765702099425329160) (lf 138554908754148) (lf 138554908754148)) (node (lf 3178861) (lf 111057654333488) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3219847) (lf 945857082321043512) (lf 77978150488493595035746308)) (node (lf 10805780625) (lf 8855446045267516456984) (lf 10805780625) (lf 10805780625)) (node (lf 981902380672499858) (lf 860288693293219852) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 13872528070710259515496) (lf 1062947375842476040) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 24740957921293) (lf 117660831105068) (lf 24740957921293) (lf 24740957921293)) (node (lf 91277957943850287122137102) (lf 1008908577555300396) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 139103322218715) (lf 105014366863396) (lf 139103322218715) (lf 139103322218715)) (node (lf 909407) (lf 828739301813977100) (lf 909407) (lf 909407))) (node (node (lf 237589) (lf 8855121781696298680336) (lf 237589) (lf 237589)) (node (lf 101717107859607) (lf 7084387493895012302902) (lf 101717107859607) (lf 101717107859607)) (node (lf 16443547813) (lf 134153237332016) (lf 16443547813) (lf 16443547813)) (node (lf 3375389) (lf 8117513229723985657876) (lf 3375389) (lf 3375389))) (node (node (lf 51129237020685) (lf 8855401004873196158992) (lf 51129237020685) (lf 51129237020685)) (node (lf 1581121) (lf 123159932829786) (lf 1581121) (lf 1581121)) (node (lf 8855513644349823500462) (lf 134155384815686) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3162439) (lf 1062942977795948586) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2483101701) (lf 89619861700624) (lf 115455700910148) (lf 2483101701)) (node (lf 15369281669) (lf 95667980976156) (lf 15369281669) (lf 15369281669)) (node (lf 1761367) (lf 122604942589964) (lf 1761367) (lf 1761367)) (node (lf 8389615707) (lf 120953259130888) (lf 8389615707) (lf 8389615707))) (node (node (lf 5301723147) (lf 1008913531129298998) (lf 5301723147) (lf 5301723147)) (node (lf 62125695688721) (lf 16107044908) (lf 62125695688721) (lf 62125695688721)) (node (lf 1827035) (lf 1099000915631702052) (lf 1827035) (lf 1827035)) (node (lf 9445859000902036996286) (lf 9003074034455920082956) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10268893331) (lf 819734300642869264) (lf 10268893331) (lf 10268893331)) (node (lf 4362543129) (lf 8855401025763917086774) (lf 4362543129) (lf 4362543129)) (node (lf 1621361844068098148) (lf 1098983324385181746) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3326245) (lf 9002776810074652622884) (lf 3326245) (lf 3326245))) (node (node (lf 121506840682637) (lf 8264843990133075312664) (lf 121506840682637) (lf 121506840682637)) (node (lf 56630687948871) (lf 8265123247394833252438) (lf 56630687948871) (lf 56630687948871)) (node (lf 1990771) (lf 122610311299164) (lf 1990771) (lf 1990771)) (node (lf 3391829) (lf 9003074050948594499626) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4764803079) (lf 878287699444989976) (lf 9003074072938827055186) (lf 4764803079)) (node (lf 1360036) (lf 123155772080156) (lf 1360036) (lf 1360036)) (node (lf 1794139) (lf 860288693830090772) (lf 1794139) (lf 1794139)) (node (lf 2072701) (lf 9002677717688710758412) (lf 2072701) (lf 2072701))) (node (node (lf 26939175854089) (lf 14362894422) (lf 26939175854089) (lf 26939175854089)) (node (lf 133603213631667) (lf 1135030259721961516) (lf 133603213631667) (lf 133603213631667)) (node (lf 876645) (lf 93464864260138) (lf 876645) (lf 876645)) (node (lf 17249018097) (lf 6789167512429386874900) (lf 17249018097) (lf 17249018097))) (node (node (lf 10330320810210796666888) (lf 9150368766067990708240) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 32439015923739) (lf 9150593969139103825978) (lf 32439015923739) (lf 32439015923739)) (node (lf 1941613) (lf 1098983324787834936) (lf 1941613) (lf 1941613)) (node (lf 3178801) (lf 945846087204765732) (lf 3178801) (lf 3178801))) (node (node (lf 778263) (lf 6715398552731947221016) (lf 778263) (lf 778263)) (node (lf 1053962173196812426) (lf 122606552645640) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 2007157) (lf 1062926485121237000) (lf 2007157) (lf 2007157)) (node (lf 3490145) (lf 111055641018416) (lf 3490145) (lf 3490145)))) (node (node (node (lf 2885902347) (lf 1135014318951071772) (lf 2885902347) (lf 2885902347)) (node (lf 8633913991695749628042) (lf 1080959575597105196) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8191345281055680184474) (lf 81370840555540) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 17249050869) (lf 765688907164893196) (lf 17249050869) (lf 17249050869))) (node (node (lf 5570453523) (lf 1117015865977405536) (lf 5570453523) (lf 5570453523)) (node (lf 7852204053) (lf 9150449847353957941294) (lf 7852204053) (lf 7852204053)) (node (lf 1990851) (lf 6375899184) (lf 1990851) (lf 1990851)) (node (lf 3211529) (lf 801722104512135188) (lf 3211529) (lf 3211529))) (node (node (lf 3959644179) (lf 9297996761853464100880) (lf 3959644179) (lf 3959644179)) (node (lf 16980074653) (lf 8265123235300205346880) (lf 16980074653) (lf 16980074653)) (node (lf 138554573168874) (lf 129755190755396) (lf 138554573168874) (lf 138554573168874)) (node (lf 3391803) (lf 8707628905994274553894) (lf 3391803) (lf 3391803))) (node (node (lf 8191210140627507527822) (lf 7896071238244798824472) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15101190289) (lf 129755190755336) (lf 15101190289) (lf 15101190289)) (node (lf 8121147479) (lf 90166933094408) (lf 8121147479) (lf 8121147479)) (node (lf 3342701) (lf 1062964968028782640) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 1597573) (lf 3416479) (lf 1062950674377523256) (lf 1597573)) (node (lf 15101075617) (lf 9298239960631389061144) (lf 15101075617) (lf 15101075617)) (node (lf 6241804357) (lf 76972189843468) (lf 6241804357) (lf 6241804357)) (node (lf 13872528070710259417144) (lf 101162049536008) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 9887652997285959254020) (lf 123151745310764) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 131403384971407) (lf 12885426220) (lf 131403384971407) (lf 131403384971407)) (node (lf 138553499295962) (lf 90166329393188) (lf 138553499295962) (lf 138553499295962)) (node (lf 2105583) (lf 9002839847275296391180) (lf 2105583) (lf 2105583))) (node (node (lf 702645114753925252) (lf 6420169578360718196752) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 135801968320663) (lf 7896071254737473241142) (lf 135801968320663) (lf 135801968320663)) (node (lf 7047274535) (lf 105015306387506) (lf 7047274535) (lf 7047274535)) (node (lf 3490077) (lf 8707854076080038838292) (lf 3490077) (lf 3490077))) (node (node (lf 10478164982626875817996) (lf 8855446040869469945872) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 11806492703664705503264) (lf 131956428636256) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 62129722695729) (lf 111057654505546) (lf 62129722695729) (lf 62129722695729)) (node (lf 3342663) (lf 8117396148228301717546) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630618117) (lf 864770297587589136) (lf 1098999263142838340) (lf 4630618117)) (node (lf 56628540203047) (lf 9150368772665060474908) (lf 56628540203047) (lf 56628540203047)) (node (lf 14430134423) (lf 1098983321835044876) (lf 14430134423) (lf 14430134423)) (node (lf 8255135803) (lf 134148204068872) (lf 8255135803) (lf 8255135803))) (node (node (lf 9731956871) (lf 13087752250) (lf 9731956871) (lf 9731956871)) (node (lf 62126769446929) (lf 1117005965339246636) (lf 62126769446929) (lf 62126769446929)) (node (lf 1585337444088922204) (lf 91265841004582) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 8658067553) (lf 738671707447132180) (lf 8658067553) (lf 8658067553))) (node (node (lf 12282159251) (lf 927820693310373904) (lf 12282159251) (lf 12282159251)) (node (lf 12953526455) (lf 9150666024534118629430) (lf 12953526455) (lf 12953526455)) (node (lf 8255266891) (lf 101161445654584) (lf 8255266891) (lf 8255266891)) (node (lf 3309863) (lf 90164651491364) (lf 3309863) (lf 3309863))) (node (node (lf 14832345237) (lf 783709901133545496) (lf 14832345237) (lf 14832345237)) (node (lf 12027736546106338197510) (lf 9150666047623862812768) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8255332403) (lf 1099000919389798492) (lf 8255332403) (lf 8255332403)) (node (lf 3424599) (lf 97863514603568) (lf 3424599) (lf 3424599)))) (node (node (node (lf 91269532598407) (lf 10939990040) (lf 91269532598407) (lf 91269532598407)) (node (lf 32438747504683) (lf 8265069172313467502620) (lf 32438747504683) (lf 32438747504683)) (node (lf 67626072629275) (lf 105013293137940) (lf 67626072629275) (lf 67626072629275)) (node (lf 14020102025499227619436) (lf 738667309266403340) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 26940249612297) (lf 16107724912) (lf 26940249612297) (lf 26940249612297)) (node (lf 1089973376620322978) (lf 7084369475098456277038) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1892581) (lf 1004418177033715754) (lf 1892581) (lf 1892581)) (node (lf 17248821441) (lf 828743699055116308) (lf 17248821441) (lf 17248821441))) (node (node (lf 10330428900450345582600) (lf 100065222246416) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 11585104751532957909034) (lf 117660629778496) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 68727060930605) (lf 14965850180) (lf 68727060930605) (lf 68727060930605)) (node (lf 3162419) (lf 1098968476817063972) (lf 3162419) (lf 3162419))) (node (node (lf 1319055) (lf 8855220865286147522584) (lf 1319055) (lf 1319055)) (node (lf 43435743043599) (lf 105015306240008) (lf 43435743043599) (lf 43435743043599)) (node (lf 991349) (lf 81367081844744) (lf 991349) (lf 991349)) (node (lf 3228003) (lf 129749620391984) (lf 3228003) (lf 3228003)))) (node (node (node (lf 10403029131) (lf 107214597963820) (lf 10403029131) (lf 10403029131)) (node (lf 24741897609229) (lf 864791188308672556) (lf 24741897609229) (lf 24741897609229)) (node (lf 1810525) (lf 1062972117538930708) (lf 1810525) (lf 1810525)) (node (lf 139104664527069) (lf 801717702841729036) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14161191059) (lf 1135043458626453624) (lf 14161191059) (lf 14161191059)) (node (lf 1387172460663029780) (lf 136351119769646) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 7315726437) (lf 111063492804656) (lf 7315726437) (lf 7315726437)) (node (lf 3244301) (lf 7748461254658811691028) (lf 3244301) (lf 3244301))) (node (node (lf 10537361555) (lf 8043645186436697161744) (lf 10537361555) (lf 10537361555)) (node (lf 138551351525532) (lf 9298167925027583557696) (lf 138551351525532) (lf 138551351525532)) (node (lf 7584211023) (lf 134155384815684) (lf 7584211023) (lf 7584211023)) (node (lf 3350935) (lf 1098969576328527910) (lf 3350935) (lf 3350935))) (node (node (lf 4362346525) (lf 9150449835259330035736) (lf 4362346525) (lf 4362346525)) (node (lf 131956429406352) (lf 860268902083624972) (lf 131956429406352) (lf 131956429406352)) (node (lf 16712130803) (lf 93461709930504) (lf 16712130803) (lf 16712130803)) (node (lf 3457393) (lf 1098999263142838320) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1204363) (lf 3383707) (lf 1062950674377801784) (lf 1204363)) (node (lf 352291) (lf 864776894657429532) (lf 352291) (lf 352291)) (node (lf 5570600981) (lf 122604942311436) (lf 5570600981) (lf 5570600981)) (node (lf 16712130745) (lf 120952453627912) (lf 16712130745) (lf 16712130745))) (node (node (lf 702640716170477700) (lf 136352529055788) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1071961176664260750) (lf 1008911876090232876) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 138553297944732) (lf 945860936114782244) (lf 138553297944732) (lf 138553297944732)) (node (lf 2056431) (lf 1062926485121712140) (lf 2056431) (lf 2056431))) (node (node (lf 85772108734596) (lf 85771570872336) (lf 85772108734596) (lf 85772108734596)) (node (lf 9076653868811560468630) (lf 9150449851752004452406) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135255904018598) (lf 122607492448306) (lf 135255904018598) (lf 135255904018598)) (node (lf 3440927) (lf 9003074038853966594068) (lf 3440927) (lf 3440927))) (node (node (lf 10537361557) (lf 9298239956233342550032) (lf 10537361557) (lf 10537361557)) (node (lf 1153027620231119008) (lf 138554572243056) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 111225898279995991999184944) (lf 1004423677276291154) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (node (lf 3293515) (lf 990885382684442666) (lf 3293515) (lf 3293515)))) (node (node (node (lf 10000375941) (lf 13087408144) (lf 990907372917112902) (lf 10000375941)) (node (lf 11745419399) (lf 8264961085922410414108) (lf 11745419399) (lf 11745419399)) (node (lf 16711950551) (lf 860278798225293332) (lf 16711950551) (lf 16711950551)) (node (lf 16980599003) (lf 666609713886167052) (lf 16980599003) (lf 16980599003))) (node (node (lf 13892706443) (lf 12886237248) (lf 13892706443) (lf 13892706443)) (node (lf 1466419) (lf 1117010363385823276) (lf 1466419) (lf 1466419)) (node (lf 1585337444088922144) (lf 105014501376038) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 8658034753) (lf 8707601874500905631764) (lf 8658034753) (lf 8658034753))) (node (node (lf 14429905047) (lf 1116971880478507024) (lf 14429905047) (lf 14429905047)) (node (lf 16711622839) (lf 7896071256936496496698) (lf 16711622839) (lf 16711622839)) (node (lf 15906726091) (lf 122607895101496) (lf 15906726091) (lf 15906726091)) (node (lf 3309867) (lf 1062939679261065252) (lf 3309867) (lf 3309867))) (node (node (lf 270359) (lf 10200907800) (lf 270359) (lf 270359)) (node (lf 12175256455500754599946) (lf 105014367084580) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16443662547) (lf 134155384815720) (lf 16443662547) (lf 16443662547)) (node (lf 3391835) (lf 101159767834672) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1188959098322862084) (lf 1080971123154092056) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 90068884478223274941366282) (lf 9298167905236374257692) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 138003542139083) (lf 1004413777510744084) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105067245805) (lf 8707601870102859120652) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10805715085) (lf 1080977173353726030) (lf 10805715085) (lf 10805715085)) (node (lf 3825623077) (lf 9150404811357684154414) (lf 3825623077) (lf 3825623077)) (node (lf 1876131) (lf 1062972119015325738) (lf 1876131) (lf 1876131)) (node (lf 3195139) (lf 945837291111579668) (lf 3195139) (lf 3195139))) (node (node (lf 10805780629) (lf 8855256889685120040976) (lf 10805780629) (lf 10805780629)) (node (lf 12550824091) (lf 136352327729216) (lf 12550824091) (lf 12550824091)) (node (lf 13429788193594314407980) (lf 115461539381316) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3506485) (lf 8707773020082839044132) (lf 3506485) (lf 3506485))) (node (node (lf 1269903) (lf 100065759117336) (lf 1269903) (lf 1269903)) (node (lf 13893197967) (lf 14965833736) (lf 13893197967) (lf 13893197967)) (node (lf 1135043461982863588) (lf 990873288056143880) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3211625) (lf 120952453644336) (lf 3211625) (lf 3211625)))) (node (node (node (lf 13624270987) (lf 105564055535660) (lf 13624270987) (lf 13624270987)) (node (lf 59926672416805) (lf 981884780365135916) (lf 59926672416805) (lf 59926672416805)) (node (lf 8389369947) (lf 860280998322323492) (lf 8389369947) (lf 8389369947)) (node (lf 9445872513900345131228) (lf 945832893065068556) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14161240211) (lf 6715299469142098378768) (lf 14161240211) (lf 14161240211)) (node (lf 93694038668630720082395158) (lf 9150548926545760272430) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 7852630117) (lf 115455096930352) (lf 7852630117) (lf 7852630117)) (node (lf 3490065) (lf 945837291111743508) (lf 3490065) (lf 3490065))) (node (node (lf 12550627475) (lf 9298023783451228373008) (lf 12550627475) (lf 12550627475)) (node (lf 532543) (lf 117661569302606) (lf 532543) (lf 532543)) (node (lf 16175194343) (lf 122609640030278) (lf 16175194343) (lf 16175194343)) (node (lf 3506497) (lf 9003074048749571244070) (lf 3506497) (lf 3506497))) (node (node (lf 6509830169) (lf 123155503644696) (lf 6509830169) (lf 6509830169)) (node (lf 5839151123) (lf 738667311078342668) (lf 5839151123) (lf 5839151123)) (node (lf 16577880279) (lf 101158828245000) (lf 16577880279) (lf 16577880279)) (node (lf 3252619) (lf 9002839868166017318962) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 90117) (lf 3506553) (lf 1098976173398753330) (lf 90117)) (node (lf 10805813393) (lf 8855364980474223640600) (lf 10805813393) (lf 10805813393)) (node (lf 133605092909203) (lf 76972189679628) (lf 133605092909203) (lf 133605092909203)) (node (lf 9150697582724241866934) (lf 6979715080) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1155085) (lf 1597484) (lf 1155085) (lf 1155085)) (node (lf 26941189349415) (lf 864793387331960876) (lf 26941189349415) (lf 26941189349415)) (node (lf 68725987057693) (lf 1004400584444756004) (lf 68725987057693) (lf 68725987057693)) (node (lf 1007727) (lf 801717706465624076) (lf 1007727) (lf 1007727))) (node (node (lf 1946361877) (lf 7895891089861657165840) (lf 1946361877) (lf 1946361877)) (node (lf 101717107957927) (lf 9150666020136072118318) (lf 101717107957927) (lf 101717107957927)) (node (lf 6778560549) (lf 12818645040) (lf 6778560549) (lf 6778560549)) (node (lf 3490073) (lf 990873288056553492) (lf 3490073) (lf 3490073))) (node (node (lf 8043618171440365453450) (lf 136349106503696) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564859) (lf 123159664394326) (lf 1564859) (lf 1564859)) (node (lf 16040911055) (lf 129749620613190) (lf 16040911055) (lf 16040911055)) (node (lf 3227973) (lf 945849385739485226) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1089541) (lf 3539327) (lf 129749620408388) (lf 1089541)) (node (lf 1466531) (lf 1134992876326191132) (lf 1466531) (lf 1466531)) (node (lf 7852302357) (lf 1004423672578670604) (lf 7852302357) (lf 7852302357)) (node (lf 1153058410315284664) (lf 1062960569982205960) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1171471) (lf 1080971124630487086) (lf 1171471) (lf 1171471)) (node (lf 62125695688749) (lf 14362001452) (lf 62125695688749) (lf 62125695688749)) (node (lf 778327) (lf 1062954526426628132) (lf 778327) (lf 778327)) (node (lf 2023615) (lf 9003001976861882023948) (lf 2023615) (lf 2023615))) (node (node (lf 5838675991) (lf 9150287701274697891856) (lf 5838675991) (lf 5838675991)) (node (lf 35737953558553) (lf 136351656640566) (lf 35737953558553) (lf 35737953558553)) (node (lf 1621357445551800420) (lf 105015306682418) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3195173) (lf 8117333094534983532580) (lf 3195173) (lf 3195173))) (node (node (lf 10805813397) (lf 7084252369413516525592) (lf 10805813397) (lf 10805813397)) (node (lf 1663171) (lf 9150593980134220103758) (lf 1663171) (lf 1663171)) (node (lf 16175194349) (lf 1098993770618060882) (lf 16175194349) (lf 16175194349)) (node (lf 3490127) (lf 9002920928561263624234) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1006706695) (lf 1116999919636250640) (lf 990907373722501202) (lf 1006706695)) (node (lf 12416508069) (lf 113260167282716) (lf 12416508069) (lf 12416508069)) (node (lf 1843353) (lf 122605479002132) (lf 1843353) (lf 1843353)) (node (lf 16846250171) (lf 7748299120674179547148) (lf 16846250171) (lf 16846250171))) (node (node (lf 1187857) (lf 1080969474624847936) (lf 1187857) (lf 1187857)) (node (lf 63225878437907) (lf 1135026961187029036) (lf 63225878437907) (lf 63225878437907)) (node (lf 2105569) (lf 122606955397162) (lf 2105569) (lf 2105569)) (node (lf 17249050865) (lf 8707610881700160389140) (lf 17249050865) (lf 17249050865))) (node (node (lf 31337759285257) (lf 95667175669776) (lf 31337759285257) (lf 31337759285257)) (node (lf 16711622809) (lf 138550948364346) (lf 16711622809) (lf 16711622809)) (node (lf 16846250155) (lf 101162049855544) (lf 16846250155) (lf 16846250155)) (node (lf 3457327) (lf 8707664933691781955620) (lf 3457327) (lf 3457327))) (node (node (lf 778267) (lf 1080947480969183256) (lf 778267) (lf 778267)) (node (lf 1053962173398212802) (lf 81370235961352) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16846315699) (lf 765688905285599240) (lf 16846315699) (lf 16846315699)) (node (lf 3408225) (lf 1062950674377408560) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1812045835) (lf 13087506460) (lf 1812045835) (lf 1812045835)) (node (lf 1053944579064422562) (lf 864786790262095916) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 138003407855771) (lf 990873288258060308) (lf 138003407855771) (lf 138003407855771)) (node (lf 16980599005) (lf 765688905688498188) (lf 16980599005) (lf 16980599005))) (node (node (lf 3422740499) (lf 1080983770423492698) (lf 3422740499) (lf 3422740499)) (node (lf 7852154901) (lf 105564793733166) (lf 7852154901) (lf 7852154901)) (node (lf 1990891) (lf 122607894986800) (lf 1990891) (lf 1990891)) (node (lf 3326211) (lf 801722102096216084) (lf 3326211) (lf 3326211))) (node (node (lf 1946378259) (lf 8264979093723850162192) (lf 1946378259) (lf 1946378259)) (node (lf 9224227823600260169882) (lf 8265105220901695832128) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1135039063399416036) (lf 12818645060) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3506487) (lf 1062939679261524004) (lf 3506487) (lf 3506487))) (node (node (lf 1826967) (lf 8264979098121896673304) (lf 1826967) (lf 1826967)) (node (lf 1974479) (lf 12818645000) (lf 1974479) (lf 1974479)) (node (lf 138555110105316) (lf 90163174998024) (lf 138555110105316) (lf 138555110105316)) (node (lf 3195245) (lf 1098989367538040880) (lf 3195245) (lf 3195245))))) (node (node (node (node (lf 1106053) (lf 3244411) (lf 101162049634360) (lf 1106053)) (node (lf 12953329817) (lf 9150593950447406153752) (lf 12953329817) (lf 12953329817)) (node (lf 1089988771729391762) (lf 828739303625916428) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 113643749955258445950943288) (lf 1098976173398310920) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 80999653353768227677749252) (lf 119859854393388) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 91277957943849737030778894) (lf 1080966172666970156) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 123709890977949) (lf 90166329376804) (lf 123709890977949) (lf 123709890977949)) (node (lf 115457138689183988937637950) (lf 8117396131735627300876) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 86321931657363) (lf 9150269686876188377104) (lf 86321931657363) (lf 86321931657363)) (node (lf 135802102669479) (lf 102266795671606) (lf 135802102669479) (lf 135802102669479)) (node (lf 134156258156708) (lf 134148203995184) (lf 134156258156708) (lf 134156258156708)) (node (lf 3391773) (lf 8707809040083765051412) (lf 3391773) (lf 3391773))) (node (node (lf 10477894764999764770828) (lf 9298122862643030704144) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 11806208975238511067168) (lf 131956025983066) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 1974385) (lf 1004418179181199434) (lf 1974385) (lf 1974385)) (node (lf 3211591) (lf 1098971775351783466) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630585349) (lf 107212047745040) (lf 1098993765584617540) (lf 4630585349)) (node (lf 125355399856260) (lf 8043564128240474112028) (lf 125355399856260) (lf 125355399856260)) (node (lf 12618104422856248672278) (lf 1062926485121654796) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8389615675) (lf 1062970465587003400) (lf 8389615675) (lf 8389615675))) (node (node (lf 5301723143) (lf 1080963977066709046) (lf 5301723143) (lf 5301723143)) (node (lf 35737416605713) (lf 16643981356) (lf 35737416605713) (lf 35737416605713)) (node (lf 1827031) (lf 105014500917286) (lf 1827031) (lf 1827031)) (node (lf 2105473) (lf 6272631656766815633428) (lf 2105473) (lf 2105473))) (node (node (lf 10268893319) (lf 837748699420786704) (lf 10268893319) (lf 10268893319)) (node (lf 8120705081) (lf 8265123229802647207990) (lf 8120705081) (lf 8120705081)) (node (lf 1925227) (lf 1098976173398679602) (lf 1925227) (lf 1925227)) (node (lf 3162407) (lf 801730896981262372) (lf 3162407) (lf 3162407))) (node (node (lf 14832378013) (lf 8855139800492854706200) (lf 14832378013) (lf 14832378013)) (node (lf 47834057990151) (lf 9150593984532266614870) (lf 47834057990151) (lf 47834057990151)) (node (lf 7852679251) (lf 1062970465587028060) (lf 7852679251) (lf 7852679251)) (node (lf 3424597) (lf 828760191729549360) (lf 3424597) (lf 3424597)))) (node (node (node (lf 4765048839) (lf 89620398571544) (lf 1098999263142936668) (lf 4765048839)) (node (lf 1507494) (lf 131951865233436) (lf 1507494) (lf 1507494)) (node (lf 51133398278219) (lf 105013293121556) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727732019293) (lf 6272631652368769122316) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 18143082815497) (lf 14631329882) (lf 18143082815497) (lf 18143082815497)) (node (lf 133602945163411) (lf 1117024657037197356) (lf 133602945163411) (lf 133602945163411)) (node (lf 876647) (lf 122606955561002) (lf 876647) (lf 876647)) (node (lf 17249018049) (lf 8707628896098669903892) (lf 17249018049) (lf 17249018049))) (node (node (lf 10330428900450345598996) (lf 9297942718657935556624) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 67623924949019) (lf 9150666026733141884986) (lf 67623924949019) (lf 67623924949019)) (node (lf 68727060930667) (lf 1099000916973879352) (lf 68727060930667) (lf 68727060930667)) (node (lf 3244337) (lf 990882084149559332) (lf 3244337) (lf 3244337))) (node (node (lf 86441664369572614215221262) (lf 6862972505321892069400) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8634058124478159274122) (lf 105014500835336) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727597867123) (lf 1098955282677071880) (lf 68727597867123) (lf 68727597867123)) (node (lf 3514795) (lf 115454224400432) (lf 3514795) (lf 3514795)))) (node (node (node (lf 5033385995) (lf 95668450738220) (lf 5033385995) (lf 5033385995)) (node (lf 26941055131685) (lf 1116988373152940076) (lf 26941055131685) (lf 26941055131685)) (node (lf 9224371956933029675162) (lf 122605479460884) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224653533) (lf 765688909446594572) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10134659219) (lf 1117024659922944112) (lf 10134659219) (lf 10134659219)) (node (lf 7852040213) (lf 9298023799943902789678) (lf 7852040213) (lf 7852040213)) (node (lf 1990819) (lf 14965833776) (lf 1990819) (lf 1990819)) (node (lf 3293449) (lf 8707664924895688933396) (lf 3293449) (lf 3293449))) (node (node (lf 6107127827) (lf 105562780467216) (lf 6107127827) (lf 6107127827)) (node (lf 16980123805) (lf 8855419045659984740416) (lf 16980123805) (lf 16980123805)) (node (lf 138554371817700) (lf 129749620613188) (lf 138554371817700) (lf 138554371817700)) (node (lf 3440955) (lf 91264163119142) (lf 3440955) (lf 3440955))) (node (node (lf 1318945) (lf 8043645190834743672856) (lf 1318945) (lf 1318945)) (node (lf 1974497) (lf 129749620613128) (lf 1974497) (lf 1974497)) (node (lf 8121147447) (lf 1062939679260966920) (lf 8121147447) (lf 8121147447)) (node (lf 3375473) (lf 1098993765584617520) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1138823) (lf 3441021) (lf 1098979471933358136) (lf 1138823)) (node (lf 8265006124671490523280) (lf 9298275989428408090648) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 7852499027) (lf 122604942295052) (lf 7852499027) (lf 7852499027)) (node (lf 13872528070710125199416) (lf 1062950674377408520) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 86321394720907) (lf 123158389325868) (lf 86321394720907) (lf 86321394720907)) (node (lf 131403384938639) (lf 927847081589604396) (lf 131403384938639) (lf 131403384938639)) (node (lf 123160135155868) (lf 122606552924196) (lf 123160135155868) (lf 123160135155868)) (node (lf 2105567) (lf 990868890010025996) (lf 2105567) (lf 2105567))) (node (node (lf 85772108734610) (lf 6715317483540607893520) (lf 85772108734610) (lf 85772108734610)) (node (lf 9076653869361651925158) (lf 8043645207327418089526) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6912794663) (lf 97862910771250) (lf 6912794663) (lf 6912794663)) (node (lf 3522845) (lf 9003001981259928535060) (lf 3522845) (lf 3522845))) (node (node (lf 10478164980977407000588) (lf 9150593946049359642640) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 96718788228421268019740704) (lf 136354475212896) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 70926084186161) (lf 1062960569982378058) (lf 70926084186161) (lf 70926084186161)) (node (lf 3162443) (lf 828755796904312874) (lf 3162443) (lf 3162443)))) (node (node (node (lf 2483200005) (lf 864780748316999696) (lf 129749620686916) (lf 2483200005)) (node (lf 10847144907794593103878) (lf 9297942725255005323292) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 16577650839) (lf 1099000914021089292) (lf 16577650839) (lf 16577650839)) (node (lf 114248065300118170422165562) (lf 1099008059235991560) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 11745239183) (lf 1008913531397734458) (lf 11745239183) (lf 11745239183)) (node (lf 11215908654132681342992) (lf 1135020364117164076) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1585320401457348640) (lf 122606687125542) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 8658067521) (lf 7748371182666264117268) (lf 8658067521) (lf 8658067521))) (node (node (lf 14429642899) (lf 963849490866208784) (lf 14429642899) (lf 14429642899)) (node (lf 106115288719513) (lf 9298239977124063477814) (lf 106115288719513) (lf 106115288719513)) (node (lf 7181262891) (lf 122607895085112) (lf 7181262891) (lf 7181262891)) (node (lf 3326247) (lf 945846087204601892) (lf 3326247) (lf 3326247))) (node (node (lf 14832345229) (lf 819738698689380376) (lf 14832345229) (lf 14832345229)) (node (lf 12027736550504384708614) (lf 9298240000213807661152) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7718199347) (lf 129755190755432) (lf 7718199347) (lf 7718199347)) (node (lf 3490135) (lf 1062947375842476080) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13745036271623) (lf 13087473688) (lf 13745036271623) (lf 13745036271623)) (node (lf 32438747488267) (lf 8265123215508996046876) (lf 32438747488267) (lf 32438747488267)) (node (lf 104576584825608357357961242) (lf 81370236370964) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 14020102025499227619420) (lf 738667309400621068) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 10035244966473436872716) (lf 16644595832) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 1089971177395601554) (lf 100067235512366) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1925349) (lf 990896932791222314) (lf 1925349) (lf 1925349)) (node (lf 9482761497348356702400) (lf 81368424251412) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 101715094462613) (lf 7600878292670588829712) (lf 101715094462613) (lf 101715094462613)) (node (lf 11585104751532957909018) (lf 119859653066816) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 13429788193594314408036) (lf 111063492804676) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3375413) (lf 1062939679261245476) (lf 3375413) (lf 3375413))) (node (node (lf 1564833) (lf 9150368770466037219352) (lf 1564833) (lf 1564833)) (node (lf 12322920488879339945998) (lf 105015708942344) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1024117) (lf 801722100888010760) (lf 1024117) (lf 1024117)) (node (lf 3309923) (lf 134148203774000) (lf 3309923) (lf 3309923)))) (node (node (node (lf 11476770955) (lf 102258474057763) (lf 11476770955) (lf 11476770955)) (node (lf 59926403964965) (lf 12214255660) (lf 59926403964965) (lf 59926403964965)) (node (lf 6510321755) (lf 1098983322371915796) (lf 6510321755) (lf 6510321755)) (node (lf 16980549869) (lf 828739301008605196) (lf 16980549869) (lf 16980549869))) (node (node (lf 12013723795) (lf 5756068777307456864272) (lf 12013723795) (lf 12013723795)) (node (lf 1387172460260261908) (lf 138550143057966) (lf 1387172460260261908) (lf 1387172460260261908)) (node (lf 7852597349) (lf 111057050353712) (lf 7852597349) (lf 7852597349)) (node (lf 3293453) (lf 828743702276407316) (lf 3293453) (lf 3293453))) (node (node (lf 10537361547) (lf 8265006115321614434320) (lf 10537361547) (lf 10537361547)) (node (lf 16912957596) (lf 9150666030031676768320) (lf 16912957596) (lf 16912957596)) (node (lf 7584210991) (lf 111057050353734) (lf 7584210991) (lf 7584210991)) (node (lf 3375425) (lf 945847186716393510) (lf 3375425) (lf 3375425))) (node (node (lf 6509830173) (lf 9298023787849274884120) (lf 6509830173) (lf 6509830173)) (node (lf 1728595) (lf 666609717040283660) (lf 1728595) (lf 1728595)) (node (lf 16712130791) (lf 93465468026888) (lf 16712130791) (lf 16712130791)) (node (lf 3482023) (lf 129749620686896) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1335435) (lf 3408255) (lf 1098979471933636664) (lf 1335435)) (node (lf 417827) (lf 10469343260) (lf 417827) (lf 417827)) (node (lf 7852417045) (lf 1004413776973873164) (lf 7852417045) (lf 7852417045)) (node (lf 17249018101) (lf 6979878920) (lf 17249018101) (lf 17249018101))) (node (node (lf 79174300680324) (lf 138546786959395) (lf 79174300680324) (lf 79174300680324)) (node (lf 1071961176664227982) (lf 1080969471201902636) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 138553499295900) (lf 1004418176631062564) (lf 138553499295900) (lf 138553499295900)) (node (lf 2056415) (lf 1098955282677547020) (lf 2056415) (lf 2056415))) (node (node (lf 1237015) (lf 7600761199080276983824) (lf 1237015) (lf 1237015)) (node (lf 1515577) (lf 9298023804341949300790) (lf 1515577) (lf 1515577)) (node (lf 66528037642343) (lf 1004413779524010034) (lf 66528037642343) (lf 66528037642343)) (node (lf 3473695) (lf 765702099828031524) (lf 3473695) (lf 3473695))) (node (node (lf 121506572230805) (lf 9298275985030361579536) (lf 121506572230805) (lf 121506572230805)) (node (lf 565315) (lf 138555109113976) (lf 565315) (lf 565315)) (node (lf 13577312605488510992432) (lf 115455701016658) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3342667) (lf 93465468239914) (lf 3342667) (lf 3342667)))) (node (node (node (lf 11074117765) (lf 1008913528579162128) (lf 1098999263142838342) (lf 11074117765)) (node (lf 15503581351) (lf 8855256896282189807644) (lf 15503581351) (lf 15503581351)) (node (lf 15101255833) (lf 860280997248581652) (lf 15101255833) (lf 15101255833)) (node (lf 16980598971) (lf 6567707499954620760076) (lf 16980598971) (lf 16980598971))) (node (node (lf 11745222791) (lf 12885450816) (lf 11745222791) (lf 11745222791)) (node (lf 3959873587) (lf 1135024762163740716) (lf 3959873587) (lf 3959873587)) (node (lf 1843421) (lf 1062954526560845862) (lf 1843421) (lf 1843421)) (node (lf 8657969249) (lf 9002749779680795328532) (lf 8657969249) (lf 8657969249))) (node (node (lf 7896026202252887867526) (lf 1134986279256424464) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 136901614297241) (lf 8265006138411358617658) (lf 136901614297241) (lf 136901614297241)) (node (lf 15906726059) (lf 1004418177973239864) (lf 15906726059) (lf 15906726059)) (node (lf 3326251) (lf 1098968476816900132) (lf 3326251) (lf 3326251))) (node (node (lf 270351) (lf 927825091356885016) (lf 270351) (lf 270351)) (node (lf 12175328513094792527882) (lf 12818571332) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16443662515) (lf 1099008059235991647) (lf 16443662515) (lf 16443662515)) (node (lf 3490139) (lf 909828284765110320) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1188963496369373188) (lf 89620667007004) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 90068884532266470469812234) (lf 9150666010240467468316) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 121510733373595) (lf 945860935041040404) (lf 121510733373595) (lf 121510733373595)) (node (lf 139105067245789) (lf 9002749775282748817420) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 87970662170764) (lf 1008923977362178134) (lf 87970662170764) (lf 87970662170764)) (node (lf 3825623061) (lf 9297978763947629002798) (lf 3825623061) (lf 3825623061)) (node (lf 1925351) (lf 1098983323848310826) (lf 1925351) (lf 1925351)) (node (lf 3219847) (lf 990873288056373268) (lf 3219847) (lf 3219847))) (node (node (lf 12416393365) (lf 9150404794865009737744) (lf 12416393365) (lf 12416393365)) (node (lf 16845856947) (lf 138551351017536) (lf 16845856947) (lf 16845856947)) (node (lf 13429788191944845590572) (lf 115455096930372) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3522869) (lf 8117513238520078680100) (lf 3522869) (lf 3522869))) (node (node (lf 1564827) (lf 8264961083723387158552) (lf 1564827) (lf 1564827)) (node (lf 16040714383) (lf 12818366472) (lf 16040714383) (lf 16040714383)) (node (lf 1135043461982863588) (lf 81370839941128) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3228009) (lf 6979895344) (lf 3228009) (lf 3228009)))) (node (node (node (lf 11476885643) (lf 105557613084716) (lf 11476885643) (lf 11476885643)) (node (lf 59926672416781) (lf 1008906378532012076) (lf 59926672416781) (lf 59926672416781)) (node (lf 6241869853) (lf 1004396186398179364) (lf 6241869853) (lf 6241869853)) (node (lf 1056887) (lf 990868890009862156) (lf 1056887) (lf 1056887))) (node (node (lf 14161436819) (lf 6862873421732043227152) (lf 14161436819) (lf 14161436819)) (node (lf 93696104730989123407855654) (lf 9298140893534214635566) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 7315693637) (lf 122609640030256) (lf 7315693637) (lf 7315693637)) (node (lf 3522833) (lf 990873288056537108) (lf 3522833) (lf 3522833))) (node (node (lf 14698111123) (lf 117657408552976) (lf 14698111123) (lf 14698111123)) (node (lf 516155) (lf 123159127523406) (lf 516155) (lf 516155)) (node (lf 16175194319) (lf 120952655151174) (lf 16175194319) (lf 16175194319)) (node (lf 3522881) (lf 801734195516145706) (lf 3522881) (lf 3522881))) (node (node (lf 4362346513) (lf 131951596797976) (lf 4362346513) (lf 4362346513)) (node (lf 63228026216531) (lf 1004392886252634124) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577880247) (lf 4563795976) (lf 16577880247) (lf 16577880247)) (node (lf 3375481) (lf 1098976173398458418) (lf 3375481) (lf 3375481)))))) (node (node (node (node (node (lf 90119) (lf 3539321) (lf 9003074055346641010738) (lf 90119)) (node (lf 12953329821) (lf 8855401009271242670104) (lf 12953329821) (lf 12953329821)) (node (lf 133605361344659) (lf 860285394758287372) (lf 133605361344659) (lf 133605361344659)) (node (lf 2039929) (lf 129749620228104) (lf 2039929) (lf 2039929))) (node (node (lf 15944059559947) (lf 113260637044780) (lf 15944059559947) (lf 15944059559947)) (node (lf 26941189316623) (lf 12482723884) (lf 26941189316623) (lf 26941189316623)) (node (lf 8389369885) (lf 860288694903832612) (lf 8389369885) (lf 8389369885)) (node (lf 1007711) (lf 8707664920497642422284) (lf 1007711) (lf 1007711))) (node (node (lf 1677893637) (lf 8043465042451602014224) (lf 1677893637) (lf 1677893637)) (node (lf 101717107957911) (lf 9298239972726016966702) (lf 101717107957911) (lf 101717107957911)) (node (lf 16443613413) (lf 129749620351024) (lf 16443613413) (lf 16443613413)) (node (lf 3522841) (lf 1062930883168223252) (lf 3522841) (lf 3522841))) (node (node (lf 1286173) (lf 138548129792016) (lf 1286173) (lf 1286173)) (node (lf 1564855) (lf 131955757547606) (lf 1564855) (lf 1564855)) (node (lf 16040911023) (lf 129757338239046) (lf 16040911023) (lf 16040911023)) (node (lf 3293509) (lf 990885382684278826) (lf 3293509) (lf 3293509)))) (node (node (node (lf 872488965) (lf 734170311808974864) (lf 134148203790404) (lf 872488965)) (node (lf 1351717) (lf 6715398554930970476572) (lf 1351717) (lf 1351717)) (node (lf 1531287651155066900) (lf 105012756545548) (lf 1531287651155066900) (lf 1531287651155066900)) (node (lf 2056315) (lf 990907372917112840) (lf 2056315) (lf 2056315))) (node (node (lf 3154255887) (lf 878307492667850806) (lf 3154255887) (lf 3154255887)) (node (lf 35737416622097) (lf 14630469676) (lf 35737416622097) (lf 35737416622097)) (node (lf 778319) (lf 1062972118612672548) (lf 778319) (lf 778319)) (node (lf 1958111) (lf 1062926485121990668) (lf 1958111) (lf 1958111))) (node (node (lf 5838659603) (lf 9297861653864642740240) (lf 5838659603) (lf 5838659603)) (node (lf 66524816023607) (lf 138550679928886) (lf 66524816023607) (lf 66524816023607)) (node (lf 1621361843598311524) (lf 1062954527366152242) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3227941) (lf 765702103586127908) (lf 3227941) (lf 3227941))) (node (node (lf 121506840682645) (lf 85772107743256) (lf 121506840682645) (lf 121506840682645)) (node (lf 1728707) (lf 9150666037728258162766) (lf 1728707) (lf 1728707)) (node (lf 17248952557) (lf 1099000918718709842) (lf 17248952557) (lf 17248952557)) (node (lf 3539279) (lf 9003001993354556440618) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1543577607) (lf 702645107102547992) (lf 9003002015344788996178) (lf 1543577607)) (node (lf 12349391012) (lf 117658213859356) (lf 12349391012) (lf 12349391012)) (node (lf 2039961) (lf 860285395295158292) (lf 2039961) (lf 2039961)) (node (lf 16846119099) (lf 666609717644263436) (lf 16846119099) (lf 16846119099))) (node (node (lf 9346855575561) (lf 1080971125838446656) (lf 9346855575561) (lf 9346855575561)) (node (lf 92487031319406406267060242) (lf 1080987063388209196) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1843361) (lf 860285396771553322) (lf 1843361) (lf 1843361)) (node (lf 17249050849) (lf 9002758786880050085908) (lf 17249050849) (lf 17249050849))) (node (node (lf 31338296188937) (lf 8264925050528321617936) (lf 31338296188937) (lf 31338296188937)) (node (lf 1116998273120780440) (lf 9150548933142830039098) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 15772246187) (lf 1062950674377728056) (lf 15772246187) (lf 15772246187)) (node (lf 3506479) (lf 9002812838871671652388) (lf 3506479) (lf 3506479))) (node (node (lf 188431) (lf 1116976278525018136) (lf 188431) (lf 188431)) (node (lf 981897982089117834) (lf 105014366601224) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16309182643) (lf 76969035268104) (lf 16309182643) (lf 16309182643)) (node (lf 3440993) (lf 1098979471933243440) (lf 3440993) (lf 3440993)))) (node (node (node (lf 2885787659) (lf 1008913529384468508) (lf 2885787659) (lf 2885787659)) (node (lf 1053937981793255562) (lf 11677319212) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 138003407790235) (lf 1004423673115541524) (lf 138003407790235) (lf 138003407790235)) (node (lf 141304224719085) (lf 6789167508031340363788) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 3422773267) (lf 1135026965952036954) (lf 3422773267) (lf 3422773267)) (node (lf 3825508373) (lf 8265006131814288850990) (lf 3825508373) (lf 3825508373)) (node (lf 1925315) (lf 4563918896) (lf 1925315) (lf 1925315)) (node (lf 3350935) (lf 801722102230433812) (lf 3350935) (lf 3350935))) (node (node (lf 3959660571) (lf 8855274904083629555728) (lf 3959660571) (lf 3959660571)) (node (lf 12953542813) (lf 8855401031261475225664) (lf 12953542813) (lf 12953542813)) (node (lf 1135039063399416036) (lf 6980100164) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3522871) (lf 1098968476817358884) (lf 3522871) (lf 3522871))) (node (node (lf 1564815) (lf 8855274908481676066840) (lf 1564815) (lf 1564815)) (node (lf 1695889) (lf 6980100104) (lf 1695889) (lf 1695889)) (node (lf 2023543) (lf 801730896981164040) (lf 2023543) (lf 2023543)) (node (lf 3244397) (lf 990907372917112880) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1138821) (lf 3375485) (lf 1062950674377506872) (lf 1138821)) (node (lf 12953329809) (lf 9298167903037351002136) (lf 12953329809) (lf 12953329809)) (node (lf 1089990970752647314) (lf 1004403881369075724) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 13872528070710259515448) (lf 101159633616904) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 9887580933094851559428) (lf 123151745122339) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 96218744414351) (lf 1116994970222805036) (lf 96218744414351) (lf 96218744414351)) (node (lf 139103053766813) (lf 122606552907812) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105595) (lf 828739304229896204) (lf 2105595) (lf 2105595))) (node (node (lf 86321931657349) (lf 9297843639466133225488) (lf 86321931657349) (lf 86321931657349)) (node (lf 100617327796375) (lf 8855274924974350483510) (lf 100617327796375) (lf 100617327796375)) (node (lf 1892455) (lf 134155384815664) (lf 1892455) (lf 1892455)) (node (lf 3440925) (lf 9002956945263654748180) (lf 3440925) (lf 3440925))) (node (node (lf 85837127537679366701088780) (lf 8855419019271705673744) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 11806492703664705568816) (lf 136354072559706) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 62129856946281) (lf 990902975072010314) (lf 62129856946281) (lf 62129856946281)) (node (lf 3227975) (lf 8707664936990316838954) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1409392645) (lf 819744752043212816) (lf 120953259130948) (lf 1409392645)) (node (lf 1368103) (lf 8264925057125391384604) (lf 1368103) (lf 1368103)) (node (lf 12618104422856248573974) (lf 1062926485121916940) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8255332411) (lf 1098999263142838280) (lf 8255332411) (lf 8255332411))) (node (node (lf 5301985295) (lf 1080971125167358006) (lf 5301985295) (lf 5301985295)) (node (lf 62126769446957) (lf 16912449580) (lf 62126769446957) (lf 62126769446957)) (node (lf 1827023) (lf 860285396503117862) (lf 1827023) (lf 1827023)) (node (lf 8658067577) (lf 738671705970737172) (lf 8658067577) (lf 8658067577))) (node (node (lf 12282175639) (lf 864770297587662864) (lf 12282175639) (lf 12282175639)) (node (lf 8120639513) (lf 8855446061760190873654) (lf 8120639513) (lf 8120639513)) (node (lf 7315742795) (lf 1099000916571226162) (lf 7315742795) (lf 7315742795)) (node (lf 3211559) (lf 828752495148138532) (lf 3211559) (lf 3211559))) (node (node (lf 10537312397) (lf 9150287705672744402968) (lf 10537312397) (lf 10537312397)) (node (lf 12027736550504854511682) (lf 9298167937122211463254) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7852679219) (lf 1062972122370768988) (lf 7852679219) (lf 7852679219)) (node (lf 3359063) (lf 97861098684464) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11208351879) (lf 107212584615960) (lf 9003074078436385194076) (lf 11208351879)) (node (lf 1507492) (lf 136349911810076) (lf 1507492) (lf 1507492)) (node (lf 67626206978123) (lf 81370236354580) (lf 67626206978123) (lf 67626206978123)) (node (lf 68727329366109) (lf 738667307924226060) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 26939175837705) (lf 15033720928) (lf 26939175837705) (lf 26939175837705)) (node (lf 133603213598867) (lf 1135039055815114796) (lf 133603213598867) (lf 133603213598867)) (node (lf 876579) (lf 122606955577386) (lf 876579) (lf 876579)) (node (lf 17248952545) (lf 9002776801278559600660) (lf 17248952545) (lf 17248952545))) (node (node (lf 10330428896601853558792) (lf 6863008529720864587792) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 67623924883483) (lf 9298239979323086733370) (lf 67623924883483) (lf 67623924883483)) (node (lf 62129722712109) (lf 12818366532) (lf 62129722712109) (lf 62129722712109)) (node (lf 3309873) (lf 90166933356580) (lf 3309873) (lf 3309873))) (node (node (lf 1319067) (lf 7084333434206809341976) (lf 1319067) (lf 1319067)) (node (lf 1695823) (lf 105014769303560) (lf 1695823) (lf 1695823)) (node (lf 8389599349) (lf 738671705165299720) (lf 8389599349) (lf 8389599349)) (node (lf 3539297) (lf 120952453627952) (lf 3539297) (lf 3539297)))) (node (node (node (lf 5033517067) (lf 107214061027372) (lf 5033517067) (lf 5033517067)) (node (lf 26941055131661) (lf 1135002771930857516) (lf 26941055131661) (lf 26941055131661)) (node (lf 9224371956933029609626) (lf 1062954525352886292) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17249050861) (lf 8707628891700623392780) (lf 17249050861) (lf 17249050861))) (node (node (lf 10403094675) (lf 1117024662070427760) (lf 10403094675) (lf 10403094675)) (node (lf 1387139474911428628) (lf 123156980039726) (lf 1387139474911428628) (lf 1387139474911428628)) (node (lf 8929278100447367282850) (lf 12818366512) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326217) (lf 9002812830075578630164) (lf 3326217) (lf 3326217))) (node (node (lf 6107389979) (lf 7600923328666862616592) (lf 6107389979) (lf 6107389979)) (node (lf 12886425756) (lf 8855446067257749012544) (lf 12886425756) (lf 12886425756)) (node (lf 138554573168868) (lf 129757338239044) (lf 138554573168868) (lf 138554573168868)) (node (lf 3506491) (lf 91266444820518) (lf 3506491) (lf 3506491))) (node (node (lf 2214830105) (lf 8265006119719660945432) (lf 2214830105) (lf 2214830105)) (node (lf 1843345) (lf 134153237331976) (lf 1843345) (lf 1843345)) (node (lf 7986798679) (lf 1098968476816801800) (lf 7986798679) (lf 7986798679)) (node (lf 3408241) (lf 120953259130928) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1204359) (lf 3539325) (lf 9002956965054864048184) (lf 1204359)) (node (lf 303139) (lf 783712100156801052) (lf 303139) (lf 303139)) (node (lf 6241804309) (lf 105012756267020) (lf 6241804309) (lf 6241804309)) (node (lf 16712130805) (lf 1098979471933243400) (lf 16712130805) (lf 16712130805))) (node (node (lf 86321394720901) (lf 131954482479148) (lf 86321394720901) (lf 86321394720901)) (node (lf 855780147877691534) (lf 963875879145439276) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1135030266232520860) (lf 909832139095752740) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105535) (lf 1062926485121695756) (lf 2105535) (lf 2105535))) (node (node (lf 83572884127876) (lf 6862891436130552741904) (lf 83572884127876) (lf 83572884127876)) (node (lf 9076653869361651925142) (lf 8265006136212335362102) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16040911015) (lf 122607492431922) (lf 16040911015) (lf 16040911015)) (node (lf 3359007) (lf 1062930883168501780) (lf 3359007) (lf 3359007))) (node (node (lf 10478164982626875768844) (lf 9298167898639304491024) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 12953526433) (lf 138553498501216) (lf 12953526433) (lf 12953526433)) (node (lf 70926084153393) (lf 1062972121162809418) (lf 70926084153393) (lf 70926084153393)) (node (lf 3195211) (lf 8707691958588081111082) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4630683653) (lf 864770297789153296) (lf 134148204068932) (lf 4630683653)) (node (lf 10847144912192639614982) (lf 7084369465202851627036) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1108007568553951382) (lf 860277698713649172) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980599027) (lf 6051198665889813790732) (lf 16980599027) (lf 16980599027))) (node (node (lf 13892722831) (lf 1135014320964337722) (lf 13892722831) (lf 13892722831)) (node (lf 11216124826914795126800) (lf 1008923970718318636) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12987084341976450695200) (lf 122606687141926) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658034801) (lf 8117306064141126238228) (lf 8658034801) (lf 8658034801))) (node (node (lf 12282159239) (lf 1008885487811002384) (lf 12282159239) (lf 12282159239)) (node (lf 136902151184567) (lf 9298276005921082507318) (lf 136902151184567) (lf 136902151184567)) (node (lf 16040960235) (lf 105015709057080) (lf 16040960235) (lf 16040960235)) (node (lf 3162411) (lf 990882084149395492) (lf 3162411) (lf 3162411))) (node (node (lf 8117288054694580748428) (lf 837753097467297816) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1663051) (lf 9298276029010826690656) (lf 1663051) (lf 1663051)) (node (lf 16577896691) (lf 129749620686943) (lf 16577896691) (lf 16577896691)) (node (lf 3539287) (lf 1098976173398310960) (lf 3539287) (lf 3539287)))) (node (node (node (lf 13745036271621) (lf 1008913529116033048) (lf 13745036271621) (lf 13745036271621)) (node (lf 58827831894059) (lf 8855446047466539712540) (lf 58827831894059) (lf 58827831894059)) (node (lf 121510733439179) (lf 122605479182356) (lf 121510733439179) (lf 121510733439179)) (node (lf 14020102025499227553884) (lf 8117306059743079727116) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 10035244966473436872712) (lf 16912449571) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 1089973376418857106) (lf 8264961095818015064110) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1990885) (lf 1004423674591936554) (lf 1990885) (lf 1990885)) (node (lf 3162371) (lf 81368558469140) (lf 3162371) (lf 3162371))) (node (node (lf 10268893333) (lf 7896026197850478526480) (lf 10268893333) (lf 10268893333)) (node (lf 11585104751532957843482) (lf 123158187999296) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 110016824881924623630630956) (lf 111057050353732) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3391797) (lf 1098968476817080356) (lf 3391797) (lf 3391797))) (node (node (lf 1826977) (lf 9297942723055982067736) (lf 1826977) (lf 1826977)) (node (lf 12322920488879339913230) (lf 12818350088) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 139104933028083) (lf 81368424022024) (lf 139104933028083) (lf 139104933028083)) (node (lf 3342691) (lf 111055641034800) (lf 3342691) (lf 3342691)))) (node (node (node (lf 13624254603) (lf 102259078152236) (lf 13624254603) (lf 13624254603)) (node (lf 59926403964941) (lf 927841584031383596) (lf 59926403964941) (lf 59926403964941)) (node (lf 68725987057755) (lf 1099000914557960212) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980549853) (lf 76970377740300) (lf 16980549853) (lf 16980549853))) (node (node (lf 14161207443) (lf 684626311150501904) (lf 14161207443) (lf 14161207443)) (node (lf 1387172460662915092) (lf 8265069182209072152622) (lf 1387172460662915092) (lf 1387172460662915092)) (node (lf 7047258181) (lf 122609103093808) (lf 7047258181) (lf 7047258181)) (node (lf 3326221) (lf 8707691946493453205524) (lf 3326221) (lf 3326221))) (node (node (lf 12550643867) (lf 8855301925681393827856) (lf 12550643867) (lf 12550643867)) (node (lf 16913006748) (lf 9298239982621621616704) (lf 16913006748) (lf 16913006748)) (node (lf 7449731119) (lf 122609103093830) (lf 7449731119) (lf 7449731119)) (node (lf 3408193) (lf 1098969576328691750) (lf 3408193) (lf 3408193))) (node (node (lf 2214797329) (lf 113259898847256) (lf 2214797329) (lf 2214797329)) (node (lf 6107619411) (lf 1004384090159480844) (lf 6107619411) (lf 6107619411)) (node (lf 16712130775) (lf 1062942977795899400) (lf 16712130775) (lf 16712130775)) (node (lf 3506545) (lf 134148204068912) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 1597579) (lf 3441023) (lf 9003074058645175894072) (lf 1597579)) (node (lf 1351843) (lf 1008892084880769052) (lf 1351843) (lf 1351843)) (node (lf 7852499013) (lf 945832893937762316) (lf 7852499013) (lf 7852499013)) (node (lf 141303956283577) (lf 129749620391944) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 85771571798154) (lf 138546787147820) (lf 85771571798154) (lf 85771571798154)) (node (lf 8781505959233624260750) (lf 1116998268757737516) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1826911) (lf 990896932388569124) (lf 1826911) (lf 1826911)) (node (lf 2056383) (lf 909804097522712588) (lf 2056383) (lf 2056383))) (node (node (lf 1677910035) (lf 8043483056850111528976) (lf 1677910035) (lf 1677910035)) (node (lf 4362543159) (lf 117659958689846) (lf 4362543159) (lf 4362543159)) (node (lf 66528037642341) (lf 1004418177570586674) (lf 66528037642341) (lf 66528037642341)) (node (lf 3490079) (lf 6789167521225479897124) (lf 3490079) (lf 3490079))) (node (node (lf 10537361549) (lf 702645107706527768) (lf 10537361549) (lf 10537361549)) (node (lf 581699) (lf 8043744299713359953998) (lf 581699) (lf 581699)) (node (lf 13577380161132323242032) (lf 122609640210514) (lf 13577380161132323242032) (lf 13577380161132323242032)) (node (lf 3359055) (lf 1062942977796112426) (lf 3359055) (lf 3359055)))) (node (node (node (lf 11074183301) (lf 1080953530431176720) (lf 9003002010946742485066) (lf 11074183301)) (node (lf 12282290311) (lf 105563585773596) (lf 12282290311) (lf 12282290311)) (node (lf 2040023) (lf 1004396185324437524) (lf 2040023) (lf 2040023)) (node (lf 16846315739) (lf 6789068428839538032652) (lf 16846315739) (lf 16846315739))) (node (node (lf 13892706439) (lf 13087801408) (lf 13892706439) (lf 13892706439)) (node (lf 7717969971) (lf 1008926169741606956) (lf 7717969971) (lf 7717969971)) (node (lf 17248821469) (lf 1098983323579875366) (lf 17248821469) (lf 17248821469)) (node (lf 8657969217) (lf 747678905225494548) (lf 8657969217) (lf 8657969217))) (node (node (lf 1253401) (lf 6715398548333900709904) (lf 1253401) (lf 1253401)) (node (lf 12953526425) (lf 123157785346106) (lf 12953526425) (lf 12953526425)) (node (lf 16040943819) (lf 990893079467360312) (lf 16040943819) (lf 16040943819)) (node (lf 3440941) (lf 801730898189238308) (lf 3440941) (lf 3440941))) (node (node (lf 778273) (lf 963853888912719896) (lf 778273) (lf 778273)) (node (lf 12175328519691862294538) (lf 76972189384712) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16577880275) (lf 1099008066416705644) (lf 16577880275) (lf 16577880275)) (node (lf 3244381) (lf 945857082320945200) (lf 3244381) (lf 3244381)))) (node (node (node (lf 1188963496839159814) (lf 107212853051420) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 102816082649227) (lf 9298275991627431346204) (lf 102816082649227) (lf 102816082649227)) (node (lf 138003542139035) (lf 945837291984273428) (lf 138003542139035) (lf 138003542139035)) (node (lf 16980599029) (lf 6272640659568023879692) (lf 16980599029) (lf 16980599029))) (node (node (lf 1812111379) (lf 1080981571400237142) (lf 1812111379) (lf 1812111379)) (node (lf 7852204083) (lf 8264979110216524578862) (lf 7852204083) (lf 7852204083)) (node (lf 1990887) (lf 1099000916034355242) (lf 1990887) (lf 1990887)) (node (lf 3227907) (lf 81370840170516) (lf 3227907) (lf 3227907))) (node (node (lf 12416458905) (lf 9297978747454954586128) (lf 12416458905) (lf 12416458905)) (node (lf 12550758555) (lf 8265069192104676802624) (lf 12550758555) (lf 12550758555)) (node (lf 13429788193594314358828) (lf 122609640030276) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3359031) (lf 9002956954059747770404) (lf 3359031) (lf 3359031))) (node (node (lf 1826971) (lf 8855256894083166552088) (lf 1826971) (lf 1826971)) (node (lf 131405532717199) (lf 14965850120) (lf 131405532717199) (lf 131405532717199)) (node (lf 138555110105330) (lf 1062930883167813640) (lf 138555110105330) (lf 138555110105330)) (node (lf 3309929) (lf 129749620408368) (lf 3309929) (lf 3309929)))) (node (node (node (lf 13624369291) (lf 107215269134380) (lf 13624369291) (lf 13624369291)) (node (lf 59926403915789) (lf 1080963973643681836) (lf 59926403915789) (lf 59926403915789)) (node (lf 68725718605853) (lf 90164181729316) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056879) (lf 76972793659404) (lf 1056879) (lf 1056879))) (node (node (lf 7748434236364146507923) (lf 7084234350616960499728) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407855638) (lf 8855446057362144362542) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7315693605) (lf 120952655151152) (lf 7315693605) (lf 7315693605)) (node (lf 3375385) (lf 81370840334356) (lf 3375385) (lf 3375385))) (node (node (lf 12550627467) (lf 119856431841296) (lf 12550627467) (lf 12550627467)) (node (lf 516151) (lf 136353267253326) (lf 516151) (lf 516151)) (node (lf 16175194287) (lf 12818645062) (lf 16175194287) (lf 16175194287)) (node (lf 3547567) (lf 828755793683021866) (lf 3547567) (lf 3547567))) (node (node (lf 6509830161) (lf 136349643374616) (lf 6509830161) (lf 6509830161)) (node (lf 50033618214931) (lf 860278797688422412) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577781975) (lf 111055640854536) (lf 16577781975) (lf 16577781975)) (node (lf 3408249) (lf 1098976173398474802) (lf 3408249) (lf 3408249)))))) (node (node (node (node (node (lf 548875) (lf 3187075) (lf 101159767932984) (lf 548875)) (node (lf 15100813469) (lf 8855419023669752184856) (lf 15100813469) (lf 15100813469)) (node (lf 1089990970954113218) (lf 1004400582834143244) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 66528306077753) (lf 134148203610120) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 15944059559941) (lf 113262784528428) (lf 15944059559941) (lf 15944059559941)) (node (lf 91277957943850287122169870) (lf 963872580610506796) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12839492374438441861148) (lf 1004403882979688484) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 974943) (lf 9002812825677532119052) (lf 974943) (lf 974943))) (node (node (lf 204821) (lf 8264825971336519286800) (lf 204821) (lf 204821)) (node (lf 135802102669491) (lf 9298276001523035996206) (lf 135802102669491) (lf 135802102669491)) (node (lf 15906676901) (lf 129755190755376) (lf 15906676901) (lf 15906676901)) (node (lf 3244315) (lf 1098959680724058132) (lf 3244315) (lf 3244315))) (node (node (lf 51129237069837) (lf 8265069165716397735952) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564847) (lf 138552827412566) (lf 1564847) (lf 1564847)) (node (lf 16040714415) (lf 134153237332038) (lf 16040714415) (lf 16040714415)) (node (lf 3342661) (lf 93465468076074) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1409359877) (lf 878285499884830736) (lf 990907372917112900) (lf 1409359877)) (node (lf 10773348923200854310916) (lf 6862972507520915324956) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1531287651154952212) (lf 76972794044428) (lf 1531287651154952212) (lf 1531287651154952212)) (node (lf 8389615731) (lf 1098993765584617480) (lf 8389615731) (lf 8389615731))) (node (node (lf 5301739535) (lf 13087719478) (lf 5301739535) (lf 5301739535)) (node (lf 62126769446959) (lf 15033172012) (lf 62126769446959) (lf 62126769446959)) (node (lf 1843423) (lf 1098983323445657636) (lf 1843423) (lf 1843423)) (node (lf 1958079) (lf 1098955282677825548) (lf 1958079) (lf 1958079))) (node (node (lf 5838921751) (lf 783705503087034384) (lf 5838921751) (lf 5838921751)) (node (lf 66524279136281) (lf 8265105215404137693238) (lf 66524279136281) (lf 66524279136281)) (node (lf 1621361844068098150) (lf 1062972119552196658) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3309861) (lf 8707628904894762926116) (lf 3309861) (lf 3309861))) (node (node (lf 10805813389) (lf 8043483061248158040088) (lf 10805813389) (lf 10805813389)) (node (lf 1459221259480481796) (lf 9298276019115222040654) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 140753663541484) (lf 120953259155548) (lf 140753663541484) (lf 140753663541484)) (node (lf 3195219) (lf 1062942977796407338) (lf 3195219) (lf 3195219)))) (node (node (node (lf 2617319431) (lf 702645109250031640) (lf 1098993765584797778) (lf 2617319431)) (node (lf 12349391012) (lf 119857237147676) (lf 12349391012) (lf 12349391012)) (node (lf 136354475983000) (lf 1004400583371014164) (lf 136354475983000) (lf 136354475983000)) (node (lf 9298289549712696230074) (lf 8707529812508821061644) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 26939175854093) (lf 13826023502) (lf 26939175854093) (lf 26939175854093)) (node (lf 102816619585683) (lf 1117015860944044076) (lf 102816619585683) (lf 102816619585683)) (node (lf 843877) (lf 105014769516586) (lf 843877) (lf 843877)) (node (lf 17249050817) (lf 765693303735009300) (lf 17249050817) (lf 17249050817))) (node (node (lf 84626873552489231146975240) (lf 8855220860888101011472) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1531963) (lf 8855446063959214129210) (lf 1531963) (lf 1531963)) (node (lf 9224444023324234301610) (lf 1062972119954849848) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3522863) (lf 9002839860469435924516) (lf 3522863) (lf 3522863))) (node (node (lf 516119) (lf 1134990677302935576) (lf 516119) (lf 516119)) (node (lf 1053955576127045770) (lf 90166329114632) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 9224480056519836713138) (lf 76972793364488) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3473761) (lf 4698177584) (lf 3473761) (lf 3473761)))) (node (node (node (lf 5033271307) (lf 1116999920441557020) (lf 5033271307) (lf 5033271307)) (node (lf 1053944578863022218) (lf 1008901980485435436) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 9224371956933029675210) (lf 105013293416468) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141304224719069) (lf 765688907030675468) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 5570256915) (lf 1080987068958376032) (lf 5570256915) (lf 5570256915)) (node (lf 7852204069) (lf 8855301942174068244526) (lf 7852204069) (lf 7852204069)) (node (lf 1925283) (lf 12818350128) (lf 1925283) (lf 1925283)) (node (lf 3178761) (lf 7748434233061047418900) (lf 3178761) (lf 3178761))) (node (node (lf 6107144219) (lf 9150422809263519252496) (lf 6107144219) (lf 6107144219)) (node (lf 16980123835) (lf 9298122889031309770816) (lf 16980123835) (lf 16980123835)) (node (lf 131957302051044) (lf 14966128708) (lf 131957302051044) (lf 131957302051044)) (node (lf 3359035) (lf 9003074047650059616292) (lf 3359035) (lf 3359035))) (node (node (lf 1826959) (lf 105563317338136) (lf 1826959) (lf 1826959)) (node (lf 16175079631) (lf 129749620350984) (lf 16175079631) (lf 16175079631)) (node (lf 8121147507) (lf 90164517175304) (lf 8121147507) (lf 8121147507)) (node (lf 3309933) (lf 115455700910128) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 1204357) (lf 3391869) (lf 1098979471933341752) (lf 1204357)) (node (lf 15100813457) (lf 9150666008041444212760) (lf 15100813457) (lf 15100813457)) (node (lf 8929206034056095482002) (lf 105012756250636) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13872496543863466164280) (lf 990893079265738760) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 9887652990688889487364) (lf 123156241842220) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 131403384971431) (lf 1135009369000722476) (lf 131403384971431) (lf 131403384971431)) (node (lf 139103322218653) (lf 105014366879780) (lf 139103322218653) (lf 139103322218653)) (node (lf 2105591) (lf 8707691942095406694412) (lf 2105591) (lf 2105591))) (node (node (lf 702645114753925252) (lf 702640709660016656) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 135801968418983) (lf 105565330604086) (lf 135801968418983) (lf 135801968418983)) (node (lf 7047274567) (lf 1004403883919212594) (lf 7047274567) (lf 7047274567)) (node (lf 3473693) (lf 990873288862040084) (lf 3473693) (lf 3473693))) (node (node (lf 10478164982626875818004) (lf 9298140877041540218896) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 11806492703664705568800) (lf 138553095848026) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 70926084186217) (lf 1004423676739420234) (lf 70926084186217) (lf 70926084186217)) (node (lf 3293511) (lf 828755794488393770) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2483134469) (lf 878301992559493136) (lf 1062970465587003460) (lf 2483134469)) (node (lf 30239724199943) (lf 8855220867485170778140) (lf 30239724199943) (lf 30239724199943)) (node (lf 16577650899) (lf 1062972117002059788) (lf 16577650899) (lf 16577650899)) (node (lf 8255266875) (lf 129749620686856) (lf 8255266875) (lf 8255266875))) (node (node (lf 9731956875) (lf 1135014320695902262) (lf 9731956875) (lf 9731956875)) (node (lf 62125695672337) (lf 1008919572671741996) (lf 62125695672337) (lf 62125695672337)) (node (lf 1843297) (lf 860288695038050342) (lf 1843297) (lf 1843297)) (node (lf 8658067569) (lf 738671707312914452) (lf 8658067569) (lf 8658067569))) (node (node (lf 14429659287) (lf 9664036880) (lf 14429659287) (lf 14429659287)) (node (lf 66524816023577) (lf 9150593966940080570422) (lf 66524816023577) (lf 66524816023577)) (node (lf 7315742763) (lf 105015709040696) (lf 7315742763) (lf 7315742763)) (node (lf 3227943) (lf 90164517273636) (lf 3227943) (lf 3227943))) (node (node (lf 121506572181645) (lf 9297861658262689251352) (lf 121506572181645) (lf 121506572181645)) (node (lf 12027664488512300269574) (lf 9298239996915272777818) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7986896947) (lf 1098999263142838335) (lf 7986896947) (lf 7986896947)) (node (lf 3408215) (lf 990889780730806320) (lf 3408215) (lf 3408215)))) (node (node (node (lf 11208417415) (lf 878307490654584856) (lf 1099008059235991656) (lf 11208417415)) (node (lf 1400875) (lf 138548935098396) (lf 1400875) (lf 1400875)) (node (lf 50033349713947) (lf 122605479165972) (lf 50033349713947) (lf 50033349713947)) (node (lf 114852675792889672658419804) (lf 6789140486433576091660) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 26940249612301) (lf 15033983072) (lf 26940249612301) (lf 26940249612301)) (node (lf 837769598262853778) (lf 1135043453861691436) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 106994141370981130044981282) (lf 1004413778987139114) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17248952513) (lf 801722100888240148) (lf 17248952513) (lf 17248952513))) (node (node (lf 10330428900450345598984) (lf 7084369458605781860368) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 11584834533905444192282) (lf 113262583201856) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 68727060930661) (lf 6375915588) (lf 68727060930661) (lf 68727060930661)) (node (lf 3326257) (lf 1062939679261229092) (lf 3326257) (lf 3326257))) (node (node (lf 1319063) (lf 95667712540696) (lf 1319063) (lf 1319063)) (node (lf 61028197556295) (lf 12818186248) (lf 61028197556295) (lf 61028197556295)) (node (lf 8389599349) (lf 765693303332175880) (lf 8389599349) (lf 8389599349)) (node (lf 3162467) (lf 6979878960) (lf 3162467) (lf 3162467)))) (node (node (node (lf 9597722763) (lf 100066497314860) (lf 9597722763) (lf 9597722763)) (node (lf 59926672416811) (lf 837769590141796396) (lf 59926672416811) (lf 59926672416811)) (node (lf 9224371956382669815962) (lf 1062930883168428052) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249050845) (lf 9002776796880513089548) (lf 17249050845) (lf 17249050845))) (node (node (lf 12013707411) (lf 1135039060579942512) (lf 12013707411) (lf 12013707411)) (node (lf 1387172460663029796) (lf 131953073193006) (lf 1387172460663029796) (lf 1387172460663029796)) (node (lf 1876069) (lf 14965850160) (lf 1876069) (lf 1876069)) (node (lf 3178765) (lf 828743699860488212) (lf 3178765) (lf 3178765))) (node (node (lf 85232590957988797898440714) (lf 7896071233846752313360) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 16913006778) (lf 9150593972437638709312) (lf 16913006778) (lf 16913006778)) (node (lf 1957999) (lf 134153237332036) (lf 1957999) (lf 1957999)) (node (lf 3522875) (lf 1062940778772693030) (lf 3522875) (lf 3522875))) (node (node (lf 2214830097) (lf 8855301930079440338968) (lf 2214830097) (lf 2214830097)) (node (lf 1974417) (lf 134155384815624) (lf 1974417) (lf 1974417)) (node (lf 7986667575) (lf 1062940778772611080) (lf 7986667575) (lf 7986667575)) (node (lf 3441009) (lf 1062970465587003440) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 1597575) (lf 3359103) (lf 8707854095871248138296) (lf 1597575)) (node (lf 319523) (lf 819740897712635932) (lf 319523) (lf 319523)) (node (lf 7852417093) (lf 76972189859852) (lf 7852417093) (lf 7852417093)) (node (lf 136905775554745) (lf 115454224400392) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 702640716170477700) (lf 136350381572140) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1071961176664260774) (lf 981890277923356716) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1135030266232520860) (lf 1004413778584485924) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2056439) (lf 1098955282677530636) (lf 2056439) (lf 2056439))) (node (node (lf 85771907383428) (lf 7084252365015470014480) (lf 85771907383428) (lf 85771907383428)) (node (lf 9076653869361651826838) (lf 8855301946572114755638) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16577781927) (lf 105015306403890) (lf 16577781927) (lf 16577781927)) (node (lf 3408159) (lf 1098959680724336660) (lf 3408159) (lf 3408159))) (node (node (lf 86322065875085) (lf 9150666003643397701648) (lf 86322065875085) (lf 86322065875085)) (node (lf 17248559289) (lf 136355548954736) (lf 17248559289) (lf 17248559289)) (node (lf 13577380161132323242088) (lf 990907373118521426) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3244363) (lf 9002839863767970807850) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4630814725) (lf 878307490117713936) (lf 1099008059235991620) (lf 4630814725)) (node (lf 12282355879) (lf 100066027552796) (lf 12282355879) (lf 12282355879)) (node (lf 1843415) (lf 1004392886789505044) (lf 1843415) (lf 1843415)) (node (lf 16980599019) (lf 6124985642184786214924) (lf 16980599019) (lf 16980599019))) (node (node (lf 11745222795) (lf 12885426211) (lf 11745222795) (lf 11745222795)) (node (lf 11216124835161333678096) (lf 1080981565829988396) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 12987084341976450695200) (lf 1004418176765280294) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658034785) (lf 738671709728833556) (lf 8658034785) (lf 8658034785))) (node (node (lf 14429642887) (lf 1080943082922672144) (lf 14429642887) (lf 14429642887)) (node (lf 12416639129) (lf 105565599039546) (lf 12416639129) (lf 12416639129)) (node (lf 16846266603) (lf 101161445670968) (lf 16846266603) (lf 16846266603)) (node (lf 3195179) (lf 90166933192740) (lf 3195179) (lf 3195179))) (node (node (lf 270363) (lf 864774695634173976) (lf 270363) (lf 270363)) (node (lf 12175328519692063694914) (lf 9298276037806919712880) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16846332147) (lf 134153237332072) (lf 16846332147) (lf 16846332147)) (node (lf 3359067) (lf 101159633616944) (lf 3359067) (lf 3359067)))) (node (node (node (lf 9739988966106397196292) (lf 1080953530968047640) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 90067113590792198824411146) (lf 9150593952646429409308) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 138003542139091) (lf 909808494965243924) (lf 138003542139091) (lf 138003542139091)) (node (lf 14020102025498824900700) (lf 738667311682322444) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 9731956877) (lf 16913031292) (lf 9731956877) (lf 9731956877)) (node (lf 8929061901273685835922) (lf 8855256906177794457646) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1876163) (lf 105014769811498) (lf 1876163) (lf 1876163)) (node (lf 3187075) (lf 909808493555744788) (lf 3187075) (lf 3187075))) (node (node (lf 12416393367) (lf 8264961079325340647440) (lf 12416393367) (lf 12416393367)) (node (lf 12550824107) (lf 131954281152576) (lf 12550824107) (lf 12550824107)) (node (lf 13429734148749317144620) (lf 122609103093828) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3424565) (lf 909817291662245924) (lf 3424565) (lf 3424565))) (node (node (lf 1269911) (lf 7084369463003828371480) (lf 1269911) (lf 1269911)) (node (lf 16040714443) (lf 6375899144) (lf 16040714443) (lf 16040714443)) (node (lf 139104933028069) (lf 945837291111350280) (lf 139104933028069) (lf 139104933028069)) (node (lf 3178857) (lf 115454224416816) (lf 3178857) (lf 3178857)))) (node (node (node (lf 11476787339) (lf 105557411594275) (lf 11476787339) (lf 11476787339)) (node (lf 26941055082509) (lf 963870381587218476) (lf 26941055082509) (lf 26941055082509)) (node (lf 53332555816989) (lf 860278799299035172) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980484317) (lf 76970511958028) (lf 16980484317) (lf 16980484317))) (node (node (lf 12013756563) (lf 6420151563962208682000) (lf 12013756563) (lf 12013756563)) (node (lf 1499191) (lf 9150512897748741242926) (lf 1499191) (lf 1499191)) (node (lf 7047258149) (lf 115461539381296) (lf 7047258149) (lf 7047258149)) (node (lf 3457297) (lf 9002839851673342902292) (lf 3457297) (lf 3457297))) (node (node (lf 14698127515) (lf 9150449830861283524624) (lf 14698127515) (lf 14698127515)) (node (lf 1564735) (lf 9298276011418640646208) (lf 1564735) (lf 1564735)) (node (lf 16175194347) (lf 115455096930374) (lf 16175194347) (lf 16175194347)) (node (lf 3440961) (lf 9002956955159259398182) (lf 3440961) (lf 3440961))) (node (node (lf 4362346521) (lf 119856968712216) (lf 4362346521) (lf 4362346521)) (node (lf 7718232147) (lf 860277698176778252) (lf 7718232147) (lf 7718232147)) (node (lf 16712130743) (lf 1098971775351734280) (lf 16712130743) (lf 16712130743)) (node (lf 3539313) (lf 1099008059235991600) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 1597587) (lf 3473791) (lf 111055641034820) (lf 1597587)) (node (lf 1368227) (lf 1080949679992438812) (lf 1368227) (lf 1368227)) (node (lf 6241689621) (lf 1004418175020449804) (lf 6241689621) (lf 6241689621)) (node (lf 16712114361) (lf 134148203773960) (lf 16712114361) (lf 16712114361))) (node (node (lf 85771370446980) (lf 13087653934) (lf 85771370446980) (lf 85771370446980)) (node (lf 35737416622125) (lf 1135012667535654956) (lf 35737416622125) (lf 35737416622125)) (node (lf 794719) (lf 1004423674189283364) (lf 794719) (lf 794719)) (node (lf 2023663) (lf 8707773006888699510796) (lf 2023663) (lf 2023663))) (node (node (lf 1677910023) (lf 8264843985735028801552) (lf 1677910023) (lf 1677910023)) (node (lf 3825655833) (lf 123157516910646) (lf 3825655833) (lf 3825655833)) (node (lf 13282196226605860044900) (lf 990896933328093234) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3522847) (lf 765702101170208804) (lf 3522847) (lf 3522847))) (node (node (lf 14832345243) (lf 6715317487938654404632) (lf 14832345243) (lf 14832345243)) (node (lf 614467) (lf 8265123242996786741326) (lf 614467) (lf 614467)) (node (lf 13577380161132323209264) (lf 1062964968028889170) (lf 13577380161132323209264) (lf 13577380161132323209264)) (node (lf 3440975) (lf 1098971775351947306) (lf 3440975) (lf 3440975)))) (node (node (node (lf 90169886736517) (lf 1080971122617221136) (lf 1062960569982451786) (lf 90169886736517)) (node (lf 15503646887) (lf 8265006121918684200988) (lf 15503646887) (lf 15503646887)) (node (lf 1761433) (lf 105013292957716) (lf 1761433) (lf 1761433)) (node (lf 16846315707) (lf 666609715228344332) (lf 16846315707) (lf 16846315707))) (node (node (lf 13892968591) (lf 1008911876090232867) (lf 13892968591) (lf 13892968591)) (node (lf 7718002739) (lf 1080983764853276716) (lf 7718002739) (lf 7718002739)) (node (lf 15101304993) (lf 1099000915765919782) (lf 15101304993) (lf 15101304993)) (node (lf 8657838145) (lf 747678906567671828) (lf 8657838145) (lf 8657838145))) (node (node (lf 13745439023113) (lf 6862972500923845558288) (lf 13745439023113) (lf 13745439023113)) (node (lf 16711688377) (lf 131953878499386) (lf 16711688377) (lf 16711688377)) (node (lf 16040943787) (lf 1004423675531460664) (lf 16040943787) (lf 16040943787)) (node (lf 3359023) (lf 801730898323456036) (lf 3359023) (lf 3359023))) (node (node (lf 221207) (lf 981868287690637336) (lf 221207) (lf 221207)) (node (lf 99740291233317385788735498) (lf 122604941836296) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577880243) (lf 666609712007053320) (lf 16577880243) (lf 16577880243)) (node (lf 3318163) (lf 990893079265738800) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1188963496839159812) (lf 878301993364799516) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 129205167055019) (lf 819750793317302316) (lf 129205167055019) (lf 129205167055019)) (node (lf 138003407855819) (lf 1004418175557320724) (lf 138003407855819) (lf 138003407855819)) (node (lf 139105067180253) (lf 8707610877302113878028) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 3422724115) (lf 1135024766928781398) (lf 3422724115) (lf 3422724115)) (node (lf 3422855189) (lf 8855274920576303972398) (lf 3422855189) (lf 3422855189)) (node (lf 1892547) (lf 105015306240048) (lf 1892547) (lf 1892547)) (node (lf 3293443) (lf 1062930883168043028) (lf 3293443) (lf 3293443))) (node (node (lf 828750302635278484) (lf 7084387473004291375120) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 16845856939) (lf 8855365002464456196160) (lf 16845856939) (lf 16845856939)) (node (lf 139104396091627) (lf 120952655151172) (lf 139104396091627) (lf 139104396091627)) (node (lf 3408183) (lf 8707854084876131860516) (lf 3408183) (lf 3408183))) (node (node (lf 1237135) (lf 9150404799263056248856) (lf 1237135) (lf 1237135)) (node (lf 1071978770998050958) (lf 122609640030216) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 136355885498596) (lf 1098959680723648520) (lf 136355885498596) (lf 136355885498596)) (node (lf 3342697) (lf 134148203790384) (lf 3342697) (lf 3342697)))) (node (node (node (lf 13624500363) (lf 360483) (lf 13624500363) (lf 13624500363)) (node (lf 11068532857727317475340) (lf 1116992771199516716) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 8389402717) (lf 105014366699556) (lf 8389402717) (lf 8389402717)) (node (lf 1056863) (lf 1062926485121531916) (lf 1056863) (lf 1056863))) (node (node (lf 1220629) (lf 83572547584016) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407757334) (lf 9150593962542034059310) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7852564549) (lf 122610311200816) (lf 7852564549) (lf 7852564549)) (node (lf 3408153) (lf 1062930883168206868) (lf 3408153) (lf 3408153))) (node (node (lf 14698111115) (lf 123154966773776) (lf 14698111115) (lf 14698111115)) (node (lf 516143) (lf 138552290541646) (lf 516143) (lf 516143)) (node (lf 16040943823) (lf 6980100166) (lf 16040943823) (lf 16040943823)) (node (lf 3178821) (lf 93463052156970) (lf 3178821) (lf 3178821))) (node (node (lf 6510092321) (lf 138548666662936) (lf 6510092321) (lf 6510092321)) (node (lf 102158438020456222074355730) (lf 1004396184787566604) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577781943) (lf 115454224236552) (lf 16577781943) (lf 16577781943)) (node (lf 3424633) (lf 9002956961756329164850) (lf 3424633) (lf 3424633)))))))
set_option maxRecDepth 524288 in
private def p35566 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x423a58cc48d16310a5e1c38296853b0e1c14e43df895a0f7a130c22104c10996110826484c7088413144678952119a1e5c3a307950f161d183c487870e8c1e145e38446178a189c38506250c5e1c2831686330e1418c4407874a101a1b1c38306c5090610f824084cf088413342cf84460b3a169c22305a5103e1d2840e88130e942044435895610d218ac38506290b5e11182d685a3088c16842d584460b52134c22104d10f1e1d183c687930e8c1e4440d874a1032237c4a908dd11ae254846a88d312a4234446d895211b27b9c3a320d10cee19d8f72a2770e9489d512d844244b2861c2232185426e1c2909aa2f7020c06d5179829645de3e2870190021c0238bc717039545d623f9152a2e706640f447b38f961eca3b0c8010ec145c602681e89d8b15f42d34ebf9d7e3b128b7c55f0ac213b28b6c17f023145ae354829303d145a605d80b700413dce1c285f7025a0c52760c49f0d7e12d2205c3a508153afe75f8ec108463dca75fc41b082e3afa8b3c48122a545961c380b3211d458e0b2818ea2c3106c81350298846106c814515f82fe02bc0f4515d8d6e128c86a83f50f6e1ee440c88110f821ebc25a81b90855456e35b848122b340c48abc1f322ab1f340c787138efa1c4a8a9c1ff228943560b6863107ea114a0c6d0d503193ace7598f491d5e10547a544b9893e12e28a8c5790aee13b28a7c171004145363e287ff90021ffa818c49f03e6120425a4f779e2640c420c90449eeb1a3c34b8678881717142054ec59d8a3ddc20c8f74a29731d46d284191ae145267e98ee108323faa205c0fb0815451e52684811725451624f86bf096a43441c85143839a075c0af473b8ee21cea8a0c1d503c6057a89fc0f1081944f625584a7088d44ee25484ab080d44e628b85150d5144de100815e9d6b0e94078840a9d6744dc75984111d6944de20f84191eb5431e36190c6a26b0e9420551338a1e0124292805b22631f74375c7bf0dd544be0528288a25b151403f8266a2571ab42e7865285370e1c14d422b843a1424115512989ea1492893c21900ca095a892c5850b0213b2891c21900ca096a1ccc6d10731448619089fca10309d40329080a23f087412183150481447601e810ea2372e2c5cc8475172144663578652a22f0e0c2db85bb06c542061cf85332102445610c806d04b5444610e91108f0b1efc3c251138a12176a888c03b0455443e28286730bb5443633a85dca217389471684171c3144268848421082a389a884ce25083638b2883c4d309aa191a882c109031d440e2b9837f0552029414347ed901e20443f651018ae615442ce50ff8d660e3a87ec49f0d7612da87dc39b09f60e9a87cd0830e4143de86f86c10d5143d603682588ea3201c3a850f3954e15445ca50f181f6103a17ec37d05f9015e01583a700ae43be3748780a19f0de486750ed80560e9a875c075078943a62558137004205c40f450e78ee61cfe40c873ea1cb127c25b818d21c71f0c870c8110e15437e31b863509d9028629e8588813b027400680a0a1bb01d41e350db87021b2c19a8398a1b315041e383c3003618f427650d787020e6286ac1c101a5434e03a83c8a1a31de43e4c7cb0f91433e0ff8392a19b00e48428020a19718c40b68352a1930e0c32190c78aee1aa2862c4a90706191435450c38b8a03ec16950c1816642fe10680daa17b16d427685f30bbd429626790a50ab542ee289804b076542e602c88098e461ba640486e8a16f1f5c2e88524a16b18ec35450b38366027a858c6c30cf142be3f28724a15b19342ad50ab8dae1dfa854c6770ad1429e1358226a14b1f8440387cea14714b42ab50a186ba07a284fc3a70ab642763c187e58ff21f9284dc60102720c5284cc4d909aa0d5c16a47938f26201c39050978b86191416a50958f26201c37750938e061f2c401509183a2073c14d869f062d423e2be829a823318e423541138232003c089508b80e6025a2aec3a3211515662ae84c90ab1054e84281e902a6043a846c52d0ab5422e2a2807f078d421607680eb03d11cae842872a85330e1c14c5089895a161c1ef506b844641aa399c13703d11b963728732a0fb1cc43c7c7bf0f1d1cd683e87348f13201c3c946d78dae1e22843c789210b201c3eb5083900e1cd23cac78b0f291f6628783b08db71b6c3ec478b8db61e2a840c3bb0dc21ce283fc79320fb201c3f0472d90121cb23ccc50720650a561c382948dc31b843cc47378e5a202439b507b900e1caa83cc21d045541de0788116a0eb1f1c37bc7f30ded15b61018095036904de0998137004115a62b684d30ad104c609a8131004141ce095812900412c6631c817708d527c63b3881910190e461bc83908bc703bc16945dd8bc613542ee49df93be27c4196832113ad27c64ef8b19063e27c24efc32b063a0ca44ef4e63a0e2398c13e8f88a0e309e413b826b1cd93c6e7268f3904ea3c6a837cf671e7609ec72d506d84fa09e47404e0f9d160334707506b81de16ec169506982e605dc1e4506782ea05cc82d5065843e005c26f8240a0c710742089014a0c30c0c1a24227842a089a82fc21f09ba0b24120505d91960fd4464505b81de008427482d4a0b31a543499057809a013c0f450558072045a829d05320aa00940148e34a0ab414c6e6802f1b7d414e013802d00663702828c1ff071d) (ReplayFast.packedGroup 6 0xb1c8b4524187a61e863d087c6a1970aec865523f88fe07e491d5237824e48da91ec0ef059d48ee8b69239a2d6194a91bc4a306f617bc15d923585fa48ce3b287d4a463029c0528af6a33f1ac48cf522fa2d20a6a916c3a5074611a2915c0bf053548a61289102a44f17bc17e518fa31e062a37dc6af03de154404486faa44b1c2c3d252238662435c910c68f0d22486290fc573045a202a90ec7010e0d45f60ad8112a16f154415786b121fa45f43e38683216d486e3898652896f120c25b5217846e0a5c14a869f242d47861ea83d30a1e47841de5219846e0a6c90bc1df062d48560b48352a30302fc8c05213874e484604786f50f0d483e12d80470dbe1ce2906c52524171b6c3c05209845a092a903d16b22d948163808777072547be0f9810323de40c2901c4d309c6177a900c50720f147fe3d887c4a3fb1ee43e151fb872206443888778a3f3029c06951f78f5a1f0425c50e9812a43a28fac17102e600828f9c30d05a547c625c91efa2ee05428f3c573014a1f043e3873f0dee1fc488191e701a51fa637a87e8a3db17e435451eb8aea0f4a2dfc5bf0d5147a62ba8286a3cf09d42ce51e5807a41e28f1c6db0e4547863708718a3bf00f40af51dd8d6245b28edc1650c560d528ecc53b04c5475e0ff86bf097147563fc8774a3a704340858020a3a309441aa46d18da246fa2d0c0a3038216828e7c4b922ee053a8bec6bb22fa43f28e6c2950536160413351cba1c21f0c25951c9a0ea12e28e3c209237247160ef815ea38702b41ea5189890646228e0c64508dd46fe105833d21ad46260f982af011243f48c487c703821bdc06951bd893611b28ddc5ef024e10b28dcc20901b545161589144a36f04b418a51958ae246528dac00f05a546ce15280a5059b0e4437c80d282f318fc0bc82cd06c52056386870102951c4e3898814a36305b431883548e1f064438780d2a35f09941b1519fa2fa45b28c6c17708d942be857855aa31307cc8cf481fa31a16723f5c62b103e15cc12887eb0e7e1d9c8c48286a35b0604322846c8cfb040c0c745a186aa093c14c459b8b4219f42cd51aba34246a63bc91a78f9212e28d2c6bd07211be637c8778a34702cc14c51a18d7e0e428cfd0fd233b438c0c8519b8f921d128ccc0b32305465e868916ca32b029c1e9519380ea027a8c8c63908d91fde3bd87f6a31f438437f518da30a12e28c5c7030ef146260e08354a30f15ac762445382ce18a41fa8452a30b1f243fa51838afa0a628c0c587053145fe2ba82888e1f1bdc387517d8caa45ae3fc87c2a2bf43f483a80d487330e041cc515d8ef21f24760473b8f0a1c6238dc73b0e3544be37187c0a203081486b50ff8dbe1c6287ac20b21ad43b60e587d08df7034c2ce86fb0fed439605380d4a1b31ac4241916ca1ab105c76950c79cfa3fcc13a8f86a16f1fc42ce50ad8afa0a5a853c0fb0b8a0b5284fc00b002a045a848c701029d419e27f90b6a0b70e1c8b550518736427a411c5e922b920860f990e480af0e6c02b44b58d6e12d240fc6af2201207627c90ac9037088c83348198446416a40bc4a922bd204625090d4901f18dc863480b86fe44ba403c37921fd20061cd90ec8fe714cc87a47d983a642423e5c39d0fb11efe1d190d88f7713dc853439386f20e4a143c37f050d096e10c825a84b3086412c43bf873e0efa1d6c39d07590ece1ce83b285ff0df417f4235842e08d2119c21704650a261bf828887770e7c1dd430186fa0c0217dc37d05f50be61be82f886a30dec1a8428b86fe0a2a12bc21904ad0b1610d82c48efb0de4828438f86f20e3a1c6c37907190e2e1bc838a874f0e6c1d343af873a0eba1d8c39d07610ffe1d083fe87a712941e9470b8efa1c2a3bdc77d0ef51dbe3be876e8ecb1df43b2475b8efa1d6a3a3c77d0e8d1c163be87048df71df437d41cb8f96072a388c7cb0e211e8e3e587a28ee31f2c3dd46f98f961be2381c7cb0e0500263b880088e9f1dc43a747298ee21ca237ac7710de91bb63b886ec8dbf1efc36f46f38f7e1bca3f8c7f30fe11e863f987a08e871fcc3a147ab90021eaa3abc8010ead1ec640087b08ff3204440747b990221ee23d4c8110f511da640887688eab20443aa471f90321c7a371c8190dc51ede40c87b68f5b20643d6479d90321e723b3c8190ecd1d7640c875c8c671fe4319416f8ff205ba3dec7f90f791e5e3fc87968e971fe43a546f18ff21bc238ec8070e391b5640386d48d17207c34547d590461a2a3e9c81b0d151f46410868a8f9f2074345471f902e1a2a319c80b0c65133e3e884ce8e3b1f3c267471b8faa133a38cc7d3099d072e38e81ca8e2b1c6c0e5470b8e3e072a383c71903951b8e38a81ca82df1c1c0b740098dc6002236fc6df00111b7636e80088db31b6400446d58daa002225bc1f3093e12dc3e188110e1605940c7880f0c56194c3e088190ece0b8c1a9434f86f60d3a1a9c37b06a50d561bd835488a71284229442b894610aa216c4a308590f5625283d487730e7c1dc43bd873e0ef21dbc39f076d45b624f84b48963127c25844b3893e12ca89fc4a922d93b060ff8ec0823312a408c439984220e6288ac3a5227d43f60fe90fca19f1afc86750f18a664452875c3a321d543762e290f0a1a70e8c86950978446425a865c37b219542ee1d190dca11f0e7485d5069870e)) (q (ReplayFast.packedGroup 6 0x33c45e68c8f194632042d6837717892f3667882e1006e345c692930d044e09e466f4bbb99122ee61708d1086ef00ac5dc850f04360e6c1bb9303192a4c2463c852f0e3a1dfc87d42bf857e2f345dd52f98092050c02d4bcd87060e1c5e68be919e23204692803725f6136c986822704e64be2986c50f0e461b6c291859119bd4bee01b8383070a0e1c120801317a24c2c113827325f533c61c18385070e314616882cf09ba00541204be987060e146b792e51a212f361c183851a2e4b946c34bbb87060e146db92e51a450afe15f8d63194200dc6d98d0304f236021d9c065011d0afe1d98bbb17aa2fa415f8bcd006e2f6c6288cf0a60b1dfc1d34bcda61200dc5e682731b03089c5858726857f00dc1cd8bdb043614b415f8b0b0e312f6e2878bda98a31a741c186a7070a0e1c62884db0a8e0904009826096171e141d342bf87060e1415f82bd161531461c1838704f209cc1318cc097771a9c34a83870702323c651850f0b4e31fc2c885230fb61f945dd8c950a5a2d5c577829f0aad2eee9848c790a5e09bc2ab43b387060e041d98d4d191e360401b83a70f0e1ca411382df04fa31445fe8c1487670ddc5dd8c891772328c98183b319294c0e015850f00920e7410d852d074e1dfc3c387810dae1c743769302876700ac5dc850f00920e7410d8377261231e429793050fba1c6429185250b6616c42d786b50b1a1f443d983a70efe1e1c36b86ed07664a7402d530b8e4e4c163c288009777143c024839d04361a7435381e506ee076c014930b177635a498693050e421c9c3918cc70dae1bac36d93090766016429183df1aa610a4061858b0a5a1c741f885a90b6612ec6ac846d080d4c361c18381044e0b7c625836d04fa06b4607530b900200a42878049070a0e043c387810dda1ca436d805b00b2089c2918525027a0b641578605068a3382984c383070e151403f826899e3089c3918cf10db64c1e2c885229a9320041c283810f0e1e0437686db00b6149409e832d0c0a0d146a453058a1e012410d852f04e6089c39087270e461b5c38e86eb26071b6c3e583b30b6616c42d7805b0a4614942b8929d0d6a1ecc3e85301a6022c8a8d3d1a70ec54c06191832716b120264048226a5ff32841218d40a5fb129405681caa5f7098466252f984c6331297bc3c3078a4bd626d92f380260902869c53921a54bc603387270de602421d6c50f07594bbe22a90d2a5db019c04852eb8ec64ba6381814a95a30e141c3838115a20c9c4e652e387060e1496bc0fb0b8a0b5a965c7470fa947661c1838725ad32ee1c2838119732a741918a7e99570e0c1c391d898ef13c461cc5910aad2ff60d6836c97974b2c9718c3918ee4b9c5e5869d07061a541c0911106da14240d98678979732ac9718cbb0d4e079434a81d317fa09ec5e580db1972169c0668591126d4b9e1c1838106dd4b8e1c1838106de30e49718c76a5cb16ec16852e3a5c20e0c0e981db070219dc96c52e18a0e4442965d2cb07060e041b652cba5960e0c61c8c77007a1a7434a838120f2141c0d8867906dd4b7e3f48090a59730e463b8cbd807a08aa657c065012132b627d905098734b2c65682df18720b6465782e1197a4b761c2838102b64b6e30f8344a5b306d41b652d780e60982160c2c10e394b563028344a5a7143c968c04907654b3e2879128a59b03c408a52cb87060e14168923d0b7630e41758cbca59319cc1b752c78b724452926c57324994b161bd862b0e3d4b0e3ae8772a5831af40fd82b10599100e2018434a57f1b3c8df52bd8d92169a2dfc5c30b7d4aee2f582bb06420bea8f5c0ad23d54ae6347869f0b4d4ade2f4812308594ad623a862925671ac40f9923921b149060fe80a7248212e2958c1f922ef45dc0a552af83021914235523b8d6248ea956c0af0162008237cc6f907254aae0b2862b06a54aa6358847522d94a9e3489059053547e60fe91f8a54b17bc09382fea5470834950c33f25294a7e1b291cca53b048c2f4842aa5371d843b552998ed21f4a94bd16b0cad4a5636590d6a52712e494692918eca1f32866c07304424332947c1f302ce11dc8ced19d22d949d61939274a51b0c9c09085eb05fd4a2e945827d04f63cda945ce7d04f2395a944cf631fe609dc75250f3a1e62e42943c76105f14a162a88656a50704e421a5177a2ee12e2940c1f9029d49fe2f4860ca4fb04840918a76a4eb048493a527b81f203d40f4527984f63d7a93bc9ff0906269293ac6b7239f07e48e752738016004c04f527183ee1acc194838ea4df0e0c0ba81e8a3e7417c8f9429d846e0a72936c27118fd489e0939226a36309448d8526b83464212934c13b03d1483690683a6a4cf14ec13251a183fe4682932c31d12b5498e2dd85dea4c3059c23d9104a0eb436483a80d2a4bf3b6c0d68e7aa39307f48e480d4a25f127c091912f0971051e0b2837b03de497c0c580c7019a1c1c3808146a4bf1c3438487010dc603240a35247a48e05ec1675251a4a22e5a92ec5050bb5496e0238234a457161c9155259852a495e0ef8318a48f430c92382d0a4ab150c133525387e2460405f8587225a0f7a928c6490ad22aac15785510bba174c7fb524f831e06fc0a3524d85521672925c14f24931c0c3b14815902a065225bc6b1096d491e2e1846aa12f1a5c84b8314a48b0a5412e8130a487) (q (ReplayFast.packedGroup 6 0x4dfe0ea81dd26fb4d4497081b4a6f714248885379895612a49aa537786ae0db29bad35126e732f433c5371941a173c50551e988ea27fa5c3c0ad23d12e0625584a9170211d45c3536f8952129c0d88492a6db1a9434985a6a6d7108c20c8db926b236729b4c6bb21fa167e8c2859ea53318c494c90caa6cf1f243ae82ff037212e29b2c0730a7615a41b38266a3ab47543294809804a033413b880900bd4d8e271856aa6c30a0c11952cf81e2103a614d2cf18514d7e3388490a6bb12ac2549356a6b703bc88e53598b7244ea9abc0f108114d561d290dca6a706c424a53178a464c5c02c52cfa6a613d41d387810db64b3c25384ab0c0a1e1c3768447027a2efc6928c18a6a700dc01a8bfb17ea4d4628391e4a69f12a4256934d8a720f0a9a5c4a7095219dc24852cfa59e30629a4c6b10cad0d06105834121ad4d1e10f821d048d4d1624f847f0b9a12d49a1d14d0c1942d636190b4a6830cdc18b533fa416148a99ed27b22694cee0258232a46b17ac91a4ced80ce33b26f2c2711be9374e6e982e105c637326e9cdd305d6379299cc35722594cde3908226a66b0d5c13353338c72119a998c53b0ad54cbe29d8566a65b13dc113532b8a720f1a994c5450791023e033808ea64f0e84073806380c61b52992c15d2647055c0f45321892205dc24d531f8922126c98ec17708dd4c6e288804704654a0e1ab82d48777019c29683baa4b7143c02483b0a3f714bc13a91229a3f144492d4cdb8a1e1492396c72d0db131ce18182d298db1804941472f8e961cba630c039022e302600c809e980b301416c92dd1811316e22a911498931ae41c78c850c190dc661a8be906e2344416f8c4a97e3006404d4371986a2fa41b88c0505be2fc2622c6e30ee530ee30f910c86e330ec622841f0846347c1b88d28987730ec16f8c4918c20b841b88c72989310742088c7318b616e463682d9189131b628180370c3e1774887864918da09cc297905099a707c48fd4c3ba3b230ec20f842319a6336c1b8c383070206cc33a8370a63314142f05317855208ca98ac61f0bbd329e30f85dc993b1ae464cc60d072632163bd880499031ae41c94c3597d232246408c8517ee4c5c64c838307024c5464e81b306e219d46538423186a03c482a53178832105c61a92dd194d4c5620f8c3500724c525ddc4d317754c560d6907699032fdc6408c3517fb0e0c1c08bfc99030b6c6404be997d24c549718383070a48f464c8c89083230d298ac383070a34d416884d5262a4444618531587060e1416884d51a5e4c548888bf0a62b0e0c1c282d109aa108c8888c0ea61f41ec1194db38a5e155a6d1c00f1a9b006404c4d3587060e149724d2f87060e1491e4be987060e1491e8be925c60e0c1c28d2f18b6105c9728c729a5f2fa49718383070a0bac16885bb0832368a5f4c2b907060e1491e8be905d6312a68bc27d044d2076297881c99db112c1de4cc5812211f48464cbb8dae1f5c2914c1585420aac5734be38a1e148a3cac79507751ce639c86f3195d2f6e2dc9134979706b404f4ad18362045a15fcbcb15a20afa5e9c78f0e311c6e299871b21e12b465f18db32622090c5688d2f1a9a2f540248bd30fba1bac5ed8023007a016c0a18c4a97b7331c6738d2f0d4e1a54351822b1ade188c30390790a0e35a42d3859104de2b2a5e9cd4d0a1e090c6978db30a4a181c6b78509261d2b461218385070e2f6c5e9802b1a2e2b4469a8cc500920164061809b00260904268907895a32f6c1218bd31a2e00ac1c2838719da2b4465d805b00be01040668241182a477e268911099771a541c286a30702477a568c6950d460124692805915a208ac3114ad1827a0e141c08ad119764bfe193832f14e12b461c3838105560a845688ae899db00ac34a83850d460e046768d2523bf04f4115862313bd345e0158243070a0e1c005803b045209042868cc5262a18149064b0b96161f72662cd3519c230240248cc497a72f4c68b850920f200f45e08cf105b62f4268bcbd303c21a540e983850d460e043118bed23be108c5e0907909aa4b9c16e8bd097b71bb43ef92ff004600ac5ed82430456345c894531583c2074c1c2838120f2477e8ef89de9a830904005907897c736cc6b18be30056350497fc6ed1afb1e1c1d34d419afa2f8c024802b0d2a1a8c97f85090486016c311813d1a814bfe6be8be3009200ac11292ff00b6050c8f28c66a627136c2b5531187060e141c392f584c64bd41304db3a622358c27d8db309fe2f346db531189de13d4279930f848634bc83c8be9007a0b6c62542bf857e4c3c27b84f519114c3e6b1850319410afe15f8bcaa61b136c2b1530989760fc2981c0e90da9328e2828ca2a5f7138c2b152e787060e1407782d6a5ab048c93f9093a126052a964c58b0a45361e29c90ba86ef141433885d8857f0ddc15f4d498ce617726a0c3850702277c1a28d409a4b012402d4d1797da181c5e94cc5819a0162651c5631777138c2ed437787060e04678837717764b246b7437786ee2f3465392e70cee107464e4c95827a4b5263cc5b91d690dde1c1838106ee4b2463c4c8f8016005408a4c79806e361c6db850f17da01246a44bcd87060e049644377806e33c41708d171a46337c1bb87230db6174496743778f7632ac66242bf857e33c45dd837719422f161708d2286ef) (ReplayFast.packedGroup 6 0x1dfc3c0871d0db614cc61e8cdd89ee315429d92c90acd336601b83a6999712a4256807507952bee0468c370156313c27b8037074e1e1c394822704f2310a046cafb272202322d5c4ab095216ac2d68c5f26aa311a661c08d15f606bc9c14afb811a022c5fa8afb185306c48be4afba70a2bea609cbff2712306a5d7c0ef15a12bee60680ab01221a4c35086231866181c89e813d175d0fee296871c812330a4609408d8d361a4c04883fb26e60fec048808b011a2bec66186a50d36079c34981dd035a4444121829b06ea0dcc26984d5237e0cc488e85e3003246ba661cc23185e193465e8c3295f732f457d4baf985e304c5df8c1909e200ac8994afb95f61a4c0ea8c33035a435c1ba4afb8d26075486b8baf0c9a2bec6174baf98462bee0d6837491ab0b4c1b1408d87f60244046472386521bc60a5918b071d0ff69bc8cfa811b1a9434985a7007a02ac350822b011a188c1fe8d0d19c6181c5cd43fd83aa1a4c86b83fd0b2236f46a38607159e0ab45bb43fd87fa129c254911a87fb36b467f8db11a7e16443038bb6811b00f4115824323ca134c26a93a1011a355c6d8408d83ce1a9414d84a7095212b41e1808d07fa15542c8911a8aab36542258da087fb2b0c5d782a315f502362548cf5011a33ea1fdc091011602ac34d8693095612a42568bf518aa31c463284f107f631d433c864d21d631641cf852d11aa235c5c7844b18be437462385ad099e1f948c243fb81164dec5fa409181164d449708bf4811b112c5c7408b811a4d3c04680ab07fa022c1fd9389187a13c4627803101210fee0458c6507f64ea463a43fb81560ff4045808d271230f41fd8c3718ca313c284852f04ea315427880310de241442d486490bc1022e1fe83fb011a022c0558555193e32349ae8411193515569c48c7b19ba3232045c0ab07fa0234391935d09e24e2425384a9095a330c66593a31aba086403282750a5e0e8466c86ef0fc212442498bd90c9206140128555260a022a661d3891986337601884f101230e9c297827500ca00c40484cc399864e1466e4cd1a41644a2661d35d082e3342391d3890e463354665935d08223342391c275043202ac278938926ba1c8c8528cc31aba0e8466c87e1275e33aa661c0ab26ba1c8c6618cbd08223692852c0ab0a1e32f46c446f180620e6c29782750432133c85286f1090a32ba661ccbd1b611c8e391841d082e3662391c52f04ea08642788d5d274635841d0864d0b5642921fec08d18e20fec65284a9095a0f0c26991e487f70234055872319860fec63890ff07fa4e3c6d050ff8a1e36121fed0ff271230e427b8215095212b41fe852b078543fe9c48c39005e13dc99b46f38032043a1fec3a121061c7489185b30b560d1c69393531b790fee661852f00ca02349c4872318721bcc01780ab09ee08549c78cfb19de143c1d084ab095212b45528aa115460ff41d583fb21fd336629790830e3a47ec2d985ab068e34549a98d70998702349c486f3198530e613e827119b11c8e9a7808c8de702349a780ab24261c8c36d84f7011a1bcc62a930718e11bce05586f326ba484c39287e504ee13dc25484ad078614ac61c8dad1b4210446b653af9ada332c2978c388de71a9434985a70156484c39386f304ee00bc25384a9095a0f142498061030a022c06183f0a42700bc27b8277044d331627a80cd2425024625384a90f0e1e0c37a8090811b02349b78cc481231f94048855b030a4e029c2c1b1094e12a49c253ad8a76099a9d5c50f192545760ff86bf22ba0e4a046ccc5011a31629a5c27b188502366278031015613d41d387830fca1e1c37a8067094e12a4256849309224d2c0c2864918e2023429693050aa531ae25384a918d546162a9859118853316662918518ea31949d4c41d189d31562878c54a74b056c89e5185a30a33149d2935d275210746d253a9a30a331420893a4a44b48941e953a7801a099a8e4c0a723914ba69748758a74b4d746b884131ab94e8e2878d50a74312ac25492cea73f4d746cc5185998a4612982c0c30b160fc28c2cdb126ba355e6cc84171ac13316055939f198a355a6cec7892609355e9ac8d991aae12ac2548aa507ea2a8a6abccbd193e09f41388dad1b523352662cd5700ce4d648c284f5006210441d387870f061bd46628da10a0a4dac0488cbd193609c46ce8cd0a6d7129c254847b26d546169ac84a7095235742258b8908fe2e3c3398d6d154a32f413e8c8c9afb00c404886f51af9363e29d85649b1746142ce4d57a6b2362c6c784111aad33163cb86f119894e7e9ac8c65273b317c2088c4ea6d712045c44cc58fca33129a9c5bb19db03bc16a4cc580ce14b467683bd198a09f465e8c9a998b019c6624da98a0a367633993309acf18243ff87ce815702ac6b34c6b8cea1242055c0ab26b2367425384a926d610446358da90cea4d4a9cdc67326c617829ccc6730bc136e60258513076102ae6b380ab1b714e5e8a68610a72b048c0fc86b1272745e48b652838b7603bc94140ab8846105c0558c6aa723129c25481b309254c4e2689312a6bf129c254935e903b09d440e538f895612a425683c507860064271840ea71b004c88f538b8de61c9c1135389895212b403f854507954e1e2dd82d4a70b19d424b5383894e12a424953818c92125a055d35d1b3902a605480ab0da9)))) (q (q (ReplayFast.packedGroup 6 0x4046ee8eff26e63b0a9edc4d509a61a9c34c836f06ea05d40d38d85012609949ecd38306c54f4e9e982a9054e24b29e9ca630562249a859c5090452090c9e993d5276601cc8598509199a2ab29eac6990d224f5433c93d7836602729eaca9f056224ea9e9c4ef0a12090c30282810ba636567bc8e330a2236529e8cea9019a38ca9e7c101028d4f3681b8f791d5238cc0669372a72f4e5c25c53cb82724f2611b8316a78f08dc2fc53c587ae15729e1c4d309a21a9c9c780db1b0a02cc2c453c1a77624ba9dfc5eb0c214ef62f59232a77300ac9dc53bb85622a429dcc059276f43bc40053b5a29a12e22cbc5970c221ffc3f753b381660a529d8c7c70fe2165a9d7c78525514eae1528a68a7530ab41518ae898c301cc04d41af835e31829d2c75d266d4e8e2e993a18ba22b3a9c8c3e50b114e3e0e681d901b54d161f29344a70703cc16953738056011c98d90ff00b14d7e1eb90baa67f4cfc1d353178a224c5a9a7c281051e1fcc7935345850216229a0c06719894cf610180daa66f1fec306531780564aa4023877f0f0e1e0483d86ed0db64c5a99ac01304c94c561478262998b00c4662530ba6b24cf238dc39f0e3547c60fc91f0a25f07e489751e7855e479a166c1fb059943760fd90dc980b2fa46024c8388e6320a983c6ad26894a2e2789306a3e7013c8f95289a5164a22942c6af250948fe358923ea36707ec8d94d7583e635d268bc02f1a2d42d61c190b4a60b13ec84652fd86fe4bf2953c0bb254d45160fe914488a711ec22944b5893e12d266cc50319b14a3e13a928ea1e31b3c86b4135826a43c297dc029265917e60969340880717e420150d983e643623f9c2190fe51df635f877c998703fc6614b1989522c6297cc36f25930dd40ba8362a55313d4400528f80ca14bc12c528388aa0f22568c03d15a1484e8428116a3fb17ac17e51f780e601bc14c5185a3b207a406b809a8353006400780d90352026289ec17708d543e60eb81cf036943c611e8316a1bb0a941c590e71015415620e84231e1d3ff628882329dcb3b9417082df1e0d3b9677282eb1ff94146828900305d63ba2828c2e105be3c5a6c4c5bf05a9361625680b503d115b60eb856c9af307dc0a54d7588ee45b26b6c1f103f607dc47949ad820e26b26a8c109020e268a69fc9e913d634fc4d14d4783ea07e44c94d3f87ea11ec7844d3985760bc2690c57f09d915b610181b50ada024c8394d19814e15c41ea4cef80fa116c1e44ceb80e6099a666c6910d3219e21a0c6cb0681332e10091c7012a024c649d07302bd320e40891fd0965313e0f9818e988707f49544c0d855a0ac449a4c07864a0c8c5054bff8d6e49fa5efc6b703f247dc94e4bbf85d60b8c6414809977e20246b68c43177e20246b685051926323433982e505be34cc68a861f0b76176a404cbbf1926323462a8bd9101233aa5e4c4450bbd2efe6068bdf19262efc27a802b17ba022c2d58c4317f630bc985822705b209cc603928317fd2efe5df8bc905ca022a606cbdf189e30345ee808a97bf2f7c5ee808d0b564d746a38c9a996f1414887867325f52f7e5ef8c4f989e2f742d54cb38d6e4a3a5efcbdf19272f740464bdf97ba10442d5803917be4e1469f82d9242634825efd385193d2f763dd8bdd17be0b940838c9326b2107c20c8d99187634ea649d359006613dc6ae8bd9082a44cc6b0860522192f7e5ee8bdf05d635c25efcbdd01fe12ac254842322960e9486e8c9297bb2f7c5ee8c8d084632a25eecbdd1966108c1218cbe9967090c6594bdd81fe2f725efcccd0f764d646ae8c9b196e13d401a82431a7603fc5ef9141199533363dd8419082a106c6b88d6118763334278935f1ad9338e2849314999b2f6401380ff228234cc665d13d028618148994cb59952324e16f8d2c9833009c97c4bdd8d26129c25586a12282188c22347bb8f76324c04691851aa11eee3dd8d8919de2f7462a88091b0a0b8417582e71a32414469c4809805213dc98382790fbe1ca499647bb8f76022c2d58c19189e338c69c47bb8f760b7c68c47bb85ca34e482a82e51a7216ec5ee802909ee32d46778d790606202426d82d11832332c1a383571aea33343dd826b21f243c2909c1ad227703bc08b5055827a484a6bcc6a503ce32d418182d305a200541ab829904813156287913b18aa36246bc808b011a16ac60c93ab02b600e41708d1901de41526bcc50f18aa362421193a298ab143c89d8c4f1af2315289dc50f1a724b242878d390a1e44ec6c48d79a7464d6420c8d78a593143c045808d0b5630649d58ce385b2338c68c513b85ce0ba489d5213894e12ac30f8446a35f06b48be5185884610646c493591af144ee04693aaa2531e0c3f28552a0a316ac0ad9050a23b011c02d823321ff41ec37350518b5603bc82890a5807241560d6810ea0a3022c0484da189c613542b54d95808e149439582329aaf01cc99a4d4980e609926a3d35d189e34ec16c8d1d19c703bc66ec1ad20a9313e30f93a4988716ac04580911a9211145fac1ad02252bee37687908b5702340558c3715f631c45fa85aa987b0c0c1684bf589ee313c01b83a70f021b6c3c387290a0a337461e87bb188516ae63a808b17ea2bec63880ab011a313c2d584d5082e44ec62f45ab986e00dc63a85ab09ee0e9c25490d318b20e7c27b821518aa) (ReplayFast.packedGroup 6 0x4fbc9f982b111ea0ac49f681ff088624d29f9c92d136e034419b8a710bd64fca9fac07305294fce18d861110061f2425c93f188862a629f7c31b152207dc9f6c38f0eee1ffc9f2c5d10c254f4611482430b264f449f4834327ca26e29f5c20321654fa634f8a9d054e29ac9f3d3df27c54f9618d8339152207dc1c78d950eee1c049ea93e18246048453b843914f54f6e0809176a7a30c6c9e7833906864f449ecc9b7056223d29e8d3d1125a4f8449453d185620344538812108822a649e1c4b9020e45e2984c36705a93a0e7538e4505c63a0a84cc5eb0c1940660a581bf031540061b5809c9c5f07fc6ca45318a620ad266ec10103291df60fb8d9508822b12298c59115510ad628486910d3e0ad4298862320321df4565832b065a2a6c8df89c28efb14c480c85090d3e413c26b84d509a61344114877d05ba0ba48008f1501de33b495682d321320d6466e8135242e00842c483d701011df6284904f0d3e1a44311901909aa1df4752930921ae46fc0e793c3062e4f6c71780cd065a23d29e1c2dd05d240042f18f14a6134f3c709c32b15211df634f86910c464c243be4a23840a02723ccd0830fe51df6511904e8a630c6c298877d27862b2c1a1833f0f32270c54d90b303ee083c70953c38a12174482747998a12413c9e887988efb38bc1148509209e24dc0668ea50ba22b2c1a189c3102a041c78a45318452142482787990efa14c41ca833d278642ca298c77d27b242cc10482030a12413c3cc81130a614f663be824304521424827879909ae134c26886990d4a1a449e893df0b1202d42b68679084606bc78a53d18686108c5fa8f14a787035c29893178d4e1a940d69085021d1df671782290a12413c3cc84d50efa3a940669317067e174449c5317a09e24b451186bd06360ce41a1892911ea04840fb838f0eee1c042118d788efb413c3be833d0662205478a8d4d05c640026a6c2d105a60d946a651978c66161c561477da09e1df4511c5d1279d1df68278343102a14c62118f14856b1a4429882b50efa404454d85090d3e1a443118acb0656174480e477d926e142434f86910c462b2c26a822904961df49ec860727a11df649b86910efa435c8df81a71386205498b8a1e8efb2a6c46a93aa856b14c428486990d220c6c51182b5216607ac1068203041e2a6c1ba8ac50cf21afc3be8471232d42ce9e1904183be036a15ac531144608a412193a10a62288c284822904860ad454d8acb0d72020c18d84d709a6134434c86a50d224f7c2c480b50ada19e423881b3143e07c41c787790f921c448b68191158a059c2448abe856b2a6c18d86050686270c0fb82b49d833b04868877c856b0ad41f48e13958a365635f91a90ef90ad606184d309de13442c48281056a1d3c3ef8528998b44c402c4a2394462b2c284824309de42ca511ca23067e2a6a511c5090d22181449b831b09de1a64152824306720d0c6ca8a7d138604842e98107159a35e433c870109761ddc3be8ac48a6314c451184d309a241049c8824b0d224044284869f0c4602cc14782372372277c8068e131d1e3e540328cc4a08314243488a232022135426984d10076092c9c888d58d321a4411b828f0b2a19e40d9836d11aa027a808c20d21ad288e348850914464f048df83990d3e188c277824b27b60fc41eb90410c0e40347098e8f202203349eec04927714f6e49c8633138a08dc53f831f27b3384c0668e8ea683161c1f85041a06e3aa4719934120814f3e54e93cd856224e298bc32d02023bd2511c6910a1200ec26a824b14464c2686b81a70139288e34c869127a608dc14785950cf206cc04b836d11ab006403888d48b2b0a3c34c86a50d221a7c1b7837502ea069c9ec905a8a63134c2688595072a4c5c29890c101b60f6c2c44531867e090c28484ef144614c431990b38ba242ca319c939055229aa298c5872611133e2988633099d2b0e49c89c514fe2ac49ed8121094a0dac1b38a21279e2a32511c331067a0cfc121831b0a1213bc66693db144642cc2e78ab394da0aa449d4a238a1233349ed84d50d3215bc1408587279a173c49d8ab31502271c25280a706fa04840fa93dd06ca288c080814b0dfa1e7437183d302c2059c1da846d15854f7654082d1151e0aec70480cd1d094f6e567925112714c5e2ca833f262e08a412193a189a613449c884d3276633ac0398365013d4c5e121850927ae333498b93a127ba24ea9d0c509199a4c5c9ed93a0902b06b46a6810e8b2b090c26984d10d3e20542ca93c127224f8e9d980b32372036c1a281cf04064ddc18c53bb856224ba2cac2430636134c268833906864eec9c880c30b2a0a0405980db03d6080c107811327c60e3c3bb87790e021f2425c8a1d138229ec08081211af14f8e2ca82b314e226dc50c8a990e92048408091cf20f64c6c76153bb8b2a4eec496892911ea4f8609081f7071e1ddc38093d5820e052a40ac2290486134c268881527aa4f7c9c8456d86de0dd4049856ca7bf135c26986a5276602cc6758073013e15b60d681b3034e49bc098856d06894f56121850927aa4c5c9ed93dd8b9e24e29edc5cf24a14c5e28484ef216740dc7bc93171c65205604182430636142426984d10d321a4419c8343216616249e980c327b619e423881b302264f741538a71136e2864090810103da20529eeca151362)) (q (ReplayFast.packedGroup 6 0x2d940fe8121020e17bc0a586fd0dfe1c043d687550f8a10ac17a841309651e862f593068dbb0aac5b68b5f16e607f405386b707aa1e8425c416f83b2384414a40dda4a22eda035c5cf0d5a029c25281f50c1a200c3fd87030f46072c962871f0296053c1e980dd00d618a4080810500a605bc36e53e7830205dc1b949d192120a844e8524586b20b52290cb6b03ee041c75f814b1dfa144437f85210eaa1f5c17a907b083a4c6c6ea5243a486077c92252438d4e1a9434f81e924860c625b5cb6b08f22dd29c9c9eb147546160f58d9516ad1c363ab870c9a9b24244ac89eb83f227aa4f9c2a116062b5c4e889f315f9305660a8975053e251a4f9c1fd13d717ac09086b72309262e284831b056a1a44121822913d627cc1ca91bf066235344c593929eaf0f842c4498b855e260c15782a31eae1ad425d8437199a262c48685e90ba23a0c402c60d0eb71d6c402539385460abc28486990d224d044a488f7127a251435a8f57024207e44a5836b0cf2244423881012725461625c87c520931c043b087ff23fa052c171860c946b059c8ad49f3856a27ac15782ad09a613444b59081272127ae1148243055e0ab418d84d309a20cfc19c8343088210f49fc9391055a0abc9fc850909aa134c34c86a50b0e4ecc2ae8a35216633ac03993e5013e46140d98369023611b420393e713e627a44f585510ba60fd482453e7a7ce2d5251ac6990d2207ac10183751aa219e42388b550d7612e451a89e6a7f323f44a7897327d704849f3c6bb269f07e49e15323857647f27abc5510b9e3d5c7198f7926e640da840c22904861a7c9f34efd9dfa415478b4a358f8a1f0c38090e1029606fc090818f14693d6608385d11e2e164478c4e83820e3a0a7abc5510b9e413a6f4c121159a041c0a64acd8bd61bf4381875d10060bf415d8a8b06ce2b3466ec6ad0b9e183255fc6b703f212e2534c2410016013c9f28d8485f70cdc53e8249045a2a6c18d86a70d321a94149828f05f607ac0f881fb143e24dc8dc819d26450bee2f58a9b0d720e3c3bb87790ec21c4417d92bb05722a2c1b181750302287c9308abe8adb08b454d831b09a613442b789c3068a08dc2c48a6921ba24dc1f4856c856b0ad455442bd8c660cb49ef42b5856a0af4126471b99ba29fc18e8a9c8b2b0c7c1948a70857b0ad42ca83950712134c2688249057a030c85983e50b124d7c140828f05661d24841871b0b223c943f98f568e374d3c7ac42bd84920cfc198833d072a0c6c26a84d309de13448cb8de90b1209049e483cd07b60f5c0058013272e099404d82bd0b223d047928f571cae0aec84042bd9ec63d0c7938f590a36086c15e82bb0e3537a619f8249051e4fe42c88f250a5e37a428593eb0bb94fe626a8331072a09241499397051e0a0419f83891bd63d0c79393f71cb2033449482b305761d248419126a7ef02741b585dd0a154fce0d6809ca7df067404b481580722052847c121239d1cde39b82328f1f1cc43c7908e8e5f08cc39782b2a7db040417a53e98c3e142a9f1c4bb0cf1165615a93e309a6134412493e91ec637a41f28589051e08dc79285950a5e4fae3248f631e9a00ac65653e9a7c6092426984d10b2237ac1f28589046e165411b80b30186134c2858f4f0056175c1a2813d2372017c85d86e71eb2420c9a7459589aa0dd42ca93eaa7cb01c40ce809ea7c74f4c12482370b0e0fc49f0c44308820d129efc8f5055226c29e4ca5f055224a29d0ca9125870a9c5325091a51a4b0c1c74f938e061e8c1ea81bb0295379e0138de69de71fec402875d0ef60bfc0dc838e9c230d7403d91cc8b270d7413342b5856a2aa22b6cac50a6307dc6ca42b58a620ad428486910d3e15b43118e110732435c80881cf04160814114859327c223d415493411361164e2c989390c662b1c4e28a2102023bcc18f93c914fd3bce77988151d1a03348f84e118ada0ad4298850927824e8411493e11c224f7c19589b7041242ca708ce1309a6406c80585cf212238446a4802b1f2614bc65653e1865a4f7e2e8901aa743142434f86910c462aaa848c4d511aa092a66ec321065629c22b6c2b50a6215b48488cdca72f1a9c35282d305a20d6407981e8a1230e541148e31848635369d090b299bb0cc419e833f063614248cb8cdd0ba238c266ec33d13720c6c19f833d0662465c11485930a12135466e8d4c9dd301841e34d4da7ca1fec3fe875d0eaa3534741c5d105e9353609f81011a9a0334494890f212247f26a6c0ff1d4e3a0c2e782e305a247f41b38a8099bb135440a8d4d19ba03440a081ed12523ba4487909185760d944954cdd8b264f9440187c909724f94401870319ba29ec21b8a770ba2041c96a4cdd82424f522b6c2b50a6208a4121831b0b26134c268856d278242443028a91054e4f849ef8589272e0fa40fb8cdca7c31a7c9f18a64a1230c6c2c993e906720d0c54889b903ee0e3c6ca877727c242429e8c1b1022515b615a85310452090c2c9869f27a218149f6856d15220a9c9f393978636134c268858913620cdc52f83e90bd6299c0ff93968adb4fb428482b5048608a49e886050636164c26984d10d3e2a4415381f7071e1de4388856d27c616241f48cdd9b2a299a2b6c4d709a6134434c86a50d22020c9ef8589016a15b433c84710366337450a53ed856a14c49e8831b0b26) (q (ReplayFast.packedGroup 6 0xc6c198833f051e031c2c88dc70e421c94841874b1be639ac2978dee818f134c268858905020a4c116838909aa13bc34c86a50d2215bc34f8a93044e1c8439290830e960acc1f88211232e4e5c06480c7019a033c5f38beb1b22382489387f30692388c1e3807d1c42416a12bd28d14e90326147822d05021a6435286910ade1a7c6168dc9185639b474280c901a21fcc74f83c700c201f412b905b0692388608d9225039626ec53a8763251937ce140828f05664a3c0668df29c3b4c3c3904e1b844a4f048388c15051e09226e3c2271a2e00a46e34defa51e1fcc12c8ee91d392a4e014802f1b9124c654982b11261001e15a8007044a093419f822527ed36466fa828f1bdd001e6c88007182a0ad41358279044a13bc124828f1f4e38743c086db17c63e826c8c0071b030abc3ccc2ad12d5085601b8d80800f0ad45548225049213bc9e9828f0f3216440038df30052089c393878510023e6a003c7990b224f4c2c38225049208dc116824d09a614bc1f890bb08864e2c9e9858705020c6c277856f27b2001c71087f321061c8411380371c35001e090837d27a60a0410a8029044e1c8439390830dd61fcc12c8d91000e503c9434799a7a60894124828f0f323e9c6fa92fb0e4e1e1470eccd91f391e669e98587044a092411b822d049a134c1f890bb08864e2c9e9858705020c6c277856f27b238740149411044e40fc3cc87209c3b13bc71187f321061c8411380371c395046090837d27a60a0410a802925f61c8439390830dd61fcc6c99287056221eca0752878fe604841be892d126201640fb80050086095c91283d306924a1c3cf540f8fe60ac40fa805301922a4c91280690dbe05a412b533b8a264ceaa06c7a307a9502e0d98ccca71729c41588928a48b03dc92250ffa1fe4c6a1d9c02f27160eca6e9c2251ba6377c16f8e0a8f274f9c23641b78f260ef20c9c193036e06520a8c43f156d05360a881b902995026084915aa49f07bc24190d928021f143e180cd0e0243849275407837e063aa02c2b905e1500e4068650a2d7120c86c916b2509355ea0182eb05be3ea46ab9004a8073c6476582e119d60d5c7755401890643648718194a7ff4fd41578f54a7fb0c844a7538da1223ff615682af12ed3e560d9837491ab41ec7fe45218eba4a9215ac521056a1a4446a8f9521ae40440e7820b04961a4434f824d0a12188c9c68a2327fa3d5411b89d1065a2c0e58182a1132d4ff615782a327ea08dc4a4832d11ed4fd69fa832d064223e29fac95b063e242a9c6c4d309a21a9c34f828f271a4c52746c5911d193e5612584d309a21a9c348869f049a14243118f952166073c104820306da4fd44e68a23271b0d5c9c68264a7eb08dc14789df14453e5660a8237051e4fd45118f9505560c744ac4f9596e60c8458b4a2394463a3c1368f94a7eb0ab4157894f12ee0c849f7c5d127533a4413d901c944709ec1378e6491ab148434888d521ae40445114f559eaa0cb419089dc9eab2cc418f8a0e91ab148415a824b09aa134c268824d0a1200ec46a858907ca305660a82ad055e0a8c4a049cd9eaa0ab415189cc9eab3d5414f832b16053d564f7832d16e527369d4832d13993c9e01c93e49a9b35347934f3f96ae0a7c5774eb19eaa3ac41718f3e960b2c141508998a72b03744cb525180e24fba8c2c075013543be1b2908aa123265c1558b7282fb05cc0be83729bdb0ab41518ae293e715445ad452193e6148415a84d309a20f942c48249051e030c6f684ef212209bc78f93dd1e41424627793f494d329a48594f5f83020d8a72cd0ef00bd27ce29089f30569392e75b85911d7127ce18d86911ebe142c30f8249045a27cc4cb8e4b237e0cc48484e4b863630544ba82371c5e0d14221899093e70924285861f1ebe0c6c26984d10d2246148df83311c9616241f089f29c973d7c285861f049246141478ded019a4fdc725826f1cb14616155831b182a08dc1a2844324a13d7e18d84d309a21a4415682af0546142c30f8f5f0b1225044a483e1237e0cc44a288f713d624f27afc2490a16187c88684d50d4e1a4411b828f05264e549fe91bf102a46147a78f5f083e3ae29fec61f068a05740ad843f26163aca9fdc04727714fd67a793dd1ea54e5694485911e4f3c9c1368e58a30b16441378f24a12324244ac928d1d061d543af5081816e4fd2718c51126361cae39585229bdb37ac1378de09a9b09ec1378e4a96eb374c6f64b6b88860d125afc6b9131707dc848452196be262c26984d10a420f942c49081072a430401d8e308a430fb4284831b09aa134c27784d10d4e1a643528605088a10f41f28589050202cc121822925464ecc0b7855d1a9a42cc0f4931719d601cc08d809f03660da4236840716d638bc50490f30a42041c7884b6b96da27bc5b28b7516d6041c9ca4d4da30a2e425afc98b16be0f8425d84c50882110c21b89810a12333426984d10b120c6c26b80dd048608a46a6833113f607d492192e99d06041c9745243824604845944d4d82de0d14921836e96bf0ad44c5831b0d222d7c9fd8991132e38bc4ba91bf066235329fdc2b513162d7c18d869107e2161c60a91bf066227ca928cb7316da07f435b85d109721f143ab87ff1d062ffc4f7843f16c92d7e18d833f06720d0c21e8b5f13223846717897496bf0aac5b68b1713de) (ReplayFast.packedGroup 6 0x34fc5d84e9d96e627bc5b68e858d6e275a711c121131704044c54e21a31635e269fc6b91c412dae2e8860c93d32cc449b8a3a8efb054415a80070a0e092411b824d06360ab4157877d13d20d0c22093f893d3001c15a85870a0e09243be8237049a2dac1f849d783f24a4a3bec151055a0ad40038507049208e411b822d049a0c6c3be834307da10f42b489d7216607ac1018d51161e27a43e28b5519071aec25c49e98e021d8495289e9161304840a549d786360ab42c3822d09a61a6435286910d3e42ec06c8d3f06d22a5c82d8e230236275c58487630f922d5435d84b9167307e44f34b138d7612c2584d2a505f20aec59c49d793ae2c545888b09162607e46414d3f81060c6c1568293051e135434c917d1aa22c3c33b939706da0d8c0c08161080e34fc090898b147939b68288eb69c471a6435286910d3e416c23780f5027538267728eb0931707b48c7814a8efb054415682b5000e141c124823905260a3c12685050d321a94348869f0efa08248dc815702b6416c54b898b16b12a5e03884d909ae02548a7498b855a28f449bc5d1021224c6766826b1d75165e35a85968efb001c15a85070e0709244c5824c82a30ad40038507049a0c6c3818931153605441a1877d1385054649b8a9b03f6141c124823714fa08b4126831b15961ae44c5838f0eee1d849528150931708dc1a249318e060ad40038507049208dc147822d049a0c6c2c3938b13160d0c9ec812112620ac435e81f7020e35e437e87010eba1f1495284b9126610e449a493182420df449884a5045a1a6449680a703ea041c0a586fd0eba1b8c17c816105720aec1b18a8293170ad40038507049208dc381938b0b0e08b4126831b279e1ad454b83f11316371a54bc703279e1ad415a80070a0e092411b938b0b0e24c4116892d07e215a454b8dc788864f6254bc0a70bd60df425286990ade07d4090928d0ec61d843d181cb0f9e0f4c0b08451076a2a5c244846c8e07001c38183ed1536388c562470387da0ad40038507049208dc116824d0636371c1a1843d1c1239b453d89c1156a048495281070ec61c0c6bc4e6d800e388e2838dee9c132a6453889b7152a1aec0fc8df3a34e4a926e3cdf30d7a141c124824d06363824116831b1b8e29ec710c5eb0ba23bcc3064e099c5e2b1a6f9c507049208b41268a990d7637a409e8e089bd32a644db81f9136e2a645388a9d0d764a4a15acde9008330549e9893727562a6a003c4d9056a01040038df304f20894124826b051e41c411b80b301b2135435386a5272e3e3416f8ecb007206b49094e1b82de07a26f9c4d9000e37a626984d12721324e94f809e956f0124534ccc517c515b601c931685f7134c2688589041a0cc43538a68829b1aec9d884b88083136400382b5044a134c268824d008205344e18343067a0f9456582fb0b11053626c800707da010456282b5044a093418d8249045a07e40a6833f06722a6c53e86bf071e1ddc3b092a5087a2ada0a6c4d9008204f415a8225049209340a683890ad9053626c804115960ad4112824d06362a6c6f483311925010626c82b5044a001c126831b07da05340208df3068638bc4e04df389b2001c15a8041029a1af4112824d0636092411683ed1bde27045638337087e29ec6f98ab4952717449d24041829a136415a8225000e093418d8249045a0fb4020833903ee1af41c787770ec21c047178a7b02420be416f8d78808305340fb82a709b20ad41128007049a0c6c124822d07da010470d8ac714ce08dc5498a7a9c3708946f7c24d1b8f0c6c717404189b20ad40148007018613bc11387270dd601640248043029a0a9c1128249045a0fb42b78041158e299c2c38237155e29ec946940d0ec5010626c82b50052001c06184ef044e1c9c37580590092010c020814d03ee1af41128249045a13442b78def0482161c12bc4b90f8a1f043b0879d07aa095c558414d89b20ad4112824d029a371c1a1833f136d371e26c800707da0ad4112824d029a371c4e0833d1531371e1268dc70636092411686910d7638248df89c5136617ac28585c90c1a200c9b387fa9c13371c18d89b7153a29c421f8a951be74a942e8875d0ff649fa6e3c331066e26da0a6c4d9056a0894003824d04920fb4061814d067e0ce454c8dc70e9713bc2688029044e1c9c39286eb0e9601641598041050209020a6cde91b8e136400382b5044a09241268de91bde0c6c11683ed158e29ec35a928d0bd61d8c3ae87030ff60534175860c9b8f136400382b5044a093418d80c309a613bc26886bb23e200cc6e34def89a6134411b93909bd3136415a80070186134c27784d10052371e11387250e964d141594d91a43a052a649cde914f930b607b81e89857136426b8c92818f00a497d80492171001e15a8225000e031c8388be789a61344124824d051e3054132833125e5031e15a8007018e2aa2549d28d0242492a488d24925191fce09c8316818f134c26886911c3646fc063907104ee0a8c15780c9051e4c542c488f706ca0d9c1f08911129625140f6834982025002064c2250491031e3488e1b237e031c2c380c8819f0aa449740c9844a0934124831b06620cfc11693c90c661ad42f5850b0b920f8430688030ff61f243ae82ff251a06e425c89c0818f134c268858905021a4470d91bf07120894277824d0492))))) (q (q (q (ReplayFast.packedGroup 6 0xcc47abc9eb15a53d063be8a289c771adc25c42fb951a120417d499f8f8a1eac21248479372211c1bf80070d22267c10290d725420c6c1988e3b1e820fac5634f418d22081486b831b06d60d942bd856f07d62b24774c6ad155e2a2453d84a50c560aec09092349c772aac4f58a72933f267c50d4be7a24e0cfc5d2c5090499267e003899f134f0fac553499f92221df45568845155524de8bc84b2922304040fa94010c5f0334317477d890207d419686b70efa03348f74847800e15f453248458bae449a3bec101065a1adc3be91768e9704e418c462f8202436424187c50f861c048708149037e313a17dc1652396313a0a8d2072691041635b85cf0209001e3488151237e001a035c7ff2131001e03589fb000e14140a891270d2246fc035850709aa134c277874b122240441068331049242cc1f6822d05f60a3c149856d26be15a49cb836b06ce19dc4fe86b5055e1a642b78dd316ea146c49b89a9108e267c42289a1093e0df42f5834b2576269c3b0846d0f9e4f94317862d00461c74373805e959b049c21549e983e612e43e2876113b24aec4f049118e960abc0a88691237e01ac47f474b8d2205448df806b13710416241929721b1037684091cc81a3173c8b5406b89a613440358f570b0e38ec035800702a210dc2208ee907320c6c08283312486041c0688997174a296c06e84a506ce051c5a540d1800e05440358ee9020e10dc1cc833124861414220831b159a04f408981050a0e09245f3822d13d224443a5814b01a207b44904e3b80d611040a883990636041409e83311c76465c15789829c77054403583990662001c77481051c760abc0a8806b07320cc4082813d000e141c28284d50ad20d9c08982d117ce3d0448989150ba2041c15d8eec9e8304047a04e3b8d6a0e6418d813d0a0e141426a856906d60d9c083809d02260b4421b8e3b121e24cc2e881ed25a938ee5ba80cd1c6a39241708e3a9cdb2b1c1938a7a80d704140a880070a0a39b40359127249e2aa4943c98105422bba927d03f0c663e6c2cbc31f13d501ae0358597172148ce2f5837d0ade0d941b58b4717660aec31586ad22af48cc8fe459782a2001c2829127000e05440828e6d00d604f47aa8597166204848ab924b86d64e528abc997093e3ca652d8101028e493c586cb4b06ce2eda2cbc9810a92133c1b2836b0d6e07e44f584b9161a2ccc79487c2899f1adc4f58597147501ae2c384cf00d541462b7836506d6258c4ca862b258a173ca0144cfa0a20414267406b8b0e41440a880070a0a449c73681050a9215bc5638a7b155e1ad42f584a500d60d941b58a89229e2b2431592c5280501ae49a81f50b0e1524277806aa0a3001c0a88ee91cda0414003850502a2449c348854920a22b0c15790d7063607e40a64f298ff23ca2561c6bb21ae0c6c09e8ac314df07e44f584b912521f0c3fc8597142e0d941b58a6f15023ca62e7862b0ca1165e0fc84b90f864384080917723e206fc066818a899f0abc4bf434b86fa4a62035c56f158e29ec448888d155e24d450e8101014e12942f5812106fa0cb435a814b0b2e01ac37e851b0eba1e74371871f23fa0f4c1a581670b62133a0a6c6bb0ade05344918f2912b5254e8ab916c829b1aec4f5891312a612e40a681010f821f0c8bb91f10f3a43840e281bf02460f540c5802515f541460038507049a0e540a84f2982424f6a736c151000e141c72dc3310499373e5818aca95fb2bf4562474f866a188a15bcf2904da396a082c3ed020a1a440a8820d2022030c09e8389000e141c28284d509de0cc412490b305f60a4c2b68281272e0adc3a787df1ba62f8c70441058d2205441069011018604f41c480070a0e14142a484d50ade449c198824921660bec14782930ada15a4140939706d604123a5cdcd04d6373a082cb7509de3824024874b20a204147368cdb0fba1bac02c802900563aba082c049020a040402c8a570dda05343ef8cdaa0a3041c7a0c5d112611d2e159874b0e9a1bac02c802b020a3aba6e9d0511cda3d047b24afb80924b4c57d805896eb374c5ba4f1da43a0a8456b8f1d15bd48764ac89651e3b04849914e658ca21a043064e4f9e3a393c1358e649e3b09dc1368f1c95fb26441508afc945f24841508a2e959b2b2c53e8a1f02422b340f6918f8202052a7a0c2e305d63d028a7c5cf1591449e348869f067e188a319c63321730a8c1578948a07f4f2449ec2a3055e24f27cdcf9b055e0aa45334f9b928a0a8c49a4f8d8f1e4cea779c5d11eed3ba61b58568935b04044d64ee592120aac4f74ecd87ea10aa75bc2031b093a7e1978530829b07e40a64a97864a4efa410cc1527a51df60df88208dd304848fe46d98dd21b6215ac46d08ce05ec89a4151856a001c283824d04920c6c116823702a21df454b8eb11d6e0d0c220843d1d3e0aac71789909d6f0ad40038507049208dc0a8877d152e3ac4116824d0636424475b82ab1d9a2d7c22189089d9b0ad42c38a9707e13ade3be8b569d6325641558b16952f1df415a80070a0e092411b822d049a0c6c1f68a97068610f469f8e9f1c5e2e4274fc9ef16da2d9409081f9020e4bac9524d3f962e38bc5964a9787da1df40a882b5000e141c1248239052608dc147822d049a0c6c28286990d4a1a4434f8345041246e40ab815b20b62a5c4f48b571c5e) (ReplayFast.packedGroup 6 0x15bc437887114ea24a450b84ed2482449c1da85b908de498453c404380862a9a12bc691041a02cc68c91bf0d4e1a94649816f0016003c93440438c26161c68c8691237e0e24140856f093e1aec0218ab9138a2ac453f812303f20df42f784b90f8a1f043d887610e3e10ac21683f307560ea412b89390e5e404418d92a484af127c34c856f014e490437183b508a205842378ac080871aec30985871a321a448df83890b02161414080070ade113c061901105660c6c3a4874d20f61bac02189bb1366212c4de93ab0b92173c41589c70f8a0dac64181f31339010e0fc927d239e45dc0138059008601240238256889f1aec30985871a321a448df844f093e1a642b789bb136623d44de837d024e17ac0fe80a7097249043e287c1076a1ec438f86e3085611440b083f314df11bc4df444f8d76184c2c38d190d2229bc86b81cd040a22140fc84b90f86438434c856f14ea29dc4948a1717be49041f983b508de29e4225844f0cf929be68c831b13d61aec0fc84b90f8a1ffc53b85e90c2216445374d198662488c549c2370fb1184e21e86130d3e4f2c34891bf138a2b1c53f8a358d76048418f934e8c27181435a869f27961a448df85870ade2a4c30989c1155e29ec73681210bd61744083860d1f26200a442d20913ad184e54986b50d3e4f2c34891bf0712161c140856f110a26ec4d986130f821e7468c82b311ea1d24808907b063647c2442c6910d3e001c54986b52796161c2b7888520220834059831b01b6444451a8ac3845a092251ac1f909721f143808257038a4f52442c6b503f212e43e0879d1526001c442869f2796161c51a822d04962b0c18d89ea958724a468c8a7495271ad434f93cb08521a448df82811f1a2b0c4e08a7b1cda17ac549928c958710a41408f8d000e221435a869f279610a434891bf0712161c140856f146a030c80882b306361d2436b907b158626ec4d991f18ba24eaa561c1f91c761f142e881070ffe183c96991f0946b1ad434f93cb0d2246fc2be85871586435c0f581cf040a12e421a87c30802438451a899d24c226fa51ac9d7142e29e40818a3495871ad48df831b158626cc2f58613268717449a14ac38d6a275c0fc89291c7617443be87c5142e1ffc102860f0b222b0a442c69f279610a434891bf0b0216142c382810ade4fe444286bb110e212c9f181f9045a3e3471d87c10f3a34641ea88290146489c276801119274ecc86080731925212e425884d09d9221e44b889909d92216442888709d94fe6447889309d94f8e9f1912510de275c42553e3909a275c43853cb86624f2a415c5ef024e1a6434f87b10ec220aa9cac1f927b5493e0918bdf24fe106c8bb52278442087c9d94845820e04244ce482b8856489c1f982b90b8d19ee2dc85de8c27320c589903103f211fc4ce836b138d183e309867b0c1d20a6415882909d90a2e2b38007800e0fbc003857d27c64fe41558845272a0a2c221924ea7f3001c1f7828b272a2114003857d08862f9a535c939054a29aa5f3cbe712694f8e00383ef000e15f49ca828b27c64fc42218844a7e3493c1508ae4a7c74e54422828b27e1298e348869927c50a2e9fc8a63108a001c2be828b053e5004578428b800e0fbc9fc8a63272a2114003857b0afa1a442b7869f28060a844bb896d068602b431185c90a12175c1238979045a1ac423f828aa807500457453f9800e0fbc9fc54018d221a7c1a18ba50c454fe69fc8a63108a001c2be9401054a111449c5401888a29aa9fcca63272a21142228a9ca7ef05dc0da4a63800e0fbc53153d388fe4d9a9d8cd4904ca01dc8dc4a6394c64f4c9d853d9818207a2145c4b10f821f0c39f87f9051609bc9a453d3a72a4f26150829f12d54f060f98916a763298c9ca8a91054a24ba531c00707de298a9d5c6b70bd6183440187fb0f921e8c3ae84b9037606e41ea933b05fd01ae3e285d100d5298e003939514c615f44a193a585562b8a531d395000e15f45319397865638ba9b3c6b70b9e4d9a9cac845257e001a9c8c47f15594d9e258912b8f8a1f0c3ff87f90c1a1a04895534587e611ba991c07704c94c5e2e88b9aa61f2e6c4f58b24a5e711bc0eb84348e27194c389818ea533174c78c4f419e82203238bc7690e2d0d4631583509ccb1ffc3fc85cf1cc941c6195832d136d211642283ef000d35368388d4ca52f1ddc1c751cb83f24c1c2e68681247d21168e58845000e15f4497928f92d60a7c4a1524f92e648d614f8944a40f040c0c951cb908a001c2be91cb23df0aac1508ae2a3972114003857d216545e6246918ca1672a441528a6494db29b41528a9e936326c415289b697cf2a641528a66944710dc4aa484597ce21144c1800707d6288a84cc1ed0202424e849860c9447211447f88450d22288c10290d7066242ca511c32d21322114003857d09a61a4434f809d21660cc486b81cf062a288c8b5c35704c5288e7278507144542ce4bf832d13d6254284cc845125d3d062f592c4908f0c6c198860d0bd623e2422c8470542001c2be89cf108a211c15080070afa3d02840cad505762b727a0c3eb15d9211642382a1000e3d048408845213142062be820525422bc2422c1f5054215f404483492102211457850998afa2f9c51850818afa2f9c5834f41908e0a84003857d21020a847a050818afa1a4410290d70636)) (q (ReplayFast.packedGroup 6 0x28520a4c04302924e82690c16522091cce35386a501b602540ce80930e65052669092a3029134866e38aab0292010c7c984dd0b16138c2c483e91a421a440a4820d06ca0dac808831b00863e4c26e858b09c61624353856f057a177469582cf01e605c46c24d218292010c7c984dd0b16138c2c483e90d2205247cd836720220c6c6908a73024227ac50e8a8903da040415d814b249247f27cdc14900863e4c26e858b09c616241f481490d22404415e91570bd6048418d86b51f3628748a79098a2af0c6c7cd8a7aa2ab07e49834f9380864e847c983ed029144f62418ac0a25714d42b24f9ba2561ad47cd82b3150144ae4f58a169f3707e435a8a149f271a440a4901106363e4c02180070ade3e6c1b583650bb20b44695cd2b207f2b1c5678a8d0ba618ac91f4d2b8d6a408c5338a8914f62b248a7837f057618ac09085eb1a56455a811c1f9239632e45404f9b8d220524808831b1f362b1c51086bb03293e6e35a86910292404418d8f9314ea07e47cd8cb9142d3e6e34881490d6a404418d819494eb287453a8a7a9973048465c4f939a42371a736c21f04460c4a6e3c043274134860a48c4f8d220af2560c1ed22da1f143e1870121c22a5ea03814a942b120c2e7912b22d9243e962862b104320343294583a55a07a21d5c5350acd0af61989010832b07e40809395090240c40df9154829f160c690414980861a442c58821237e4f7c34f82bd25420cfc56081eb039e08147cd86bb121e120408190310f8a1f0c38090e1189e06540b2814f037e4e540a480cd12560c7c81f82c90629053e021858b10420af49508205121e2b047cd8691237e4f7c35d83ab152e40fc93e814e921f2854154890e952f001c021858b10420af495081cf067e1a7c18a86910c461784984800f0c6741e412643ab887a0af602186910b1620848df93df0c661ad415e839906360cc481f8121152d0af602186330d22162c41091bf0d3e3e6c15e8dc7207e0eac2234dc78b1620848df93df03f22ace35a8dc6875704e419883ab06290af602186910b1620848df93df088e010c3198f9b0d6a07e415e8dc7207d0af602186910b1620848df80070d3e04e41988315057a18cc2c5882123962acc98480ef0bbe041c6f4c5d11ded371e0908327197317ac53c4a9b9d3e2a6a606c8030ff61e8c3ae83d51f1a0bfa021c57d00862aa2537c13914de31b24dec011003a027a021c043088226f2560c21125412ae6200913c937b010c1f689bc94ef06b48604a75824217ac0f68a78937b010c53a8dc70b0e1a448df8d19073226ec4e288f513660c6c35a80a7086e26f409385eb0b0e26ec34c856f0ba2183440187fb0f661e8c3ae842b07a64a941f983f5076a08b44df816f08dd29d653b838905624f3c53a8ab912651bc60fb86f0957317a4091832f03ee1af453c4a7794ea29dc9e78a950bd2048c49681f50d6a04f48388a7894ef04f4021857d1a320e6418d91970d6a0e6418d927d14ee2a5e2f58a9703ea29e254bc5eb14f2041c2e881ed0c1a243c3fe83650eaa34e4495482b8ffe20ac2e4927e94ef49f44948a7703ea17a453cc1070ba2424a53ac437008529be2e2831891ab08e402842b38242053e0fc831f27b5010e021800705662a640a784450c22270419488d514f51bc608086f091ab04840fb85850b024fe421e8ab527aa17bc09086990d3e1bf4380875d0f5a1ddc17e842b24e20ae41f98ac90baa171a0a7c2b300862a6460680b3029e27040038ac70d3e4f1c53d843f156a46e419286bd222221f62e8824924fe08b4290c5210ff5053e0a7813d088d21e605982370492444483c80db001a073c8e682c906311f6601c81108b2b17242e344518ff616520a7c2b3158e0acc34f80070b0a16040218a9908a229ec214832f03ee1af42be8567252e17ac090832f03ee1af415887010ffe052c0a78a970c1a009c2118afb0c2716448114451846e1142159c043000e0acc309887910fa11142c08585109626f430889b3063a07fc64187c50f9a1dec3ec882a90fb11144db4879887a184a3ecc5d5100e271a309c2b300862a443098749863a38ba309ca910c264e5c53f46138d3e4f1c4e290711c5d16562e4860c8567010c15986110c261aec2ca87488e9b0c7c5384749a4fa4d3a397c87910fa13b2309c43d0565184611b833904950ace30980430e5e18440fc8c830f8a1ffc30980430e5e0a04159872f13d64e2a397d2ff197118467178a9c8a6345dc02387c5004e1ffc02c861111aa1b9a159c0c30a6204f435d82b314e237a43a49275277e41ec98d4613846e010c003869f0c26485c3f987d905221cbc122911101b51cbe9e7813d20e21cba309c043000e0c6c309872f06361aec3a682370166080c06d886fa22209223a6c1f90e9a048c8bb81011c5e28623a6ce2f15291cbe9e78e2f03f2320c3e287ff0d76493c54a4613846e16042c280070d3e114609c831918da113e11183a50b8a13b21d5c5c518d90ea649c89eb1251010e2c08585000e184c02192a1067e073410283a927f2449c2ea8373222e0a3c12543a9a54208140e692a30d2246fc2c085850b0e001c34c856f0d760ea44dd884b11ea267489385c90baa16e44e39241256a0ed453743a99a3249f49508205039a07ac2c085850b0e001c25c87c321c20ea418f92a103d64f0a1d4d2a30d32) (q (ReplayFast.packedGroup 6 0x5242be8043029a24241558d1913dd053668c8237065a1df2068c043055e03447fe8d191216256c9fa93ea81a3010c15782ad01521a440a688fd21ae081447980d1121a0d9c47d8165281105361d48043055e0ab4054814d032a253a0a6c3a9008615f49ff83a9029a010a1d4c043055e0ab41d48d1911f90ea6021869f1a3208dc19685308153127c2be80430636209c05483a92122265c5988a0f0242492c79443a98152209c18d81490afa010c2678eb11c221adc257857d0b0e0a042b782ab03fa3a7471d87c507521b72267c0a90afa133c4c0483192b204842e7899906d60d9c490921d02024baa417c1210bd64122267c0a9104e0c6c2be84cf13ba20b62f586b7268626ea267c043063615f44f583d5899e0dac0358b328153209c18d8043055e02a448593eb12b502a635d8043055e0ab4413831b0292161c140856f105a23f44a7883112da20d40fc812124ea38ec9499177008e1f143e080270ec220ac3ce805923fa3e341ea86e701be02a2416c6bb00860abc413831b0292053447c85eb06fa161c480831b093e1a642b7882d120620ac3cf87c50f9e12e425881bb03e611c41e988f3076a11341b58793120920b647c85eb0b0e240418d82810ade10a430785d1108d183e40187c9097206ec0dc8c0c829b07e415785871c7627ac3e287ff0ba201ac307895d0b220dac0a648278afa010c68c938d0d3e052468c8237063615f402185311dca1df62be8e1103f21adc2be80430d3e0aac71d87c50ffe29bc9278b648a631adc15682af11fa07e471d87c50eae1ffc298924f12dd14c609c83190ba2041ca0241498afa010c00386910292489c892877d105a209c8088531105e0ab419288ac905f213c19388a48a631a440a4882d104e40443be8007244e4494061857d050214c4021482d800e052491388d32249209e18d81490efa001c9139125018615f41408043104e14c62988e2f118914c635b82ad109e22940fc8e3b0bd6048493a853113ad209e18d9227224a004405986990d4a1a4434f820d2182324c9f2905b0236214c35b934e8efb001c0a492270efa4492412d07904891df611b8011000e41e412441498afa010c003869102921df4892882d104a209c15788ad064e2162413c82f064e209a412c0430afa2092416c8ed055e210a412c825115a27ac42c4825855e20bc4f588268efb088410f829503a2209441490d706361df2414c829107a0aac4614829855a0abc419482591d60abc420477d8efa22ac4f588568efb0abc41689eb104905262be869f1a320524892872f8e5e2314155883e8e5f0ab415788368293088410f822324b101ae0fc86b108fe45b43e187f90f8a1d5c08385d3269209e417a404380861114035404382920fbc3978007008601ac0a4889908822f9a397c14907de001c021806b02922264348869f0efa07e439788290c46175444986b108fe45b43e6877b24e22a42414c06b00860ce44148121142e29c2414c107063607e48bb86bf15211cbe0a485790aee001c414872e913315e42bb833f2542073c34f9127268e226418a89b5254208140e69127067e1754125837304824cd488b49b5a68e13b4832824a913316ec2f084ed003e4c2244bc6b108fe054240dc12d066e1c4e0af8583a3ca0932165c6710ad501ae165844300d50b2e0a489b50b062b1c021806b000e15dc2bc88870e26206c5108a9d1132225c165871b1c5d206e34f8a9d0d7e07fc24090310f863b04870831b0e3634848db82c91519160e50f8aa68597080435386a50d3e04b419b8315226e04d4165810d1036160a50fc9b51c2626d442e4a1794be0a9449449bf9a5609324ddc1fd097126d60a492bf00d526c62458ab8933b42cc4974937820e2212447c5df10db1374271858890d704040f6888f071d20a62bc85770086001c414886d054a21aa436c5790aee010c003882922a20a94436489394da24ea447c7770ef21c043888a9680d701ac1f58148910b04842f5909290bb38bc548414982922aa2035c06b02920fbc554485ba136111a3d5c6b1020244f217dc5c9199901ae021806b0e26010c17d877c8b2b0fcc2ca477d936223d2389ca6b153918be2e78bfe875320ac7c642fb80862f9c74f8a90832b1adc442406b80d60dac1b28195207e27120cac69100d6081486b831b06ca0dac0a480430ade06545628a6713822b242bd837f06623ba20cac19511ea271c4da81fd08fe18ac2e8923a832b1adc18d8331204501ae348806b21ae07ac0ca8939138a2b1c5108481020612cc17d87c306ce4384567862f03250656348806b21ae073c0a480070d3e0654562888f1126270450e915102060ea2212c4850e250ea619685d102263bdc1d48446832b1a4403590d7039e073435b8149000e1a642b78195138623d44ce857b021212042e8903122b626ec3e2816724821eac4df83b5268a10920cac1130d6e1a7c083832d088e065450f885d10b645442e88ef7075316e421a406b86620c6c0358939138a2b1c5108a7f03fa04042408121126d01ae198831b008601ac49a8a671382287453d81f5014a0dfc0808a75024219fc356814b15921bf4371816506ce2a22035c31b0d6e01ac4ce8a1703f232e2035c6b706360ea44d9806b20610ea618d877d075128563568a149a5744448f291c68293010c9d081490d2246fc4dc4a1583e6) (ReplayFast.packedGroup 6 0xaec3ac87530e221d743b391fd069e06e4136818a88a3010c05482570692001c1d4857d22560fb44d49371021214c21a4c257015215f40218349141e28244d58909073207bc044831b1a322774228836713ca05942e881091a721c340c544518afa0d2412b8043121226ac0448a0f1422173c003912b1356010c08985dd0212392488885308693095c0548043000e0abc48588f3120e346435a839911f20d241b388fb063617440848d390eb6211a1a4c57d225624342a8890b121a173c47981130bba042478c425788a2095c1a443a9a222430212bc4510152095c1d483ed244e02cc348820521ae0c6c1b2836b0ade23a45da8b491a321abc3158b2f246e1ccc5d543a9800e15f41b5912b06ca010c157899b12ce34642a8895b0576177408385d3200a48f478c425784ae0fb43c942578d221e4c808831b08a2010c0548a571a322cbc41884510f2602a452b8101000e15f4895820d0166010c00390c1075244442b6825690630d9c4138b488f27010c15784510152001c4c989230732346418d895b0f260d9c4b3882782ca201615d86ff820204840f6814b1c461bfc13b875505d91e4e49181010afa44ac4cd85511336044c2ee929888a302a42288793100a0fb405484510f262014348857d0ade081486b831b06ca0dac68c85d1020e10dc9218827106207d44b28999131218ac35692369063052c44286ff0d5a1d5469c8b4c904f25645998b2903ea1ab496a48058afa161c5d084a5100a346459648058d22081486b831b024248ca3c9c79307da02a42be845117211e4e228857d0086001c1968d19020e044c1d5809d164204843be8793124207d49744793865a07b4974477d84f209dc72346578afa2e42298c1130bba3aec13c8f1889d704842f586b503da040484985c914c51146021857d0b02001c22880b3041a13ac1b5836522564304888856d0a6113ae228820d016602a42be85810086001c27590c1222215b41d5865706ce14c667581070a61195e003857d07560fb48798007218244442c0935f0d6a161c02186990ade0ea4116828f0a62040452c8a3914a2173c1be85eb251a12943af87610ff21f3c32b862908e21e4c52944eb8d220af4228c57d008634649ff82af0152161c003856f08a20dac1b2912b09d60abc3be85eb055e17744c286b50aa2173c6dd860d0ff64b144b0477d8d6a25744a685510b9e18ac32888130ffe49fc51144eb86d61ad44c38957132a12942f5855120a111462be80431a324ffc05484510afa346402193ff09d617ac35a82af0b02161c34c856f0efa209c1b389150ba2041c4028d38904f246c25281210bd60df435a8373124a173c30687fb0ffa1d7438f87f9251a0bf43149285045a0ae448e847102de0d8c3c9807f078d1df60f681210bd61ad453c44eb8d6a010c157891303da04042e892d51445114635a8043055e255c48f81ed020204842f5814b110a1bf42e7875d132a0bf41b382bb12c5100604d8d4c875321bc8604257851e14c20a4c327065e2c5a068c03b211502a612b80a90afa27ea054c2570afa03440548b7303f20ca46ca40a981a2095c0548149000e12bc2be84011eaa0d140ca8d3e81a3034412b83498afa2e5a068c0a90292095c1a483670d6e16048608ceb276608b44eb8d1901a10d2635b869120220c6c10680b309d613a42be86a70d4a43040418d1906924e4c049819d0e664a7c0f4822d047204ec4eb80f307522ca212bc45104ae27f236ec6bb0565095e02182ad04ae11445ac42578152083422880b30afa16040218007218244442b683ab04ae0dac1b38ceb135a14c672584cf84f209ac765425781521a44808814908a2313c8608083041a0c6c0fc86bb016613ac27483491646048426783650e66095c11691a7254a0be415d8b44899f010c0358a5c869307e41a4930e88a3010c156853113ce14c426786bb015205242be8581000e1a44808831b218244441d5845106d60d9c67593b3045a27642f586dd13424aec17dc7630eba1f243fd84b10c1a11c417d46dd8d7627a2228d0c101061a44808831b0d76276436e85eb21821a441069011063602cc27584e90d4e1a64352869f0efa1ccc0ce825703d208b411c811b02760bfc07a80f30eba11442e3477da4ee4d9c4d746dd8bd61aec0c281f324ee45b43e287c30ec243840c881bf15860bfa298c043055a133c29886dc829b4e540df814c8dbb0d142cac195161d0346348836b03f238ec3e190e120220c6c06845318152133c348901101660834860831b0d76052427584e90d4e1a942988093033a0254399929f03d208b411c89d7004203cc1d48b1c8a631a44808831b03f238ec3e190e10d7627ac068c0d1146d133e0548149000e100634f8878875307e471d87c50ffe1a6434f8bdf0b2a49fa0a6c10322b503460fc810122ee06fc0c58083218102a62be80430d2202a4068814d2122435c68c820514b6265c0448a0f166204840fe9091093e4ffc0808349028e2c320a6c0d1015205242be858700861a64348856f0d6e05341d4890913ba280c15585eb13de435c0e68205135602244dd924119661f141da8a070f6211bc1f98401159a28121d4c14d01a202a42be80430752065475843a983f2053435b80d1015215f4021869121ae08141d4892107ab25641938101106222121d4c57d27fe06541ea414d81a2)))) (q (q (ReplayFast.packedGroup 6 0x26fa17dc5eb0d2246fc17d8b5115864a9217dc6b705f5061e142818700d5195e29f93b086931454125428580d602a402182a30d2246fc5ab427f8bd2243a054c06b07de15f402180a904fe0aac4a1427f8afa061e34891bf15c502a634891bf0e0d01ae021806b0152061c4e782a313f5051e08489a880d70d240c3806b028e0dac0218285053e2d5a0a3c18700860a1414f83490152195c0a38b73139a29040a68b6c828f195c03581870692051c021869120220af413f831b06ce296c59888271695195e054806b0d22051c003818707561a641f484bb111e19e2035c18700860a1414f834916ae1a440a390110636061c1a480430eb2195c5d8806b176d1d661f681468e7b03c40874733a4e6090237fc0390de6027a142c34901522bbc0c3c3ef028f051c0218187054223fa0c3c0a9139e051e0a380a9030e0a1402186ff0152051c0c3828501522bc20c3c7070086061c399894112961cf44a283eb18291cf619791ca8e674e9402141478152010c0a38733274a1ccc05489428e67010c0a393c88e0f4f24021453189ea4ee20c3c18712920aac574418785420a7c4bb4147869202a4021869f06d6061c6e7857b0a62351c3838a3112922bdc0448101246212940a390f1039e0d9c570837b02ca062c38486e30246048457c8ad92136429c21a4147929215ec57b84a506d628c4080831b06622b64090814706ce2b82383c18700861bfe15089828a6302a41a4818707d6373a0c3c28506d6061c054836700860d241cc83eb063628bc19881ed02023c743b1875f0e221da429882a112ca2564128816505760d3a298cadf128e0594044818a850b061c1f5828487ab010c0038732850b061c1cc833100860f54150831b069202a44cc89590bd60a1466e8a2f0ff60d943ae8f1c87ab02a40c3834907d62bba142c10103da1ab42e78884830f061c1f7827e830f09fc2bd8657008614c415080a9030e261c25280ad06d6010c150891f03da0dfc196810106ce1c344b1825102ca0a14198895702420aec0e5876d069d0a1602180071d9220548f28e4e830f09fc32b836b008614c4150828512320cb4150818712a10a162bc857706d6010c15080070d221a7c19890d7039a073c18a844f12320cb435b869902022b04238847708d625f213fc65706d6010c29882a1069202a434883d520220c6c1b3827f14aa2d1c15e825102ca2cb415d86e925360d3a13fc69120220c6c1b58c4f0dfd061e0fc86b7105e1f148b684710e7a04842f5849f06fe04043ad814b0b921bf4666875d0a924a343748283050a0b84383818704fd1bfe35b81f91972053451d43d595fa1adc1b5892103da1a4434f832d02022b04238847707aa263419890d7039a073c1b38119214e0c5232bc6ff0a62195c1f787588eb704040f6860d2126200c3fe81bf0e221d540c5827705e91d6602182a112fd1bfe32b83491721195e32b8531069202a437f83ef0d6e07e402182a10d221d643ad831b066201ac65c895c8eb7435c10283728eb30a841b28925065a01aa37fc6b7093e0dfc34886ff20220c6c3ac8365057a2e642b78b210d6e07e424f85eb105e1f3c3158b3e8eb3404418d82bd27251bfe02182a106fe1a442b7892113320cb4102836521ae2594198862b1e3a4ef44ac453181522bb4298836b015228a432bc32d029915b6755826f1d7114c605483490a620fbc5774531865a02a42b68531128a2c0456a81f50d5a173449b45318d6e14c22b6c0a90d2215b419890d7040a28cc8e58a2c8adb061408181130bba0cc46f4414d8d6e0532275c26f1cd50d2602180a91bda15b4054834900860a8c348901106d60c6c1b384eb14622b8415e8165100a2b62275c56d01520d24021858b000e1a4432b83ab057a1ad41b3869120220c6c1b582a309d6289451385eb02420aec8fe875f0eba1da43fd90cb0c1a28ac2e48489199913ae348901106360a8c2758ad28caf15b405483490d220af4808831b06d6010c1518657145a27ac51246578d220af41b390110636010c1518f5715ba2b5484081650dfd15b6054804305462bc432b8043054602a42b646578152010c1518af3000e010c2c5912b0aa202a402180070bba173c32b83650e1a1cce7d4826b04da3d9c8888ea88e1b14fc13146578226041c78c456d855a2b8a298c1f9239632e456d43498086095e15782a3128502a6021857d0152095c298834913de282415583ed121114c629883ed069202a432b45318692095c054857d0086424422880430afa14c415581f70d7210dc1d489888a6315f45ab445196da0aac4c843a9824617a41a5c32d14f10d261a480430152095c15683ed16a90d260218d8104af15f412b89fb06920dac2ee800706960ea42be912b04ae16040218451142629dc2a885d30a611146021834906d60d2c1b282570152161c2b783ed08a114c67b3826b04ee355c75444518d6a28049b88a0d13c6129468c85510c5611444ed434b8692095c05480070a621a4410290d706360d941b5857d0b0e1a642b7885910ae283c5018a091422279489284a50d5a18ac68c89dd0bd60d2c91b8a0713622812298c34906ca0dac12b8587008615bc157890b1202243447d8d190d6a12942a885cf0c5623e4228cf410ca10d261a48451008602a412b869120220c6c1b383ed141626a44f18d190ba204240b289db1a72) (ReplayFast.packedGroup 6 0x39ba56ec00f17e12b6e82b824095872b0c17582e11dc52b561af925495873abc1718f3c94cf299c14b4ab98b7e0b4254bc4d50c0523c62e985d111e129e62e085bd0d5129de2098f4894eb105c7ad4a6fa5a6421c5f14a6da6561574535c0b7053129a67518e9708223a82533c0b704cd297678082df1ff516de356862b23b627c432945b58b6e16d435448ab83f61ae4455839294b707bc044819094b314242f04a578c760d8a52ac62908f2193a1c8c1fb05560e42529c0ad22fd245635f89148be717cc2f884ec8df307ec37c80d494a30ac44904a41824617a435c83930eee1c043d887ff1af24a7420d860c9477462c4904a398d7626ea202c6c10cf1017e33b81b480bb1014237400180be000402e483189a6138c4184a339f7e3f0c3268fc494632c6431c8c790cf105ce086810b070e45a40f4817323a520c631b883092cf259c8148efc945f07ec1c84a2d88f20fd48224a2b894a0dfc2ba92cb0511289e096815e944b16e42034997932e0aac565496792ce40d2511ca9d1ffa2dca4dfc9bf1f9a3fc42118eda9443107c7e54a1f89a24c3250bc4790b9a3dda509cfcd1fca106476d4a118d6647549384a0f8a6e1592506c6990d1a169a48ac1ff1229202640480aa941701242c884f114d1281e07991f28fd70a8c3f5482388e6208a4aecd4d12b926662818998906f1adc41b48a583ea2292415c6b510551ba619386e8940b15d48e14a038a7e4c524f4c4fd1a2d279631c91788fe718043f944038a7a4d7a099c1330805278e252922492bb3c6c4ae8e6304e239fa4ebc9d704fa09d478f49d79cce09cc72849cd8a7a0f0a4adcf6312b63a923dec7bd0f05259e82384191e2d245e4b38917229126fe4df8ee1083a3b4a4dfc421083e3f4a4dac0b301b5244e35d8912936331b4223495d9e3609cc73147f792ba09d413e8de08b3b46943fb859c935f44fc99549ad883a104471349a989fe3d924d0ceef1dee105c778499989f613d47b1499189ee13f42819032931b3fdc2118ede93132624211841920292626807841b2011261e4c38dd51bae105c6ef4987930e108c20c8e26930f387c20d8e1692fb09cc763496792ce45224bacedb1da6104476c49678836108c7e54963801e30224b0ce051bc609cc6f8407180e2027a4aecdc304e637024adc2711f4d255e6e48de51bd525561478186929b20040158e58911f088c44749498092011c7b5494784fa42ba43cc5c510f125160198dd4876714041d949439a9a010a49bcf7f04e63cba484cf3104e63e02397c9090e5d249619789f8910b040c0f687cf864e2212397c7cf0e5d248e78484171df5248635e83928caf17a432b491d8a06085248dce7d0c0e3a022cec6bd0b39245e86a8ed8922b46a4867481f8d76207a489cd8b0965243e0ff86bf2355243635c86050bd6301c64c43b384e20eca485cb3d04a22bb2484c7cf03ee07c44d449059c2a033474849038d6e4ed45ff49018a7a0f5c1e1476f86f617ac19082bb0faa1d943b788fba3fa06fc1a948f98b9a11fc91d48ed886e2d4211ad0a718d9012e02582348cfb121433e48378d7220da475c0a7014a2bd2474c24d06120922462cb751ba62bec704470790da1c1c2ef48c38b9e1ab40fd832b100e22ae642927e914b07dc0f689168ff71fec66e489986422c6a449c1fd1c75223e41a802090371a9c352881b22e2090243ecda30fb121e607d840c90df122433c485790ae4ff44bb485786564992427c1ed02024062423c5e912a9210e86b81cf062d21062338182907b1a6434f92f2906f1ab45b848358d4e1a940798c2c871f1af41c748338d720e3a17cc12105f120c62ef8678905f3d9c416ceb905c63d0a415c6b70d722db2414c2e11dd5209e287928a9037013c1424805865a28523e7c1ff0f9d1ff65b68b5f16591f3e0f981f913451e7e18a82848f27073c820470789a21c1a3adc28504911d663aa87748e5f27b40f68a3e8de3048c378470789a6162232bc5eb164d183e27d93b8850b1a9c34c86a50d220a12228c53d078d0f562dd911287a701c403781e886b31a9c352828f0522386a17dc6a70d4a1c3499190a0853f002c00680c0837703dc1ac82ce830f14fc13240a980f607a2035c06b0886010c054869100d646fc0c38c150d3e4f1c0dd82ab055a265c4ac8325055a38bc22841bb800e010c054869100d646fc0c38829182a1cbc892869f278e161c140829f055e3ff44b6894f12e60c842f5837d094a1adc15786990ade0bec415879f0f8a1f3c6418b13037607cc23883d3122e0ed4226918d12e10bee19085eb0d6e15bc3078b6a853f010c054869100d646fc0c38c150d3e4f1c5b98b6d1d6225d4190882c830f01ac2218186850b44e412041878152010c0c382ad1722061c03582850166001c8dc91111bdd0a160c38043055a0a7c0548aee830f01ac1048007103601ac34891bf16b201ac14280b3000e46e48888691237e061c58a806b087e1c1a0c3c06b030e1a448df8b0f00d61a448df832127a62d6a142c0070152061c895828500d61a448df80430cae2b9c5748aeb0b9e15441f283d510da176a0c3c06b0d2246fc5ac806b0d2246fc0038187016646e4888843f05f62c54383c3210d2201ac8df80a916da1ad443e8b6285f701ac0c3843f0d2246fc587806b016646e400380a90b02159c88882fb0636)) (q (ReplayFast.packedGroup 6 0x1aec0b3810112a5387636386771d89236e1d28121024622a64548c6d11b5386e46487a91be331b4453470f907237841f5888311a2022424481ef08e20abc46588c702ce029c38744b18d6e12c2087c839117a37c40874e1389ae0074272801106ca06b4133856520f225744414e11840a4a526f8cdd7040a0dac95084e909ae176400e84e500220e9404d856b1196235c469888308f217348268a6904f63fc2087c8bd003a004404c810e99770e8c1d293328df715c440f410f8df637c437d8d19070e13a400f84d7003a139426f80110ace15ac2be86cf257e41e4169810f06ce099c8c181d103ce4a8488786610d52180c2148b751ba6382452e92d30a1e13d465d4df191a237be3678ec48df7346437d84e9003e135c008888311ae218c15786c7011241e416991bf1ce2393416f810f1c711bee6f08883118e218c15780a70ae21bea6f5c48508fe21926f4cea31c5a03347f8448b8916375a1fcc12507f210aa06ac1fd01aa379637b87c7147137862c383a3017e0f7a6ebc1772459375605f908890430cd42fb8315039e436a3dbc4d109ba1cb2229c62908a61ab42e687b7104117062e084069b9f08049374dc78666435a6ddc20127ed36c62428a488cd71aa422f8da88cbf19ac32f86a89b5b083486d4da994f210326d1c661143d3676544875d14f5254e0f9847712a5366624181f3233d2b0e330856884d3150c1af826894bb2b0c52e4d958a6a14dc3544d8b82420c9c9404d8187a64f6244bc5d3112d35be34790d69ad34494276853b053126ae08381091355358e29a853b23452b6656a83970d5127764ee831f15b126662dc840c932326444cc8f4f09e23d326b0c5d50bae13b26acc1d105312b6618e89ee94470c7c56c49979446265c7fe93cc93bb27741948b169aaf00c41d34d118a7634426a9c1df0535351e01a83a69a7f02d405783c69a5713d4288933e9a2f47dc04f4d11a75a098c03b829a99ff02cc14d4ce78a7633aa3f6c6c31d89166632787ed0b31335602185a68e9718043a54cd19f6a0b7c7704cc799a24aa252eca5d1ea11ce639c91fa99733fdc74082751f1532ce1058a2697ab40745ea8e90993f009439b44598a8211641e44c9995ce46041e24c9380f20f641e2445b88b6066c2494c89879a496a642c237053531de83f8af898cb12048ae4c4f846a426a625c4d309c61782616c455258d308e40485b4982b12ac8f64c0f822626fa606c5050acd3026283824c980f421408a811702aa45ca3d4c37d02421c2a213d16d084e1ea43e14c05814e4b025fbc2e31e752fc661b8bbf19512f9e3308a0c97bf134426e85e097ab09d47cb40a984c201dc054459f855215cc35d859f1471268635d91e7147126264c489a0979b174c98b48b990f231b2429c8bd11720082428c85310a200825dcc32b065227f2545c3f525392a0e0fb9204948307dc5204a7d93ce0c7c5874a71980a2fda52fc4e709b215aa52ec225158629724ebc4fb09ea13fc82749a989ea26a2396d1510b4d14ae4eb8f9d1e9e09c474a42d78e5a08ca160c385070e0aec52f425997aa339c53882a707060e1c5dc826309c60e14130801905ae344412c8d6923b2303c13d912d1aa60e7c29582bf042e1a9c34a8d630b4e144463b84f114fa2a2c16087e094e30e0467382591ad22ee48ec8c0f04f60e14538838315060e1c13184e304c2006416b8bcc97ab339c12c8d6917724764607827b070e29925dcc2591ad2339c1c18385070e331c5ef826f14c2297c5dc923d17992ee61c2838714be0e0c5308c4b17722f3615d8d1097730e0c1c292d71a6a356420d8d6e84b3339c6558cc704b209ac02f8c8884b3339c15f8bd5008e32ac5ef8cc7179a35bc02f8c8900522ee412c837080bf0e0c0e981db07024d441b7836d25c2017a5dcc383070a48f45dc4bdf857e0a0c663490783ee07ec4834bcb8a5e156a10ac215193e02346b08bcb083236c49ac8d988e6f033450542159ac2140c39b82149797108c20b939f18c91fee90888008e6f1cdc5e58da90ff62f2e66a826b19fd1fee6d882eb18ca33fc13b8c2300e600e45e547379b5a09e467f47218d660cac40387771cca1dd20a8c6b102a113262648eed082e3b9a264c42308323ffa12cc0650e421324263873704b11c8611387fb0e42132c8418258975713dc97d91e319b51fee70e82268ebb0c8415d85eb0c561d743fd48fb8d9e169a3aec75d0ece23ea5d0c4832565294651c90d114a11ee623c88108f5f1ee43d74b73820e07e40a54b6d870e16143544b6b83e646725a3c489023105fe0bf8b4696cb19cc2b54b4d894a127c5bd46678cce17725a5cd9f083235aa5a4c43d0bb919f6242921b0cf914ce1d185050a652d1e0bd8020968b077c21a4b338946127c5c14b3183024702320c63d0c8213b2596c43f02251bce00686f29653128424f8b88964f4a2c6744b1b8076025a001c4a50942000a299c53909d90efe0188d9d161901b625284a100da14cc1df4b1389b6159a1dcc0ef0229000e3c686d70f2e1dfc1dc8003074d2c3625284a116190ebe36b83ae875b129425183ac961b019c1dc4b018dae4b4a57ec049075d1ca639492fa82d3420c034825b02d21b5257cc52d07792bde64191ff08592bbe2ea85d7029d2ba62f2869f05fe08b414d4ae780fe4ca2570c5f50c450ade15b827704d6) (q (ReplayFast.packedGroup 6 0x7600e848b10c5007604c88b1003e007409e8011030a044422981f911a61adc2db83a3074a2cc4249810309023c2477d8447082e31b43e788a688a716dc467442b8ba20cac45540578056218200ec5b711a6007c00b801d0022233c411885108e610fc46484bd0bd2015c41c81fd096a1f143d8848b0856218c0df845280af015c245c09911620da42454057802e004400f801d10a2030c469843f119217a425e85b7119e208c23986b7074a0e8c04c88b11662218c2498d752072409c71287c50092015c3ff84ff09ea18222dbc437097a122c04c88b10b6e0da443145b78976208c23d8185003e005c00e8011074a110c428811102063c22245c8d7091611e4411448b90be13a426b85d911a617343848853091616dc40983cf0d5a12941d28653101a37c438f4853897636ba409c4bb20751c2646985cd0d5a1c242db84a501320e8c1d288b3160222a459888e10c52194c409880d0ffe27ac66e857511420cac08747098e12214c42fc6291045214e469870908fe12c435b88f1247121262f5832119b91c2647884af09d2135c2ec809911a60e8c1d288b51662239423984b10f8a1ffc4298321065622bc0c88c6d11be0d941fa8495208916de46985b71d46233c46b8709104702641d183a511622cc4465470991a611fc25887c30ff21adc6f044bd897a417233ec417207111762f5845c8b6f173446b44bd81320e8c1d28b311161122e1d184bb207912162f583250c19114ea0488d28133234c24284e909ae219c2ec83a508a6026424588cb0b9a19f463688c9097628b204cc09910c5114e242862b0132219c1a388d309d2007c25e88651bd61734229819105aa217c4258848897b233c25e8dd7090a234c1d288cb1046232463685b6897b121443388d307460e944678491263a1a5c3848c6d1cca12f2384c3a3074a219c248931d11a6121446784530322007c33e8709088d19f646984850b6f1d7445344bd803e005c00e8011074a31b421a88a7025e214422ec32722a9114e31581ff11f102660c284e909ae219c2ec88d3003e00441d2845d01321264242862b11962a2c50b8453022210ec464448590ce235a04cc867013218ac46b445d890a235a04cccbb07460e9422e80990d2e12ec233445d87460e9434684bd08cd026665d886706f6234c1d183a5013248b423784710d3211746b788d7118e1ab42e684a50b6e194c12787f92346227c2ba8e1b0fa631b4732445d82ca219c469801f002e007400888d710721ab42e681ef0cfa110c4284099830a13a426b88670bb2234c00e80111a42026422e88d7107212142e68de888bb0e940eb843503b612a4238845d0d5215bc70dc86711a6235c46486ad0b9a09fe251827e9a430fb465dc8671cc618944338a8b91a6233c0f988f911ad21c62e88e4a90cf21c41d28b1910ce218a36cc6d900b5219e4388cbb08e2219c46988cf0d6e07cc81887c321c23482468c49f074a44bc70d4871919618c474e837b11a60fac250801f002e007400888d110e2110c21b87b310a22a2c4644ea387c2231a74fc4330c0521c635a83a510e21f446f8c5e90bd637c44644e9d9196234c274801f09ae00441d288cf08e63a740c8836b0926177c08b8ef29d3b11cc46983a51046232463688a7064a3b02737c3f5159939962f588a69cc70e8c1d2846f2642119a72cd08719b5394636391be9c9f0c6c86b4e4b83fe0cac4814d6f874635ba6bac6b71ae938ee36390109c3b393c70e4e279efa3cb41398fc2934307f44d049eb87460e9438f92c50c5227aa70ecf7d1e5a09c47394e1381663212454c3a50bd217ac4544bff845a294a429c6b7074a18345ff85eb10a53786314865290932e8491d81f91091371e796891d1f6d35be05a83de96030de41bf810f114127ae4708b31116526f600f8017003a004442849539e8e3e5c1388e9091df077435443ff894612841ff48e38a1e331a46cc4f52552482c5f148bd96021dfa445c4fb100121c62b98571113e3784463486989f609d42ab909d100121869db805a8097144c0254853915e31b446f4191803e005c00e801110a5043e0c8810f10e222f242fc86110d21d7442f4871937a4302433c4891975064608788bd040613a426b801d09ca0dac0c883652542099c2ed91992346384c03589be832306cc860410f917a043c0c8887110ce12ec6f083f090cf135c2be83eb1116219495f88490b2e219c95092bd03a219dc998918291171b3c26b84e506d6461a438c191117a21c4087488785aa212a441c20b1b8d21c64388d1906d6217a438c4d7002241e468c885f10e2135c00e84e503660d94133856b12b91c3e10292a0832322f4087870f0321212e1058333025a35bc18a4709866604b484b41919106064436784d709ca461a0c8c8390112061400e8011012e11c46f084d709ca159468c8191055e39fc2a888d6832302240c283a3074a236447788ad0322238c598837283230df405384a503de059c0c8870921c21b8c3e181211886216436888e68e1f22f40878185003a004404b870f1c3a135c00e84e5002241e41b382670ace2572387c70f11160c6c36384e909ae139426f93f91a320cfc8df8871110e27ac425488b830a387400e8011012e1c3c36384e909ae007427284df00220e8c1d290d7039a082c1b386770cc611bc133907912ba225444593f91096) (ReplayFast.packedGroup 6 0x4dfc1b481b5139a2cf467393552332285c576844b04a2333a24ec379094e12b45bd84ab1706079c24e840f0eee1de43b092fd03962bb4053897f22ca08b49528839163d103e25386a110662e4c1a184bc8117129c2548091171212b45bd8aa709562e0c24e8123011629241b5836916aa2cf40fb83290c6205b42078aed020e129c2548b8902da18c40fb837909562e0c09186a5093a35e46c885a10df9022e25584a701222e0c09184a9171204040b3808b13160ca43b78b54812302444834717866248f2207c37b015a1c5c8e84091881e0fd42548a2d012227dc18d81d509520ca48788474812328b4207836b01222a2e5dc8b59065a279a048c3f50d4a024495e4a2d94a20dac2548e2f0f7711cc5a9409188e24dfc33987bb035a02423ddc4ab095228b2207c13d07ea162c0558c55081e13dc29187dd0dd61e1466c8bd90052349402d80470f75103e238890726da0244970840f095612a49ae9379144a2fc2048c1d503ba06d404880ff011511d65a9847516b52026116880894d70b846434a51894e12a4523ca51171211e45ca43f587ea241a207cc9b082232321fac40f148e0fd4254847317162a945668b5287eb129c5c88b55094e2a9c15684a9171212ac5c1935d07e9291e2538a47081e03fc1b5856921e606b40458c2e948f291c25384a906d6446a523c6bb148d294623f8473171d291e207869303aa435c18d84a906d62e0407f8a3b02b627da51dc123256127de8f489f68edf1a4c0ea8e4e881f11c40ee81d5081e06d44834477894e12a423b8b95171211f4524447788ee293c23a8a46889b4d2c638440f8b5628ec23884a714a24de4545840f21e6349c57782df26f63292207c471147629445459359094e12a488d847f171e12b45bf857108ee293c35d93790d2612ac24e89cd2222135420780ab15ba2bbc5358591089a243c5ad8365057a4a8c5a18b250ede2e6a577cd2705c636f2566c2ad121d11de23b8483171d2a2e34d869326b219e2535c4a9095a43ac253911b19ea16440554a51882a107c6ae4a3b895212ac4ab92e1145b27ac9aa939d082a285e6d282eb193527ae4e68c75186e0b8462349cd977e32d2483c4a9120e26f62408473148d26a627184d50acd255e3398568928735749bc8d14920f129c9b58a48905b17bc5664829905a0bac41448f995562d641568b9691e30e043678a7891df396496948e7a1862cc2472c08920e923863778cae91ab1b6c68f82f711a91c8e09187228e971d2c1a244e79c9a39c41708e8089b31364273856691bf07f406948dd820238e246dc77911af1f2451c48d58a4a325402d48d39dc23b3c1708eac91a304840918526919f173c72548cb8a0a4e62464c2ad0b39151645481b480ff01fc2a282648b431d9c2d040bd817a0082463c1fd22bd22d65e983b091671a4c348822d057e07a482c812d10b247dc120478f8d3e1a443114529820e0ca40918e210715149e3c7804a898f14a426385268b6f41f499d44d789ae16da008c0111ad122c60088d608f6f00443db48af802248ba320c0110c811cb6008872c82ff00440bf48ad802243a2454c01123e917ce00885f282e700440b948a780222bba447c011111d053e008814e9147004466548a180224ab244fc01123a5225600890cc91130044892486b802245ba433c01122a1219600890f690c7004485e485f8022437a098c011026121660089072826f004409b402180220082276c01109d9215685c8b0284ef09dc83748538aba32644e68a6a90a30a3c4a1427784ee09e4754484d97ee3caa41fc1db11dd20ee15f8c228de307fc52840bb817623521acc6b90de10bee1ac82fa907315f464245038a0626a2199c333196505ee0ff890680bb05ec02e482580e62b523fec011096a45a20a4c1490ff9208e18f8e228de30cbc37842fb8a7e0bea40dc32910d5204e1968e82902316e498545158a2a206a3fbc1f124c11ebe1918b5e8e1313ec2a946538e7e202a274c031195d139635884b889bf295c1b643918d660e42166c0830599135e3d78810896b087410f824889173b7c79c82df1f65114e2a4895c874b43843ba838a838f1ae437c41c58c2a186c35441bf899644a20c8c5a30b4a16d2087c50309ea3cda04cc1f303e207bc4b9401f88de11a431c849a803b07dc51d8d788023007422289bd0022007c0fc8c830f9a1aec04c81c5037e071c468409983f2122c9e1401f81320e94087819100222284151801e874b004424586bd1c5e07dc46d81070e45064600e844109d2135c27284df27f2007425a844500221aec2458889109a048c9a74017867e091a008c653003a11142208453002e137c4098241003a111422084d70022007c3848191067e209200fc011003e0454245801d074a1fda409c011003e0454245801d074a043c38487f790aa245c083861f1da1194e00e844109d2135c27284df0fee0fbc409865310760aac9fc46538ca6204e00e8453002e137c087819104820cfc12547f7803a111422088e710b21fdc41f8813021e228c15088949027114c45684b511ba049c24586bf269d1fde00e848b254638bc0c8470989162452229c01d0672114a329c48b1c5d18ce84b84668bb308ac12645b78bde39ba1fac3f519f512f63648622896b10f400e448b8636114e26b80110c650e8e3fb895682230a9452940998882)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x180a609d32f052d301e03b80c097f71a5435385a697ef00ac27a8ab697e315ac31a84ec97df17cc3114bdd82aa05640f445b58bf216d42b54bd98a32217a5e9d1b520f12efe6fa89f71f392b666e48ea51cbe3a544fbcad9054627da3ccc79905560abc5ab4adb80fa4caa2c2c58515b52e863c792bc971f141c6c74b8b8d86169c003806b10ce17543c749dd93ba27bc15682af063e253a4f7c9ef055a3b924f7c8fd055e27ba5c0c22d057e113418785f909d92dfe8f7928e96db10c400f849296cb08b415f81e90262129a5afc00722212d0e2838a78967b407480b84211de92c964f382ad13f52c0e34b868d0c452c062198517062204ec222860295df11dc86284908f331e644c04adb8d3e1a44003806b0a6a44ac458862295b327dc1579372939b04ec0f442cb8a0a0b2a32cc5610d86064432c89cc959b143c50b4ab98be60d5253ccd630acd29ae6f68f3e94a312a42764a2d8482129c0ba9272944b352426d807304c209241988241001643ba50bc4f5267d27de0238511005613d47188523054233124f5c379048127361bc84ec931f22a40f4498b81de0082465c60506362a2c1908a27161d2136465884c91e7041c08488f29287217c33c492385ca0ba479d490986422c52483cf3b20da3fda478c92d12520c9449c48cd9caa49e479a48cb85d63342457c27904de3c8a44ac9091fb9222e79a8f8504e63fba0dbc52d036d219600c88ae9067113416947f78fee20cc74c82711f4120ce139827d1cd1203e2a083ca88c7118c41f48098c8211b23fbce531ea609d4790476f86460cbc59140dd840602cc06e80da8ed707448e2474f8d923b12391c3310495103e101840e8dfb082405981e88d530d5c853404f809e01340f445c581f6171463946a5803204520cbc19703d11a8635086a51e1a107477c46a58822104c78046a192463c4a34dc5f70e9d1a4e3158ba08cd703641fe4017802e23c20c8c0170321071600b81c48cbf005c55c4631802e36022fcc0171b2917be00b866a8b7f005c6d445b5802e197a2d5c01715b1168600b8c068aab005c99240a9802e02a2298c01716d912b600b8d8882e7005c0b943d3802e0f4a255c01714f112a600b85b4894f005c56d449d802e484a23bc0172169113600b85be8897005c935440f802e49ba1fec01711290fee00b927a87eb005c82d43a5802e203a1bcc01722710d5600b8864862f005c8644153802e054a10ac0170d5107a600b81e883c707c41d287f681bb005c04a809310b208041c380b303d2373c454823901b905b61978914815735242699110811b13742ef4017802e330c1aa80ab095612a40468d2d26aa452a046c017198616ac055841b0846250a00bc08d002e085461481e3186e0d540b6841b1951078e0f182eb0b55078e1aa81e322950c0613e891c837314140dc41e387e64d649ae816c811b023425484ab0156343c9aa8d3b06aa352c20b8d3283ab0fec3bf40ab83aa02ac04682e306aa352a055c1d501fe0ae400b821503c6075400b8215187602ac17182b917de090c65f8d0d060244446198d71019a011c298430198aa13bc2838aef1ae2164429187dd0f0a222a0eac1d50b55078e61d89ea83ab005c10a9385011a330c0ea8a6b1a95075600b8c290429023618080ab011a2f7418083550d420c6c349862303c608b418b8cc303aa435c8a089de86ab005c635821486030c041aa93590b560b9464d841919190d561aa8ca905d230da1aac2e505ce31d2180c01726de08520f3c2731795077618f8b14837314ec339856482db12a425589eb26aa285c62f416786f2029c1c881fb1889049e0fb8722812311fc4c7408b854e167200bc4a7095202445c48aa708e212ac256801703ba4d540f38167197a4dec115808b001a29241e2812702d9059e25484ab03ba4d5400b84a701222e2455384ad037243ac2aa816704f20ff42258cf483cf005c238869b0d26079a0eec01708e21a6c34981dd03cf19e452841dd895212ac5128471120e022c00b84a7095202445c48aa703ba06e60dc81e7271230e4652827518f5079e2aa827d02cd077623889070116129c2548091171212b4875816703ba112c68e81ad05be317a0eecd1b035a0b7c62c41b9985e2fec60f82730896304a0b6cc1b0896307a093c1890899022e0ea81dd197a4dec0da4017812211c40458505037205b49bf81e7002e138c5b24017894e049c00b8b1e83cf1a6c0ee836926620d8a093c1e30d42202418c4017894e2cf42548b8909562e0c2f7812721960aec3b587610ce6443c180836f045a005a0dcc08b0b76232a0b6c08b0ce611da0b3cc970896326a045ca51094e02441fa81d501160c6c0b390f116a9059e18d84a70d420cac25e8b928117129c04884a91712059c04589f9154e0fd40f3816d037212741b5836916aa2cf420786310ee61d9c8d8835515da093c8c1449d894e02442558b8302da049c58f808b13f20fd42b0855f119a079c0f186a1257e20e419b85f9026a08fc1b6831520be13b20b6c4a7012212a45c4849d02cf059c0b68a4906d22cf224ec091094e022c4fc83f503ce16843528b55093a07ec0f8897f149246e40d685aa8d4b4afc1fa45a18122129c04589f907ea168495f8b548b4303fc04884a7011627e423883f5095212b49a68b89154e12ac0ea81dd093a07ec0f8897f1492) (ReplayFast.packedGroup 6 0x32a664c817d02920a3c61980d114f234640b78c9b237e1b1c1b98a9706ae3a44652ce8705b6392264dd3ff18361df264cc17d02920a341c3803d0226082c24e4c33a18200ec68b4a7982920cfc035817d048633fc19e816f14f209ec0688113183620ee619883b1bba27dc77f4b259ef240dc4fb8e3294f3052419e817d04860cfc0358cff02de03440898c1b10c9223e26d888e90cb30cc7228dbf13ee38fa42cc0cd00011cde7069007201a402c74480270e6d20ee722827b1e29184601d8c6087fb0c841958a78855b12d483c84d3000e21941334229896a18442d5806b1aa60c620a4c79902fa02cc592822906da05248dc820900760ff2114c369267a083e41d911082932c940be80b3096a0e1c1b6825f06be216401e803b0452036c10782ad049608b411d8237051e2ae40a442ad82fa02cc061816f04860a6c035860514120ab2619ce3704f63b0a42cc17d02de41e4284800719fe090c11b8c330226030c42c8605055921664ef88589867001c68b4b25896a0dd406e80b306ea080c1b7825d02fa12d41c3933d00762d7c67f823900420fec0be837501664cf49bd81b3035a2d7c67f82430d42261c4c481431649304e20c84231d412e3e1fd913491f3261c4c48143118a09ec77f8f0b082e3c62462ce3f1c92105c721476f8cde08520a4cb2511f20c9c0a48b0f032a2d52193c76f064d0ab61568b250206231413d88e39bba3c5478288e31dfd231671f8dbf1c82275c9ee4859855a2c94081877d9c7a09ec77a4327864e2c3a2decf7904f6398225fc1ab097e084a156ca3d055a292a2c2c4ab0c0505be0b7817d0a0e12d483c800d0b7a15a433685ff0b0a356486b45ff84860cfc03582968b7b2e3c1b393ac8adb3a241368f8e8acb159401a8423209638b481d8de915f5159670c902d20423a4c01280cd15f50a567c8826d1d1505be0be856d26a2141c25a838702de1614125823720f2003c14a829903b207442de81b50cee15941b78a0f09c60b4c96445bd86da0dd4336883314ad0a56283932e82df05f42b68b4326a2141c121816f0b7a18441a189ef0ad2198433b8673020e1a84861932f052a0d8c0e892d88b7b141c0358c128b5717fc2fd84ec8adb4b840be43fd896a0e1c12e835d10b207a20bec24d118a0cfc1fe817d0ada16ac1b585dd152e09da2d5c17d0ada231419e83fd1836044c3be456d849208ec462833d067e01ac1cb8d1907fa05f440a91f70ada06741b2836b036616ac54b85dd099e46041c3806b0cbe12d464c821507e210dc30185bd186532662ee850b152e133c32083f1086e1704619ca5d083e3dda2d5c395070e0a342d58ceb03d2138c74f456d87fa0272267c4cf0ad9282636084b50c2e14c445845418a820852462c3fd0f31171e25485de82930ab4717814887fb092411c8237047609341c385c72546430403591f7234616ac1fe820d016612d41c38365115a33ac447c4e30c050ff612482390b8e43041c3820d254601ac8d1824d23ee16ac19e8397046e08ec116817d07f920ee2698cea87fb01ac8d180b3070e0ff441d8603086607a41ae8ceb09a6177a1fec06b23ee027c011838712c620cc05991a307fa2b54061850b10a233ac271860308522312428c4b5070e097c1ae84ed03d2305409d45c7849205f45048851049a01ac25a8007111216041478699047208ec05980d90b8e298c1b7837525920254049888e94c722c453145c781b20d0c34c869f047202cc25a83871866067404a809303d2223c01080f50c3e171a619c581047208dc11d84b5070e0dd41b689631162333421e8493027606040f4477d8efa38d413d8eb8941302cc50491b9267a468c1248237047609340be84b5070e0dd41b683450c76097c611850b1571308e30b861d042928268d18825049208dc12680b3096a0e1c50480dd18660db2504d1a3104a0e1c6114149941205245d84c97884610848174c8d870e307a58bcc15162d321e301821498f7344414b4c5f8a7613b258bc387051a311c9d681e91603006409d4a79929e0abc58b428b9076443a0bec24d05160cfc0358397160229e41248239046e08ec1c390a902fa02fc62f85690cc208544d4860298eb08541b1844d0c05317e21b83f0952f174c2e8899b055e2eda0bec33f067a0e541c382990a7605f462381e90276006454b826682fb14ec1ca8397070e317c01f8c7500f605f40f486610866085263ac4b5070e099c09b8c4482fb0e540be825d036a0dca62fc39522fa16841b28ac3801a4eb254bc3670b562a5c6c7428b9602092411b824d18be0e1c30c86210bf22b0c145821498e3112c0d181991399317e03583450886317a635c35d06d9317e62a8c59817e0fc262ac38705321554623c35d00f64eb2622c35d03d130de219813a960329e405990c1271e358c1248237049a0e1c2b38569000e19846174a79849a29e419f806b160240042b44c1b91e60abc4d54b01a6ca468a53cc249046e08ec1268387160229e461b91810ace15a4271866d07e217e421b8c1a987319843368214986f0a3c61b4b01849208e411b824d070e13540038b01186e46042b486610cda0fc410a84430c320d1261bd1f7046e0e1c41293ad051a30ce1ae8c2f8aaa308e1a28c1f8c32188410a4b01a3ee0e1c05991a3104a4eb41ae856901b20da433681e912c62c0410a4c1b8c32)) (q (ReplayFast.packedGroup 6 0x5bc2be8091230623ec856822d0d9e074495090f10516090c2638bcd056d131e068857d012205bc856822d2306074495090f104864afc8cc93d7102a02741b588fb0d9e0a2c135c4c70e6e09ac3be8f9908423e7a3bec41f08463e9239bc7371e9610847a84737883e108c7b044c7979a24c2048c0d10122131c76286c306dd09e639b8421083e40dc13c8f508e6f22bc321cc972099131e04880d102de42b411b823b2306013405b857d096a0e1c1b7836d0d86157c33b867310d6197c0be84ab0b7a09341a2889f098d184620f86a08bff1a842118f768b7b07440ec937c812303440b790ad0476460c0ec857d096a0e1c04886c314ae3b14226886a812303440b7918303b20244762868d06c615f495e90ad046e013405b84b506ea430c2de889f0ed6090c6a681b30bba133c759826b04f2325c7d445bd81a205bc856823723060764762868d06c6430c0688ec50d9a1a3c2be92bd02de460c0ef84c9886a111a0eec1dd13d9024604880d102de460c856804d016e12d41ba889f0ed60d0c1218237047607642be838707d610fc264835b0b4a31d2264c5dd2592191431f84070922131e52e8eb30d420b7c2644091812203440b790ad046e08ec8c181d9096a141c239836320f2003c9b182d2812303440b790ad0476460c0ec857d096a0e1c126809108e60d8c60f906088e714dc236c63f09d90246126831b01a215f41f5816f215a08dc8cc838709de135428283450c0a1b2421e8619183e2bbc862835b080e02446e98a5d1c122dd401591330453041c3504091902a0adc2e9809105562d6a048c229012226521fecc150bfa13b21aec90916dd097e2718266845325ac760897e841f07e444b416f81a215f40b7820f11f6141c1148367158641e2114c57d045223ea107c0d102de083c12f86c31d8a141c29d8281096a15f41c38661042a17cc2d586730cee311c9a883ef07c61844536846d20f2003c011813d087e10244c386a112ce0d74121898910ae03341748a6886bb11cc2888ebe84bf1b0c76285070a7612d42be83870cc208542f985ab20f20d14005800d001e092c9d6823b051a0da442884c507de084a12ec47916d1083e1ba80d102de097c10784b506de09741fe8ec506ba0804953889f01ba1a3c9e38611036a131c886856d10ae0aac4658b58898f090c2ee8bcd098d15b63be93a908461cda239c987223a3afa12fc57d096a0e1c95e86c90a0e14ec2f9821506be0dba107c16f01a215f410782292579083e1b7825f06ae05bc06883eb041e092c116823707de112c1558b0f13ce2d647428b548897260c47f896b0f5e25421fec16f0453141c998420f84860d14834822903be141c18c868f1d8905be1268249047208dc11d822d01a215f42c58387041e4afc47d86cf067e0e54623828b07fa2f9c412835f15aa05bc998865f001a00642779107022a06d422b905308962dd452e80cd18262312225cb751ba62adc70443fd988e0e1c14681e90d9e15f425a821507fa0d9c58b886a87fb4cc426a8e9e841f0924146824d046e034410783450afa0ff43618c551d890ff6124828d049a08dc068820f068a0e1c1b7835d0aa9083e11d857d070e4af429d817d06de0d7c60f417d8afa12d41c3856115710246239809082df19841af837281a305f40b780d10c8620ec1078d190bfe1c3c102836b049601ac11c829903b20ff422581b5221a01ac14c876b0b79112e0358299016e12d465e889f152e4ffc5ea43fd80d60a6405b803b26f644440d68c2b27fe2a5c14acf9704de4072107c17d01a2190c41d816f096a083c90b824b047608e41fe829505321a64003878f1112112c2dd92f8852b219414a876b13de2774083877c852b02dc25a803d197a06c444f87fd13ba03c42b690630529219605b81d100764dec88881b3035a30ac4f789dd020e2cf41378ec887fb01ac14c81d903a202dc43283fd197a44340da48658076026a41dc0b323462d7c99e479990ca09ec41d464381a205bc0be84b50c8634642ff824b04761e6495081cd03a20a64003878f1112112c88b83728f331e64035829903b2074405b90d716361a34363837306c6238c3b588ef807a44ea471d35b19351e668d186912021190e0be80d102de0e1c1b683750c76083c90b824b0476112c8d1829903b202dc1b190c31636190c1fe86c1106603bc3b588f913dd190e88b91b504550ff64cb83fd27dd112e25a806b0b020ab6458878e841f05f4068824327661e620bcc60711dd052632184ec825305e41b18645080d03460be814901a21c3c1b2836b0896083c1028d1902de4304156824b051a04a2225c50917764e9c83c4129870e112c2de813d02be04a41678a9711c609ec81b8e3313ae03344a648e3994a4ea22ded3ff152e4ea2225c03d033207a40aa844b02290ab60a4817d01a20d9410790c10e1e0dac0b78243055a00341338bbb152e131e2de828f04f62c94827428f9d2e3a9c4fb8dca81a329e4125828f02fa052453c8d1902de0e1c61980d1098e32f42849079001a2b540e28c9b237e1b1c2ee44c782fa05241478c3302de131c13d8c99161618141a08c1b11c52c2e13d817d01a229e40a48d1902de326c8df86c706e62a5c1ab93a9200a0b6c78c44c782fa05241478c3301a205bc65486050682306c0898e491c8a391c6df8e3f09f216440158b0b098d) (q (ReplayFast.packedGroup 6 0x9be19f8b7e84d701c400b8075096a024411486c90f6e169c34c857704d609241268851048109ae005801304ca1002114c09100ea01c400b806b11f62dfa0c1c013160104de0ce83d30c62002c04d401780e209bc3678381096a024409b86730cc215842af869b00d608542d5872300e209bc3678075096a04dc2af85610ce61a6c035838106ce198410a85ab01220dac33b83e3257e0e54114824920f2002c006800f053e30dc99581e90306119c00b886b0bfa44d2114c55f0ac21b3c1c082150b560de4432886b0482005c00980152656210209bc07104de1b3c04893130b4608a412690d70496125c28381cd040a4cc409b8372845301c413786cf0702168c048839506620a5410a833f07d64c4c1f192bf00ea09ac97093510a0e41e412184330ad6002c0078023053e138c61b860303d210a42179321051605d414782a10452133a147c9670d42442475f856515f627dc2109024851701d435091091d7e159447980cd08420a3a135c26f067e0cc41ca807107d6168c98986cf257e0e040488249045a129c120828b188e002c00a8115264209aa14ad3130a6e15ac2838249094e0d849f3910684f70d7c1314279895644d2137c09100ea2dfa136c15d02b606d212bd3f1055648d20e9c897106503460e981e501b501d61f780718122131c0388075040a0d941b5856901a2436c12b827910aa0cc472d85cf21ae0ccc471868f0e6e0cb414a83d5197a0c5488690f884af131c03a836501a20dac2b480710702081404887930152353419990db06620e64627844681a3131c03a836b06ca024406884eb04f21c3c42a875d04ae25941508ade84af0abc151893e81a3131c03a836b0ad201c41c0820501220d943c980a91a9a08749c792a304da03441258815114606d47aa910d0ad90346263807506d615a40388381040a02441b2879301523534068824304ae09ec1378dc31cce27dc72e426d898e4a8c03a836b0ad201c41c0820501220d943c980a91a9a0874068938f0546164412b824b102a228c0da84cf221a15b447b8a2284af131c03a836b0ad201c41c0820501220d943c980a91a9a090c263807506d615a403880d115b209b45df8f6880eb024403a92870122095a03ac075098e184c36382bc8c27131c03a8dad01220cc472d83990c2623bc5cc8b911496232c40289fa91df15a41b980710f26131c03a8331057a1a3c18a83571b5a03441cc80910546164447748f7865a15b2477caf315e22bb40828a2891c70984131800d09a641e2275c93d09d501d60488075250e024403a825684f32c1415782a3129501d603884c70122238c80886c706e64044346820d01b64e3c1c08075049609e425348e38122131c95188cb098e024419e83ed11de0a8c47189ce91df2e444fd85971641238e569859715d9232e57882a3172d0cce199884b23ca13546764815a3ca066426884a68e6f274415782a311ed1c8e1258379092d1a6e19f8bee8c270ccc477884a89d725641508ad6892f093412585071a8110ce254911284f3113426884dd17a60d8a068c0d109d63a92068c26d04f63e9a03ac20d01b602c49c7838104920934120844d072e25746d1837880e3131c1c0807100ea0cc472d839900764dec068809d013608140d683d30666054e09c8446826f0e0486b81cf02de0854187836281a31b2c34d407580e2131c1c08091041a01d410e803b22224f9415e872309a61a343638d4901a2024c098883a81a34f9404f837307a6281c1b14075898e396c038c279007601c49288091098e0e0404e8add01360814387801300ea01bc888806b09a2129c125833d07be03441f8407184f2131c09b86c72022090c8888007237e4b841b5937b00760e04038927312c61bfc41d813b08661dbc24b4137898e083413c803b043a0e0404893e507da0f9406b883b22224a8c26884d309aa001c25390bb04960e5c0a98365012606cc09b8603042a441c5c78468899f274c4e489d50eba272a0a9c4c704f200ec9f283810122444426884a704960cf42b4937b24e6258c0a987370276125e21484310d4226ac8848ebf12ce0a8c7c689f70c2509e626383810122125c124824d144a0e541cb833d102a232c1208379099e198432e8278899f131c24b809104920934512833f067a20541c083951196090450f84d109ba176c13cc4cf27ae09e2465c00b24a2013a399c4a90bbe134430144978122092426392a300d6093419e839707021ccc24b836706d64bd493986ff099e090428b83790ede197413c44978492035c1f6824d067a0e5c10f92a3041a0e0424b8373012602540ce81e9026e111a24bc09100d60e041b28a2d0dfe134426d84dd0a2e176c6a490c5092e09aa399c7330ad1231610181b4915f08b415f86610cda4f944324897861e0c1c125486586f2129a2dec6770b791cce11682bf043e0244330866d06f2214412087330016004c0588203033a2d92428c22d057e0c2c19c806b04291dbe331876e889b4c440e8844c9077036406b81e88efb0ad420344c7812229aa226d32309b6129a164c55f0d86158433082b78b5608520b7c69706b60c5207ec36f05924b22068c211086e2732048c4b5070e03442be816f230642b40ec81d103be08ec04892bf11f61b3c8788243098e0adc435836b002e113408980fd007e1ff239bc373092e19148de42b781a2) (ReplayFast.packedGroup 6 0x45409880ef06312c5e14a86b10d762eda2c4c589042902f605c80bc935f26bc9a645fd880e44d42fe82b480bb0174167419b834a066c0f446a5801a1a922c4c3790b111eee3dd8b5494ef18e42e045018a06140427b90348a331a6428c4a7594ea2c5c53b486d859e197c16880f307b621b2592c4ab1d6929de53b8f5094eb3d8453a8f4a9637412c8168417208526b64d68e170826387a584c9f916122c7a234c17708d1097612e8b70962f10742088f5c94d7101c4368a6a96271a5c34f86a307f903de07b82d29617425c98e4b058c22426a485c89f226d155e4858556936726cc18f832d14fd2c06555832d13712bee5488915154d135e5398aa3150a135c5524af391322dda56fc01308a12b660038e7295af25fc0448a4891cb07f4472499390d636c45ca497392e60cac4c9407780ee2f72569ca99158e0c9453d435d86ba0c741958b2e95872aac4978aa308562a4247bc8f716b1095e9918256895b03bc256499d800e267255ec42f0bdd2ade54f891515912a5e5ad891517292a560038a94936726cc19089c4952b3b7c76382751c711ca63948be28b6f16dc6dc4a7980f20f22485d09d074d0946128890f121509465718251166d29c631d836c94db2e1c8cd8abe924b2d544928b928fbf135483c41bf874e06fc50b405183b20142394c7290fbd29ae255840694c7033474446cd8d9a298a534d12113b1298e362856894af0fac2b44a418ae2278a518d31b275e1cc24f9c4fb27f525361f7809c8b5716ac189492193e62d5a465c573103d0e4e490839310562ec245cc9031529217e0848107134905fe0bf846e8d43069c0ce81e881231a7c04846119172111a079c0f31195146628c885e8bff17fc35084210c21225e2a083c288c7118c44b45479dba28c47fa40f781ee03cc2a382d091a7234c4a64a3185c63ec2516c541079128ae7688fc505c63eaa512c35712b9288e003891c943f1dfc66c49dd8d82188a4c4cefd13ba262250cc5bb0bc127de43684a88a8314f42a049ef93de26fa3dfc4510f7d27be22a8916932f265c01a80311c7127b661c8a1e92471ad40fa83a891a7248c75682e71dc11b2e2eb8354866b1b2c2fb83349043208446949dd9dfa415420f904a93b71b045f742b7870a0ada3dfc7bf0429275602191a288b3114422c821484d3085467f826893a72aac4dc8a9102da2a9a4e8c07f12b927367e289cb9da2108c7db49c99f6e3b4420c8fbc937b222414d49979cea00b47694989a06a1084816428b8a0a1994145484389a22c4a19ac3351085241e1f78b4284ef09dc483488b800e222a44ac007112919ae06b866a82cf12940b34011896a00420b9c20102e5261e00390c682fb157c0be444d851a11320f3c4fd03cd121635c848492cf001c66a4805800e459a2e1c5c310090a5635a82948dfb0e1c37e463d8d6e40c205dc12b0175017631e805c92cb15842af8961896a13b21bcc22d06f11666357859885af085c16b47fb80561fea434c52f10d105a610c81688e7309d439c4959891a28c24a6ced11e5a0bac7e24043800e010a4a5c0c103d124fe7978fd104fa39d249ec0071d5a3b7c13e8e38926f3b4c79782df1f5924c67e98f2f05d63b4a484c8370d622dda47cc3151cda04c240cc03d1031184620a861120551d2647788f716461d245ac48f786560c8458748ef97260cac5aa4401880227f20eec1dd06520c744ed48cb81ee07a2456cb590b9e2d6a305c6ad0b9e182a2ffcf770bfe4584350489787f616fa435c47f0902293a42ad071138a0ca454e48518ac21b0c435885f18291ede9a387b710a2092a3dbd3470d862fec95c87b717420e944584851845a0afc36185610abe19645f743fd87fa0852426c6c90f6d21064f28abc906b07fc390482181fe213240ac835059d20161ad82d08f3301f41e2478f812602540104737a7222a9a038c17700e1103e1ba840f06dd1cae22b84908e4707c41c9469b922a2b1a038c1db107e05d4038438d8d720e32323caa7121e2a4226fc4df06e918fe5b58a1886f30afc1bc452983ee14a2318ca7106e1184e32285648bfb006499540ad815a28aa2c9c2d325f111ee4de8b8908f629222b6c32f14810b1607482c48a3317f428c4565a26a11ba138c2711f150b867978fd305c23eb22a3c38303d113ae288872b1a3d133e139827d1cd5119e0038466898f395c13a8f24892f001c6008d0704fa31fa233c4671fa111b60038960872b32ac1ca4467800e24da219c0071c4d10064ff89e10eba27621cac007198249b460043619efe39d413a8fd086bf13d42788fd08667001c65c4327800e3df47e182751ce50c5e970824c855f00d475642ab864e4c02151c5ab236d01ee03d85928543495c834429f840a43c214ac6b70d5a2eca0a4c3630c7e0522147c155002d0a2e2fc856684f73c9c41d426f999a0d52135c31708d9024634b809084af31140544229812622b207ec54304f502462a385aa80eb19147af40718bf2191a035c6c30b4d005e1e9809e800f03f400b80710d86169c035800700ea12d42bc857711623334531857b17160c6c5fd8091087a11149eb93d104d641e419f83390486002c007829f04ae12fc09d87991c5e07a40cf8d5081fb01c400b8075096a024413582290d92169c003826f10ce15dc34c878f0b7641e4125800b001a0a14132882101f9)))) (q (q (ReplayFast.packedGroup 6 0x4e3c068803f02be0934125803d23ca262c26884a71096137a01fc20901b64e3c068815b066e0cf407c803e8cfb0b3c1688459801e1f7a07cc0b501660fbc1ba836d09be211c20585ff016a02bc249866f166234fc4478458807f0cf419b820901b602cc058938f01a200fc124867d0482145428b808d06ea0db43b780f90bfd20a641490051ece0b7c78c47338e660852239caab105611ca423c509108d289e4eb84f109f240d250ec07d078d26be11682bf144e450c253495b94e219e246cc86b154d119623283c8811b134404648a1944e450c07b84de8c87190c78848478cd2304a419d20307951d660d986a1081e1a5434e8678898313043694737843a228233ed38f1142088411184de899f092410f88a082bb328c4d4815c898f256c26384cf12b5000687f80008c7f121458e45e38bd6211a2e0c759071516167008fef1f9a39ec4348f848abf25ac8ae897e88e711cc54c8cd3143911ce8ae863e821f043c79784f71f9d0f6e5558aa71372165c53942938bfa26ba145c24317cd09c60218c85008109b611b922a82bb210c301828a8267010c0208387042901c6038867304d901c613681330d820d0c19c8071087a1864220827102ba26fc9a88113049208b415f8661187206640d18865009e0a4c638415d867e01040ae863b24a509c633b826c82bb010c6468040826709b4038867702660cf419b843f02ba056c13883db049208b415f866d0cc20de4410881503760d5c622855487b7141c02f847284e3010c02085ff070e09c4124823b0cda161461c4271870e141c83c800f0cda09e2099c07104da19dc09983e1086e131413893510d4a044c124836b033208b41a282bf1762252a138c9a90cc217f42ff413384da198433684470abe092411682bf02661a94089836b0332068c1a28bb10c0204e41ed894a8267157c124844704da09c45f3833106ce04cc41042718abe092411682bf088e09b433b804304e1157e038805f26a2141c223826d0cee0eac1384501885e17fa239c84313520eac3018c3887fb367456342b7a5aa4b4a138c5ff085e30e2136c56900e301c413686190b4609c4124822d057e30e2138c5a300be30e2136c0710c32187c21e84b50d9211041a1833f067218142d1826d0a0e092411682bf042a09c456e90a5056d09c62838249045a0afc10a8da106360ff475a85e308e6001c35293d115aa2a5c2738a750ba609c2239c50727a21cdc33e43fd842a0ade1b78aef218a17042ff426da6260cfc239836e80e3168c03886c30ac2157c25a83eb10661404124826d20f20adc00783fd087e19cc9a8805f04f217fa280c83300e21b0c1f583e3045a0afc32c8501087e056c2ff8661095617f2280c22d057e15842af84b50a0120ce33b80708e5730cc41943fd888e0ff41a24611996a26e2280c447162630e2136c6970d322f62038c5a507c623646d08a570b4609b40ad9351088e092411682bf22fa1a941a28601176201c40d1894a84db168c52b88d91b424c4c2c5925d0c22092411682bf0a020cdc21f860302ba1cac2ff8b8f04f2076456e826d06e91cae577836e8a03092411682bf088e0d14830842918da180410a872b0a0226247048a6f16e918466d085a314ae23649898507048615ac62f90790a6e003c30883370b25184611a83451952184265acaab14e63a1455348d99b4232d492e858b179a381c7e98fdf11b23fd265ac3eb0662001c19e845c996710742088fea995f141c1d5445d93722a9c5568a7308ba2aaa64dcc9b1fe1014601f90f9036a01442a24ca980ea0c1c8624ca587360e7480f49a39ada268a63ac5f90b110f6e10a83db03d117ce35283c68a6322c42f98530980f0de41204bab888a1772582cb05088d2c6e3e0873f02212c5e7078fbe937b3f9420b8ff0927f0a34603467d94ea26b458d8bab204219f481d48e5800e24fa32cc55f0cb1213600388e48a7f12d44de40f9881603e224bc4af162d0e561ca8496889b076422644e189c22132148c53f0521262e111898a98bf088462f4b81870631d20e9c68f03a522ce10f88b28e671a3c3994b6d83ae2db245ac39d1169196610f865896cb087c5b2461384462e02094c1810c2503e607c8128992f00ac50b49c7992e271a5d9cbb309aa3ad264dcedb05c63eba57ac57115e932660448e72992f2b3c54085971591315654893bb155131464db891513810a461489322989f0cdc5134b138d1e2c4a623c1fd278126b64d6910a893b00f424e4c45894e0a4c63a4c378b8606ec4324bd5a48a06d25d9d35702ee2f52281c47f084d140628085031ea213cc7a642d780ce0b5a239c38308e6307a11ac345176608d4223435b860e0d6c10a4c3387060b3a1fec38107f91b4e1cb86d291cf239c1684611868a18443a5481598a2197c1498814826730f409982ce985711fc6f44c1ba71e129a28cc22d1d090ff628c83fc8eb70cc43ad4c158d6e1832510c91721862082209cfcb1fa6104c7e64a13a3022b9c6ea487d9426105451047d9805600d46e640ed86063142075c7d910fa03ac076883a982727dc2ef4bef86160d125f3d06110412f5675a935709ba20225dfcf3b123a3f4a4a5c04f0612252a5d9c33706721d2e3a58446976308dc1244b99845a0afa5bfc2490672129a5b5c7fd05312d7e79a891d1f99228645091b8968701e49954b3d8d4a) (ReplayFast.packedGroup 6 0xfbc21e8b2504f6100c19982510826105c7c140f78516080c1ad89b5018e4a8c18d83ef0c421864220879301ee09ec2018a970ba60cca1b1c0592262336a145c001007e044a093c6bd024d09865398aab155a1d7454240c786b600041f7826110864d44145820d0662031a145c03f068a0004130935107de15a4330866d17620a2c124426186b6000401f81130d4a323c10189b507da0984121803d20f2262c99e84d3264600fc089836306620dac11a845c86c700fc3a54261807e0fb41ad8249045a0984198836312ba1842130c50b0492087c000803f0226080c0cc835b0f260fb44da86a507de0d14830830b047e0eac1b4826112ba0fbc201c27b0c8d0eae1b786d301ee05221b1c03f068a113485f426f936a09ba048c09106310d6e00081e1807e2fd207bc0fd05f60852063d0c104dd000606383ef0002092407b85690cda19840f0828b86160f9463a41e1818e0fbc42189a9215207849c788c50002092407b835b094e004c00a820d24ce31cc26f41e181ee031c1f78001007e03642b4824903c20cc419c830b1872010c14541e186b6002c45740f781ee430400080c707de2ec4854803f0ad219841a28363137d03de00080c707de2ec405980d903c226a407b83ab06c620821d5c0b307de15a406c89a901ee00fc1a2836719ce468c021882086b70a14120851713d909be60d824882771a6c54e40f5973615445cb40f3954a11e455640c781ea0cc410680010492030c07990532182036c226895d018e0e5c61b40c7818e2082079c0f506620834000824901860e5c0798c3706b503ce07a8331041a4a84000824904720fb41cb80d7041a087c01f83ab03761714079872b107609bc201813b16da17fa1d5c0c306b720840038b751042297401580c684df00fc114844681eb0fb407a41e18d3220948d140f586b6036406b80010492087c28581e106721864310843d01ea08e411d826f03661e3c1fd85fe84df00fc1b6837512c609bc09d8493030220ea07ac03f075606740d986a1009e04ec07a85fe87570db493983750c7627aa0f0c001049200fc83081e086b70004124803f06b6418418185c314420d8e0218c1e86b7000482988210186001c06341e18516001c0f08dd30b2220a2063cb751ba638240638a0b105d01ce25d89be802f1644714400180020d6c00b80012222135401d81b31f2a0dcc106833101ae03dc04f807300ea126200bc001002e0d6e88884d50076036406b93e5107617fc00fc431171d005e3318001007606cc8c9911109aa036400b93e512c612ec249801f08621592148c3ef008633fc13dc00715224b0c554426986620f6a104ca911d822a9a016c025005a37420ebc4f909e23fd2000d38f07de000446290a9271e00044628203136a075c1b583650e1e0cc447184bb041208d65e68332841300fc22e41d7a71e0004462933d04061e4c12184bb03ae0dbc10483390c321884248812b1662115c86290c305f60d8a104c36f097600fc1f7834509821d2c1ab835b00862f34199864683af4e3c4628793040636144da8243007e0fbc1b4848d0cde198c0eb8c1f087a010c535891683af12ec11a412b8a8234fa000c24307de0004951843d06da0dd431d8c1f195e010c01f80c3122e102c42f85471da637441af8949277100061f6803f07de111c00090a90ad219b428386610756140410a400187da00fc00083310256303c00383da82574304106879309360d9c054803f02560f6a000c3ed007e090c3a58345046a0c1c1ab81d7007e030c6078989000e07842c88643228e17447ac8f791c663ea4141800083c300fc1f789c3158a2a6c56541d786ea00fc3b7804313a604ae42f8a9481bb3314292403f807e04ac06e81ad01a104ae06e803f0256020c04a820901ba07840f28381007e075c3ac420984560dc20ebc08325c20dc2095c0d101bb111406e803f268e0934451803d021608240eb812b0f1d082601f810b021a09ec0ebc737099d03761f683e5087e055c0ad803f096a0374104938f1876231206ec03f01ba0cdc19e81d7041302549f2883a83af00fc10483ef267a4e3c46281d7081e0dbc24886450522219413442918c8a02bc01f807508164c7469f845109b62e02134c0af04ca0a4426d84e30c0609a2207c47106d212345358917000e135a147c4fd128e27a20ebc66f0da5057e1eb807d08ca20fa0aec06715f100fe222803e80ff00e4147403f841201fc125822d057e00fc126803b01ae005c0eb815d2022477c459415d807e01fc126803b0412092c11682bf002e055406b803b013e01cc104911109aa228203fc03f02ae0cdc19e807f0076444426a820901ae03dc00b81db23b2137a03fc44302ae082401f8249045a0afc19e833702b60c6c041843f00fe1bf400b802318d602cc1f791a3008605740b0836d08e6060423d415d841204f41f7815f02ba26a407b882082bf043c236889508ce0124430407f887e09241048157007e08b415f833d066e056c06b927304820a1426e8517011a2e3c207876f0bfd00fe222820901b602cc068803f26460a4426d84d309c6150c0af833700fe10ec2618c8682bf08243c9871280ff082406d803f01664c8c26984e3015e01fc130815b066e11342ef824920f2003c21f8129226a124c2ff403f888600fa07cc9f719c500fe21f820901b602cc05880af0f26)) (q (ReplayFast.packedGroup 6 0xa3e023802b09f64aa4288877f1a564ee402b8cc720f6163c0fa87cf1a3d06de6ef8f01036e3c641478f1685ab0cb402b428f85aa3b820dbc1b71d763b84003891d1e0106de78b8ddf1dc2001c78092e11c92033427a852a80ef019c4f481b70a5a09f403b847d051d14ae9dc80050ff50f2678b8ee1000e377c2c5852b07923aea295c52b25c23922295cddf0b163c5c77080cd1e022fdc78343c987923c1a02ed0c311ce2cc402e4529907a4c741ef86971689142e61f841919ed14062dc801e89ef086c98144e98efe1e1c3c0907b0dda235216ac02b05a9137e1a282431679136e00388cd1cf609f47f744d780462102161c62d05864852267cfad1da60b8c7e944c7a146019c96f44c380020932260cbfd06e1126697088d2891f19d44ee448788862692165c67105963684989853506ee11e628281c508e714dc5f844138a0a283c8958c2319450e2e7da800707163d1448e8ffa80ff056403f43c989ee1ca21d1c5f713b90e2e7058ffb07163a1c97090050746400a1c5cffb00620f247fc90031c160e2c9548eed0f0e050c37688591f690e2e7fd9351071640121f4c8f5063e24a21f3c4fb0aad0f261e48d29000201c21e4cffb200a400c70583a380560e2e16a8fb48617115457342d58b2213c40038c970996155a166c52f0a5a3e8a158ca2d003216fa14ec215038a480c431426787e20e941e340f9a336440a011c3eb0045033e25a800f002a2b742a2409197aa2b7416a408d80822082028c08d0a122942027ca65019e2aa2011c3e107da10dc07c838700a2013c01184c50d8a123c53b867910222f6c0ec847280a303e41f684b5088210dc3628443009e008c262848f163211e41b482cd00a20dac18582671516001c158829d0bfe1724284937b0bbe43e42dd809107150a7614e8b56871707ec1c587770ee61ffc3b383a3115618fa1d1cb41171a432c5914051891e1b140278441096a0b341b480510617008c262848f005d0b3626d84d32406250a017cceb005d014607c836b088210dc362844307da008c262848f04ce001c02882b192f623fc294896a80a3099c0038051172e2e142158b5680a3099c028829d96b2279c4918b5080a31af4028824d0b021a6434f83870981014600384b5049a0d1414e823701460b340284267952224bc55482b1158503e607c822d057e1b1422083ed06d60104133830b174a304a185c48f004626fa133c3ed06d6010407c84430d8a0da4220802301da0d14121830b1042079e11682bf0cba480c2c440f988861b142478441086e013c011836b04960d141c2824901f2043e33c8a770bfd013e1f5866107c2123c21b89a90bfa19cc011848f0bfd00be03d81b48047013c0118539005e00fc1f485f2805f013c0118539098a123c0178b43078e00349a885a109ae0932017c02307ce26a402783d907ce0dac011848f051600bc1c392e70082337c68482dd09ae3382017c04f004614e47b984c517ba07a400f8b190d4a0f22011c04f005e043c1b5802307de275413d402f809e00bc087c369225900be011802f16320dac02786c5091e010c4ce838723020a64087821500f219e430a8832821f460414c8079101d00be362848f005e4b1c88a86350cf100be02180f106d6013c362863912b210bc55e8bfb0265008e07f848f095e19240c28267021e4b1c63c80f10b72112421c843b035a32f42ef811512ba13bc01183a3005e0e9c3de8486821f06b413380ff091e192465e810f12ba06141d181e7005f257473a8fd11efe3cbc5e58065005e4b7a0f3c95d08223ccc73c8f831fd20adc0f343a3830a3f347f78f850932497a15bc7e909d1099e362848f0cf218e431a8127a22a03062098cb31379013e1f684410986056c1b583450182013c47440c1891e130c26b80c10c3e02340938cb703222592093c4c302b61a941b480c10c3e480c133804f086e0fac0d689910b92056c18d80ff06d6049c263852b07461fdc954802b0092143c3bf8a1710c24ee466386d70d6a07d415b40c18986056c64786a506d2123c02784d7096a131436284cf0d3218dc256826700e20dac0cc81e907c24f84060850b012308dc04844cf891e1b1426744d78d8a1a7496e84cf80e219e2261c04f0499112e5818678824f2a8c4dc8a91024e2aa2027c48f043a00f40278bb301e210ec08a404f83321b1424793750d3a131401e85a103be0da465e9351199a12b48f284d11eea06b41b5804f04860c649f0404f83be123c7ba821d098a1b14311831503be092c11684a7009e02cc05b890b08962a2c4d68b1720c6298c2094077805e4bc403b44c1868a2ec42c48248893313a43f48bca88f343ac3cc81b488e72b740da446d80022e64124446586e60a7c1b7444da1864abc923440f95aa1012201c043257a01021d5c22d057e087c365435b8bee4862189c33f0f6d0b460fb85e9065e3272167c5dd0cba1cca145c539181909be1c092a30bba031a12fc2cf05a2006412f425b9cda0c4c2dd84ec84a314bc12d4227844e2d540fb89f8844f07fc59c422196aa0ca44fc40fd842a0c1c32f4077805e089a010c10d0216088401088a900ed03de3c980db016602a2075c98d1fa100061f78001018e03dc19c803f26a203ac1458843040609ba075c1ad01d503de145820306b6031c00081b101ee0da42208405136a03f466686c12546) (q (ReplayFast.packedGroup 6 0x8b4121877708da1d842e486170c3a308c17c86250576284454290c501e505f602f8007045229cc0ca831b0086013c1f7892f052208b411d8319152207ec19085370d921d3c0be89b90a922ab409086b3100e1ddc3ba87610ff20bfc17c85e50d020aec10a8655150a1914079432187d6017c0038aab06322a4402782910476010c25a8aa706422ab43618ec510a221c45514321800e06541148a730bd60fbc4978319152207ec18d930686330a441168229032a001c28583eb067e1842148c2290086013c003829b03a20a4428583eb25420f6a148c3ef032a013c14886c300e23b12148c04f000e0fbc1f58aa7125e2a440fd8195155a0a4455580710e9d0a460038195063608a43d08a728453010c02782370536077c114831905720a5c127819506620a4413080070a5626e454881f706360c8455688070ee61d9c1a8835715090c8614b86c308ee34447624229832a0cc4003833915562a4435c852b137207dc30083a915450656021804f032a0d6c11483eb2412065402784b5008608a43a787b726260c8c2f28007064226e41f7892f03ea2ab45398121154e1ac425c87c50ec20c7c17f432380be11e425e4229800e0c844dc8a7302420654021804f04520f245548a1b254633fc0f68a91045a1af4191838f0eee1d849528aa308724e5455341958642010c0278195079233fc11b8412832b001c027819514e608dc1254195800e2aac19089b907d60654553456185ee0d1229bc34306410ece02f8c1e83e307bc0f8834f93ce00fc4b542ed857605943b1875f0e221d543b4818b1a720bb41d9834e8a570cdc190450b867a0c82209c3ed0825130618e89d884530f2419084c10e1e142c295805f044e080c02780b3096a001c55489b9154e0a445488a730d7608b411c8323136a08a46f98aa28a570fb41e44519865229f2285c70f009e08dc14844c187920fb41e48321009e010c7098413809e001c02189b914e62a9c555851919fd0f26190804f000e098468c839907921c3c1ed43c984c20e640278d190642001c55489b914e62a9c36e8a1a872b017c100898e8643017c08292bf009e15f425a8007049608b411b823b07d61114548871b14e62aac5538321155a2e2c4288aa3254a4a448eb4321800e00fc4978105257e2a440fd83eb0f422a9a082c03f020a09860038c54820b46fc36386d10682013c68c800704c20d945558aa9154e29cc5568a1b020a17ac19090d90b2245343054261a37e1b1c1a0804f1a32001c130404f872a013c13d92bf0d9e001c2098043155a0c4c1b58a1b020223ec02f8aab0ac2044c2e885c70791104e027827b257e001c4dc4395809e09ec95f80071372104c1ca84af04f6013c95f800714360a7c38782688827001c027839512220fbc4974395809e001c4d3404f872a001c0274395807e09ec003839513722aa49518aab0d6a104c36382bd14e617444424413807e4a8c1c3439584f6001c50d836b254600fc00389b9155a2aac580826f0732472c5534387830a044c1c28bcd0bba06da1c2c18510bd0e0e2cb8b0e84f709ec1f7899c87030de4125437186be4ee2171c05f08250b7e21f840a858316e467142bf82b64b32141c5bb0bb6096643392bc84af017c12b413380be000412540dd8afa4d02068ca831af1020e29588a51345017e06880dd19c2017c60084c117fa30fc174937b1a11017e02f80d10106342465e80d101ba33840418d091a6a337c16d8c3e8107096406880dd19c20b7466f92e31a5e142a02fc2590062020c02f80d118fe0e5499687270f0a18c206ec0d1057e017c288825909ea0e141c08bcf008e331c64a805681a31a9c34a805f01a2020c5fe837105064b842d38be9057e096434e83850d460e04099937b018600fc1a2860501ba2f445e082e317d90ade2f58c1481a30a0c34e86950d460e0415b80d102650ade353869507de14da141d209057d079627d8275056e36ca02fc2591a06001c0f2805f197a2474650405f8506020c68182c100be3282160cdb703ca34bc5e241e583ca328463382c11b6e34d416f8d228583079465082eb18cd079614180831a06017e34e83830d4e079434a86a30702017c1b6933d0b4e04ca141cd03000e0afc1c1838717d2309469191d919ae0a0c1608a6089830dc45fe84c1186a0b9c618463f89ea483206ec047005613d428880dc8c6313d46ab44c1898218c231dc6bd0e45147e3038cda8997132c28f462d8092144c9b0436380920d8a158c45512020ac2144c5730511188e6fc8fb71f723f0445e92a88bc312ec0d9846289fb16ec33a85e089ef123443c44638cea126a0edc1db08c50e861d084f680ef13f403b407f97fa01fa095c1e5025518865fe866a8a871b142a1453588fe14d22fec549144d06e6026893e83430e7c652419787de06e204bc039012e06845fe81968b8707fc257872f007e311a2dfcb7f049916261c2894a837f13c40df4393a19e0e4a0e9c69f03a5155e55e827888c707342314229840608a223accf11029097623a825c8a8b22c420245438c7221ba29bc0710b4d14d60fc91dc8a630df435685eb0d1514ae0f681ef03e223f2276cbb1068906e629589070a560e1c0dc84c2847f417c276823f05a514ae0dc853b04ca00349008cab098511f629d8cab04ad0fee360853113b506a6977845509c6324c20681a907f5) (ReplayFast.packedGroup 6 0xc25284a10946127c1e58b9f173a10e49014005800a0eba0f0c4371666129425183e116f105fe84a92ec82f3006c6a78d65075a1e343cb8b0d1aaa1b5c3eb850f02f22c9c6b541798006141429c86310acd03a61d6860b17c903662d980e907fd006e0278c02800705e42fc8003003603646088d5f08424fcc62640d98036000c0bc85f9083a18ec9f98c208037000c00d80d902f230440f08c4c81b300fc0bc85f9083a105c31d8c211b2e027e01c81ad0e79006e00d82e90bf1006e001801b000234c200dc5f901fe18ea001c3170366000c18b81af189a006c2fc803b05d6322a00dc4bb0926126c31c8003062e106c04f8013003605fc04e84a3093e03641358ce90862001c55a409f813e0c5a20dc003062e06bc62685f90352106c6ad4003862e06bc18b84c50bf2105c001842303523172001c5f909fe108c5e18c570006182a262c5f90846314a18bc17918220c5c5f984230bf10c5e0bc83170a6e2fe218bc1790bf20c5c262453782f217e461482e718150c5e0788ad082f30c5c0bc8d6b1a9e35945eb8c9f19d105e630e85370bf213fc18b84a30c86360c5f58179084610746a28c6f185236aa321c4ff077e00c487d877f0dae0eb46b98643083a35ea321c4a1093e115425d8b888c3b00c418b8d7f1b6a2f9487d90ab0c1514de2fc8031082e0c5c6cf90fb0efe1b5c6bb83ad1b350c5e2fc8537062e105c6cd8d770a1e0eb436b9066898b105c60e43178bf20c5c29b84c509fe128c30e80711816309c60b817917791876252849f07da0f943218aae898b17e429b84ff094a127c30e8631083a13141f683e516f513164d484a300e213141f08b2908aa369c6bd8be102f234f2262c3f1168610dc26284a88c63129424f83e307d62dea30ec5f90a6e13fc1df86450c621872322c5f90a6e13fc1df8569083a19dc6c645378bf2128c6b28d4f17ae13cc0bc8d31000201c222bc2ed0a6e445421784570419190e0038c028c63001c67944d7a1560eb218bc4d7062e14e42b38507098618c226bc631062e15a401f864319d2001c26b86ff108a3132321c6310bf20c5c2b4803f094a128424f83ed07ca2abc5cf800713ca108c37f8c408c630c5c0cb86310ad2190c6c39181013a0dac0204643800e027426bc4a1093e135a31dc41d0846318a318c3170ad202740118b2913ca461403880390076234a18bc3170bf20fbc04e93d7035a33f42108c40862f001c30e4197832e01c418b461d894a127c1f583e3155d184601890fa8c1712942518afc876f1294250852d076e1e2450f45f9809e342a2f7c49f16aa128c47645e5a1e6243c49040cf840200fc08580ce8bb701247dc40179c56005c70045c7868a16fe30f800086ab0ab41aa45b5818e38ea2d0c0070aa2244a153c2a70512439c31d4195847606522abc735179515560db86071db90ac663b855880bf017c15841a980be06a2280c05f0a01150602f8eb68987017c261413780be04da028c05f00a10b3e02f82ce853b017c14e42cb80be0b2a133c05f04cd000602f800081fb017c07e40f780be03da010c05f0041007e02f801e893b017c24e453f80be29aa164c05f059114de02f8b248337017c0cd452b80be21b2285c05f0aad12f602f85be895b017c256427980be09e2255c05f145912a602f8b8e894f017c350447980be1efa23bc05f0a8111b602f88968827017c42843db80be1dba0e9c05f03a50f4e02f883a8793017c5ee43ab80be30ba1d2c05f10c90e3e02f8c2286b7017c32c435580be2ae21a9c05f0b69064602f8190838b017c0e2435180be17e2190c05f0bdd0c6602f85a085ff017c2aa40a980be02a217ec05f07a50bb602f84aa8577017c254429180be129a135c05f102d098602f83a48453017c88f421580be0d52106c05f042907a602f81e883ef012402b419594ce14fa0c5c50700e209320a6ce0502863b7a082c69704d5031e198833d067e0dac1b380c713fa27644f082bb134a013c08983850ba23b3c9728ee0818f04141b3836b029a0fb4090837d041a030c19f831b02fa031c5268b41172604040b282bb093e0bb417e868106a61db438881cb0316028c8bd417d83f207b452440c780be0cfc06385c9032a07b40be8b9102021adc3e741958b2e29220bec6b502021f3a0a6c36b067e0cc418d8b23146e05f40a68b1e82fb0dac51b81ed16421ad41d484371639041619f833d06620c6c082817d12a22c8c4ec81f7163e008c04e8195146d07de55f87c50f861c04870836b146e0224427417d86d60cf40be88ff067e0cc408289a5013a0656044833d009e044c1c28e3882fb0cc419e833f020a013c0ca898306d6293404e808902f90656198833d067e04140ca898103ee0dac52541f78112208c0b28367167d065655981f903ea07b44bf8023123105f608988dc820b2aa453989b9155624bc079c1210bd61ad40fa834a809f001c0ca822914e605f45548105137203cc090804f067e0dac5558a1b0bd61ad40f6834a809f001c1148a73020a26e409080f302fa2aa40ca831b0086013c548826103ee0e3c0598cff0eee08b411d82430ec21ebc2368ae907562aaa082c17d020903ce00380f315562ab41148a73032a1d741a28a8505220be61b28a1a85230e1c079c05f000e2ab40be822914e6065418d8043009e0cfc29b8a9104c226e467f81f7100e))))) (q (q (q (ReplayFast.packedGroup 6 0x4205fc08d049902a633b87ed0261023604680ed026102360768369017e0654054806d06d603dc19b8201025e19bc295808c825f08040da81bb011903de097836b068a01b4076804106d206540548821214e0c1c182812f00461322076c06d00e20da405f819506360dac011806b199a15f4238870d12ba082205fc369038606f407b819500da008c1f880bf01d9070e0ca80a9104206f407b806d06d6008c62c8040837b03dc0ca812f015201b41b584a702ae0d141828271104103de07b86c3038506560ca86c3037a4b840e1d40b0b4d06f60ca86c301ee169c3f68043199a0da447181bc832b02a407b802300da090c1f8922b06d601040ca836911c6065c0dec47101520c6c1b580230412245c1998a9509ee06a621184ce832f01044df419580da00ec8c2911115ba279426a840d122d05e6023851109d104be07b861906d201b425a836b025e4fa40bc840300860ecc10a86350c6e06520bcc12f015220840bbc369214e245a076c0ed049104be054806d06d6090c0978177080626fa0bbcccd052e0a6c05b840e825f1864097804307b504be246812f087a03a2097c0a9122d03a62048459080d02a603680f7015206b41b5802306d2068c0d88199199a101495e863702620104131812f09a24794074413186d201b40119252825f010425e8127807a0afc06040a981ee06c47ba84b506d602a401e815b09bd02a6011836b01ee06b41b481a302b609241a28703061202a44ae801a81ef01b403840ef90420c0c46940b1825a0e5204fc87d12e901b6036809f25c219cc261409f8162080c1b4806d01ae024c04a809f199a067407784d109a633ac8d18b65026503be04f806d00024444126409f896a01b406b8093012a027c05ac131094d027e036836906d6008c05a819d0baa175c036820326f6197404f824c816b4dec01f9203068a277c6758433003502c60d9806c813f0e3c12488890a2901b603681b1013d02be02789b9154e2a441948914813f013c99e8369040603dc05780b101661e4c036836b0046027c05a80e992ba191a05ac03d0456479440c81331eea1344114409f816a0fbc4d48b430ce62794093406d80da4e3c462406d86d612341f2933d01660da433a866f009e000401f83ef122e429c29f8a2b087a2a2a01cca91063a29ca00dc04f13a500162878f6a8007006c6a7801b000a027c0018c53007206bc6bd82bf00d9000e00d84191aee000c20f8d7a8007006c00185b9013e187c0bc8c91000a0ddc0d48d83076e35ca04fc179003632440028d37013e35ec0d780e8813f006c69b81791922027c074c2e518a5027e001812f003601b60bc8c910822288c67c401b803601b40278cf880db027c5eb860b0f221b943c6879700da35ac36b87d719d2209c6b2406d800616e40028ce9032e3324316806d1962355410f90d30a7214cc22f831706f1027e0bb80ef000616e400285df0c3e350c0748be50f2200ac3768d25183204f404f8c6882ef03bc00185b909ea143c1d686d70fae05da0bcc00326f600120bbc5df0c0a1492077c00309de142407486d70efe33644008bc681b312d4165401b8036001400180d9189a10542f08d5e81b3006c1f98005035e03bc06c87a70f16182c5eb40ef81fe000c25084a3093e344c83580ef26a631b40bb92af08862ea20bbc005214a313200dc4110832006c30586d70efe4aa40028c69035e369a00dc005178606bc5f04005800a12ec0bc8177083e35ec00d8da682ef070c6298c69003705e427a801b0062135c1d34005894a127c5bd849f02ee006c00283e515ad05de24f8aa6800b070c00185c90d0e12840de84a3093e00145c48b8302ee36ec0da82050bde10f45c98925189100165a68003000a19c40e440058942127c5c48b4d07c611c40c281790036000c2e486890d0a127c24681e1009e2e445ca80051b26166427a83be800b006c0bc8031094a128c27d90fb0aa20efc3bf8d7d000a35ca0f0c48d169a0f8c24f845521e6070c5a58c6e83930f8c2b441c38006070c097c1c9025e07844f285b9165a3ad20f0c003038616e45a48eb4838707240f0812f01fe000c252849f16662dec0e1826b0cb611bc0ec883d07bd09ae07f812f03c2072424f81c3094a2dec59985290935070e24f80030b921a140e181bd0cfe4ccc2348b95084a29220e4c4a1093e07845c4412f825e0f8409784a509460724089843b16f10726001812f0046110c62585f2825f129424f8b7b166609ac00184a1093e0f5c1ec812f03924b1c6368b2a83932ccc07f80030b921a1c0de81c90cfe127c58f8c6d2136117c23081c507920c6c5c9909313f104be1ec83d7000604bc963845f08c203fc00185c9037a19fc24f81c507922e4c3e789f8825f2ccc07f80030b9206f433f849f025e10d42fa8b930f9e10fc4fc412f893e03fc59980030b9206f433f812f13f21f3c21e8b92862f141433285a50ac509ae00184a3093e41ac1358c2d175e003418b83e118da2e0a18bc3c709a613f2135c00320d64d4c1d7800d04d616ec75a83170d0e12940de81c90cfe127c21e843f086e2e8c1a58a00862f000c83585bb26a60ebc006826b1d6a180407780ff039219fc24f83d707c210fc21e83210bba1b1c492804f13f203442f7426b8942128c24f92af04d60f8418b43afa6a644ec1dc836917550c5e6368ba884d7) (ReplayFast.packedGroup 6 0x53e21b8a49029e00fc4d280fd009e05b451e82bd0317165c51b414f807e269407e804f086e29240b68a3d0c0a1b1c5278597065a173c51b83311cb6426c1ea8fc4825700fc4d240fd81fa053c525812b146e062c51a89a4825704ac07e814f1496293402792a31a3224645148a390ae61f0439f880b045a0cd20c5c4451499053e0a781b502560fbc526804f062643c40de824b03a21f04116873f14a628a43a7918303164cc20dec12b01fa0fbc48c81fd149a0c4c2728a4e836b04ac19f8a4c829f0f8c521412b81fa28f4027890e81fb29242208a4c81f703ec50d84af257e00fc48c80fd1ca2293a07eca4b1492192443590b681f71b445244097807a296400881168103002c142407f841a1904255402980522512036c4b506de041497c404d82aa056417e84b500fe025c026889e8073020401c85bb248a01b41e9830d01070c14125406d809e020401f806d022619d404f8083010201b401f80390b76491433486730cba172407d90a7226a10c4984850b0c0214f409581e903d6053c2848ce30702113a041c5bb248a19d48c888790cea020401f806d0226027a040c673035600442e481bd01020db404180fd029f28940da8a91065226e207ec0fd007219cc008808106da0b1c9bb86690b76088c28492170e5a070c0a781d30119070e33483f103a6092c22081e681fb06f433980110102020c1b681ab0b920c6c07e81b5857228940da40fd8b76338a040c011037a044c33a86690cba0d9c85381c3010203f20e1c5bb2612003c2ec41bd807219a44418039066e19cc0d5801106da00e422292630a1228940de8043158610ec32341bd811a0c3c12341b5809e286c4dc8a910202170417840398b760b4c00792e504560da433a90c3270641ac9228673007200fc1e98a25108a013c4ba4039a5ca0d9c1b48675089a013c0da8a1b15222a9401c81e2836b16ec33981ab05a6003c972822b144906ae008809c805f12d44444011802219cc0174003800614c20d1c00321d9067e00187a8833b000c6b3419780064b120cac0030e2905de00181ca82e3000c371415780061c2a09cc0030fa904c600187d2825f000c3e840a980061c7a046c6690cba0832017c02f002212d404685090cd2197414e408d805e0234054801081bb32f412640a986d619a432e820d049a09241c78bee805f0234008836b004600bc2c3857f0152037465e86a504ca257405740dd815200bc04680dd002212d42dc814f0a12161c1b4870d12ba0dac01180ae81bb004402180cf8cea027a054c02f0152135406e81ad019d037604681a7096a00449bd88a706d6037425384a902720d1412640dd802201b41ee89e515ba2662067c0430366027a054c4b50022010c0a785b9036606b404f402f802200bc9bd80a9049900be054824d015200bc0088509197a010c34c86910d3e023425a836b06d243e411583810496002c0079387062a08a42c083fb1112277c2dc89c8815300bc1b480a9011a0044036836b004602bc06e822b001a033c22889e481bb257406e870c819f010c0078999013e32f44ae8a03049102a634c808d00220dac9bd80a90b02282438140a9834e0674008937b00da092428a824911d20bf42c4408d819e1a7c00880a9011a067432e866926f60804097824902ae0fd2097c3370a2a0922067c08d00224dec054843f002219a415d865d041a0cdc1a186030a2e092205bc0b7055e3cba05bc03700663b4a054c08d00224dec126408d805e00440468cbd037619a41a182c1197a12d4901808100a10236020802f002206ec1a18669066e023421f82ce811b00bc0208201002236ec0da817113320206021809e8083056c126402f8cea004601781b100da00441b58081008200bc246808d0cde02a42478ae10be2101c48b40a9802201b41b58081008200bc0d5819f0cc619bc008808d0046092c1c089af074a05dc42d4081811a1edc361802f091a004401180a90b4e067c0d585790102313c58240a98cee00be046824d005e0044046806d06d602a405b8ccd01ee0da4035867d008228ac4ef81bb2222069c0ce80b989a2020205bc0110152023433686612402002c1c08241049502a6008806d096a0dac05480b70082010c16440b7805e26fa054c02f002201b41b58ccd00d6065a040c291049500be05481a303320da40d6806d011a00441b5802f008202dc05c824d23ca238c26884d50496020467682910782426c96780c0816f02dc1b48f7500220234067803d0499033e0d181990b06134426a824b19da23e414840bf931623e205bd351017d02a6011802f00da0fc2017c6c3011a00bc34c9375049900be361808d01da169a008c369002202a404684b5025e333401780b7052d00be05483690022080489689e5026200bc2718195019e10320cac011015217fc098c199021604343fe83c8825f04bc098808d01da02a4008808d032a06ee10091430369065602184988263004404684b518f602de14c823903be02dc485412f80220804054808d0a76339c03d81b501db4d441264011802201b401180dc802302a40768011025e2834858412f811a03b400883690f6e12d40118c7b0476104c22340ed8152023490c82371eea0da463d40118152023400880ed01ef1b0422540ed811a02a41b589df009e3efc7e2841d1f6d00461b48c7b047626a405f85bd0a0e)) (q (ReplayFast.packedGroup 6 0xccc6be411193ae35f2056c4430ba600fc4b98011049608b40488237009a08f401084b5113e0184085810d016202f403c80bb014617740c2843f015a2e8c5b78aff02221acc39f877303a102b641b832b118222fc5728b5d16c617a42fe82cd015a37dc13a8d7d1c3d02b62ba80cd101602b43a087450c52189c3ff87a323c2182205dc5dd027a174c04dce9b1d4e372c02484f100ae3a5a048c24b00221774221803f10ae0d7404d804d0362024204dcaf3063a0cac59a40918ba630aa041c4b5017605ca037cc1922622f8a021c6bf121100ee1f7809d00760fbc021801120f24b8426a8a0d11f62b74630809b16d601bc0d981a725f2020c253404387d60fbc2bd80430076461434c93d7129a46340d3857d026e06ac9bd93f320f213540418a471935020e0489383140e020a0d5c3ef035507c626a829e83db0ce41d1404d807e01320edc02b1a550766279851e816b07640ed40378d7a02d2014c0370051077e0f681f0803f077c00f418d800e02240f7818c843f087c11f4137834e04da15ec75b04990876027864680a3087402842af87120e4a0afc47702bd0a960ef8500803f073c00f429f89c616ec151429d923639ca0f3c089130215444c240f581ea2aaa0e0c04f0382279c14f890f13f107064dc829f13f2079c4ff81c113f60a9447f918901f60a744e78205055d0a764dc829f13f2079c4ff81c113f60a9447f9189053a03ea152c1e713fe07044fd89b9053e27e495182a501f60d944f084010fd634644e742a583e6120c2a885a10d06366214fc441040e03ec0f38386840f081c14f89e7055e0a944e742af83ce3464950836508010a960f389ff038227ec14f89e713720a763f5829c853f07044fd81e713fe1abc4dc855107da23fc0fd83910eea1fe422089fd0b9a194434188c8853b0d944f041e7853a0fb44dc829f03820a7401180fb11fe02241f081e6853b0a74027829f13ce27e48d087790f9227f431e8264852f03ec0898296853f07042da86c703820a7c10880c721ad0a7e47f829d0382013c4fc801101f60a7c4e78d1914d226e4063809d19310a7e47f81c113f626844dc429d80220a744f0836713ce11044fc80fb100a26e214ec441002227e407d8165038227ec35d8481070a45620e0c29d03820dac07d83ef11fe26e4044809d06ce013c14f831313fa0a94339895d00d637bc38642a59c9a139c740891b05d639cc38b8e38853f0a740e0836b01f60fbc47f89b901120274027829f1d020c4c2e889fc853f0fbc14e81c106d6027407d88ff137202240278e750cea32f473d841f1c7107060e083eb13f107064ff829d038208141b289e108fe0a7a048cced01210a7e31583ef11fe07f414e923b0b9e4a844fe41c193fe03ec93b89b921b21f0c87083ef11fe296c0e0884c853b0fac4fc89e7009e0a748ba89fe853b0fac4fc89e7009e00448b380fa8537013c5ac89e7169e29b45714297870a06f2148c04f15562a8c548856d13710a0e1b7801106d909c648e8fce83930fbc0e4426f94fa1464260426b9e763fdc7e983011d0105be34b816f095a0c5203fc3d700fd098e2dc877c84b7013c6fc4183830607a20f5d32713c506460f5871c820b096c56c8327000e38747df850723ca06f40c4810504ca15a2082c3270b4616940038fc115b2096c7df8e1d0a0e47940de8189043a09941318191221e11946fc8fb70c0a0714663850d0209098e003832715b2387412d8fbf0a0e47940de818904c6099600880fa84c70c9c2d185a51c3a141c8f2800726263684515824b0c262f4a12dc327000e19dc52f8e1d0a0e47940de82cb1f6e108c7e242478b223772120c85325ed08ee01e82be812f03c42dc8096822f056c0898011194d045608b8115047300445d54223822635440de42158b86026451f420d908a044c0de42098226211442a81bc840717740c541eb8bce189c2e586ad01524cda0f3c9e713f623fc60289f483c300dc3ec4033806a00cc6f341d1854a28ba05ac6b90d662eda049c0930169072e2b383f10a7237520e4c0110ad104e63a3813883871e5492d41bd809e3b420c5c5d3036d05f6018802b006e37020b6c4231f9d02067fb86071fe501b6036831b053e2a2a036c01100da3684040806d00224c4a040c06d096a0c6c2d1829f00220c8c34b85f7049a141c9008c5f001e164a036c6c90b4e3b1418d8ba100da093428490790102092a036c4e106362e8425a86c90b4e15dc95c829f002205b412d8283049a41e4006895500d905b618d8ba51741053e0918ecc82572aac5788b9b0222439c1c840fd83da0cb48c740fb831603f402780fb147a05f4524814f14961bc40b6812b1231053e07d8a3d01fa053c522804f07de10ac48c417d81f628f424380fd029e2914027856c81f703f407d89a502fa24640fa814f148a06f452586b5075106f61f580fd01f626940be891903ea053c5228a490d6e0ea20bec14f148a03f407d89a507de292c35a81bd02fa0ea20dec3ef073206d6063826e8317062c51e81b501f626920dac32d01f9062e19580fc829f03f402784371492053c51e843f02da26920a7c0fd086e292435b814f123206d407d89a507c6290c4dd87c10e7e062c02783311a321fcc5ff8a28836b06d421f89a4836b292c07e84371492053c48c8abf0f821cfc0c5804f066234643f9921f1451) (q (ReplayFast.packedGroup 6 0x441ad847b137e03048c880f100ea02d206dc53915b64d34995856b0232006428540c39fda3f34700802b0185035e0dd806c81873f645668fcc8177368498c40959f723f045668fb68127047408f86de811717ac09740758d1e10bc13c403f809e2c3c4878b1e80030fb404580c3012a2e4c1f7804f012600fc0da8227055e1ddc380801b00ea00040e080db01f604041ac81bd17062fd4082937702e5025602780c3122a024a045c0c300ea024c027808b036a02ec36080d7012a457206bc08b0d8201d40da80bb01ae0256238809481af022c0088093007e07041f783ed17221af440d80fa818701d4049804f011606d405d83ed007e004406186c112b611c48a981ed03b902ce0af8a1c80eb024c01f81c10652022c059801101f6024c02781b507da00fc14b8c650072185c0f18b890cba19d41b6808d02624f1403a40b38b92024c027808b036a0fb401f83ef01860f940e08227055e1ddc3bc87730eae1e8c39f891517262dec1688211163e02cc11e8aec8187024c01f8bb8812b00444ad4093836a0fb45aa803f0382022c0088093090203ea049c0d70d76025404985f7011606d401f8d510186123c07d831b1581030e30281b5017600fc06181131aa23c3c77d8f111bb213ec01583631e05036e008808a81af0fbc0da8b56812706d41f78b5703f2320c3e28757012a024c027808b036a00fc54583e516b22d3c37d80b3053609cc40940b3976208dc0088225026603ec2e493ec812b06d404a838316b102562df81b5007e09bc04581b5007e0044111408b809e06d41f6803f011602540598221063606d41f6803f07de07041378227151624845ab85f7026a232c06d8ae28167022c0da83ed007e243c1104095807e07040458329012706d4548408b836a022c0e48374811706d411f836f02ea022c25a809501ae06d401f80930b8d022e01f83ed036a089c1f78793267a1504059808b015e00fc0e081b507da0fbc12e408b96aa2e44879808a81b702ec05992171526053431080da847f0dd40dac1b50176030c027823f254638ec01f81c1009e0fbc06180f5065a37e47db85db0c1d08fe7e88e051fe63f740248370836b0fbc0da41c9802207247e183ed07de08fa12ec5e5121e083c5ad408b81162bd42ce423f8bca087211eca050a4e294a09bc137077108461c687770ffe1212104c0710495081e19f8331067a271a101c0a50552231a0ffca2b05d20b7476741f188fe174c4cf8534837700840dd41d1873e0b5a0c5c1070315051e0838146834f22e454e419992fa3ab2019c0331d5d05ce84d8b0882db229c0464151804244da09bc021227504c68d6918d06d904a6288863e82231924101410d8bda144c216410b8422435a07ec509143103b622181c0817b110c103407180e202ee1f7895701760fbc05e8b03135215a433b86c115c203b429c877d049a4d442ff40ed817a0fbc4218569017613641aa8507098502f61f78569017619dc01f8e3b039208240038c0e8177000433983ef05c5022e2b9808a817307c45e440b1a1c6458a056cddb019a391204dc7b50e0a03f2048c80b241e0a1a041ce391d02108c73a404d9fea05b476e404388862d52010c15b0216043410080210ffa0c62010c043021600841b2804123ca135444340438402066402080b923c9008622284430022024441b81550106092c026822d0216043401f84b5087e008404d804312f22bac5b385d1015a226411e80b1017a2d844dd85750f821cfc4058007153d02b60fe89028087004404880430bba174419580ed2039026e2ee8b71132a04445d685d1120a22aa010c201007e110c008824b008601340aa8083012210fc2ee85cf013600841958721203a07ec9a8847d12a624d2010c4430022024441b81550106010c125822d0216043425a8ae516c617a4056823d016222a444f8021017a01e45ae85750176203452a8b691616425c2b2840b09c6135415140bb95ca0dfc05481970c522cec5b4807520be04a2056c5e906ba2c542908cdc813702442e7803f08860044125822d00860554041843f106e20d423f80ad12de17a404d894f10ae1484424409b807e25041bf810b021a12d411e80b11152227c01080bd00f225b42ba809b0c9e1fe4098409b8c4a18a431589710136257a056c043012211fc2e781fd02a1026e2b2905f00e90246221804f1726243c5ac40438496024402180110bba01342e990131c2a406c7488c9f1f8902460218011088600fc048809b12f22dc421f85d103fa240c5b3409b8122010c12580110bba110c01f809b132a10fc2e88bad08560134482409b808638ba048c0111735010e12580110bba110c01f813d012208dc02680ad0222010c05d809b13362ddc8d98b068137174404d411196e20cac5da40bb815a00fc25a810b021a0244125823d016202f411b822d0022110c02180bb174e266c5bb8b07163626ea05dc03f0022092c04884b50216043411e80b1015a110c021889f00f20184010804d025a177407f8185065617444bc8173087e07f4088842708e209745d98632815b00fc25a824b012208f444f80610042013400885dd01fe110c0c280bb015a010c09b85d302e6044428181ff03fa25da088c549022104de19585cf047a008402684b5047a227c03080ff030a04dc09e847f084e07f41a741738a920cca09bc54913ae) (ReplayFast.packedGroup 6 0x2b8c5c38a5300ca011c1fc86d880ab11145ac843f16a217a40c88b55006607f42be810502662d6c9e388f7260d00ce5aa819116ae1aec0fe84b90f8a1ffc02a8445087e2d64069831b066e174401940d380aa10fc069405583222d545ab86bb03fa12e43e6805502d22d6202ac1c102fa2d440918b5503222d5c35d81fd09721f1c37b87c10f3a1f143b087b10e0205940278605256e063458782ab1d0a362c8fe8a3b008e04342db805501be47e40e89194831b0594571826d02bd05f60e0816515c62d540af922b04da08b45878e85087a2d6206ccb5903222d540fe8c8309ca12cc5ab8b5b08e2036415286390f7505a60af816515c60f34136843d16a206445aa81fd16ae320c3e287b10eca059458791bb0b6e09bc952416596ae06445aa88b71176013c0b28093838215cc052837f03fa320c06a89a11196167c0da87c10f9a014c02a873f2206202c2978065012602460b4809111c1024e0cf81711a3e024c3984091814a02420b2cb570ae606440528b5503fa22dc45d804f027a320c06a89a11196167c0da87c109e21cfc3b39103101614440b1c04702f902460b28163012105f62978065004a016c36c86e721061c74161825081a72d545a8819103fa11145ac85d101a62d3c1f18b571472240c3e187c711ee438437b812d02a203ec0848481031a2a42069c191014e2d440fe804f0c0a174444989030f8e23dc37b812d01a6054407d80891521037601d824c8173037423181ab0b1623bc07d8a8b0e92120405c81091df63c0c2848f0f02fa2b3206dc0db152a108c19940f7805e03da0b6cead05b23b3a050c61f049900be2eb85d500221b0401c865d005e044c84f834304960cec0e28c06805f175c32e80d90cea175430a808d02da00bc30f83490142013c0af809f08721df206cc5d50bae01d406c40b388ee02ca0f8c10703e105be346816e856b01d43f642a580ea42c214ec07511f50a6e910828a852701d42d3428b80ea3b120e7c1cf0549099603a874e842b01d450641ef80ea13820e3c441020506ce21b8102825704ac0e3417b82f6243203fc07f08f105be34c816e818f01ac063403f836600fa045c37d011506d66f288de813302642e181b50429078e42a8c4f0e35072e0e5810300ea12ec52b84370886198401189a905261df408985fe839714149cd418f81f62aac04481c6820702d40818011009e01c404e8677031e099424088051cf602240c886c721ea07ba0c7c6770022027403a89a90206013c03882ad1cf611ec31c818f088a10fc15a828b053a451a0c7c6770022013c0c741038022013c03a80710a922aa450d8103047e07cc46581e31812072a081c011020604f4553854900ea2aa40278a390f8e1fc42cd8a1b215212047008fcd1fb2012427a80568207040c55341ef8022063e3398c0e820701d45548a390f8643840088a1b03de1524027881f0ade232c0e081030902299403a815f0022286c509863900e230243368677031e0e040b0829b08d614e41768960850b161c14242cf80ea37ba108c3250421071601781c4856f0dfc052815683f70b7c48b41e1915a45745c985cd1729066e22a8c5b26ae138c2188cef250629e40cd83c90de506d60fd81b48067240c15b8b1080530784014803284b3004404e41b396aa08445c941ad809e02740d981ad04b2187c4df4259813a00440d981ad0bba26fa06cc4b504b1000600080d882db12d40b640b9896a02e20f3c00103cd01fe25a807e842b000410a41cb8002072a166c00124a50b2e25a8544859300042af42c780024fca133c00104cd0b0600083e8857f00042f142af896a16aa0dcc00103710ab60008ad6829312d40a442a3800223c214fc001097d0a6e25a8808850f00048c24279800223ca04cc001013105ee000817a84e700049eb4269896a218a109c00104250976000893a847f000449a423d800224b2111c00112710886000892883f3000449541ed800225a20f1c001124d0726000897e838f00044c141bb800224ca0dac001123d0646000896a82e70004497415f80020fc20a6c075257904de01e813681cf019c97681850a5a1dfc3c187890fca0ef498284492701033e1cd873b0c2101ae067836b01ce1b0c25a8075257e435c01c81cf02be01ac95c814d0af215dc1568315136608320afd0d7039e01d42d3822b1bde4ae4125800b0f3d053603a8def0356057c03540cf829a01d407386c312ce37bc95f81ab096a0044035811302be142439685b9019d057e4ae83670e190536073861f257e0fac13440e780224afc089807506ce37bc035870d0d86259c95f80110356162c041891701d6429c42f84cf1ba221a4763404b86fe1cfc3d68a530a4e012c468929d0e6205c407386de826b04b40a8413380ea4ae204ec001013904c67e9864d1f9904be7f98ff50c9a3fb208fc001013a00049bd93f3009e06cc4df41198a960642082c07500d503660278b9301b225fa078c0071f6639c413a8f7a81b7001c1b040d991d6071a028c6672406014205ac0750ad102567398fb70062025203ac3e3009e02d41f585a30b4a19dc06c807118120d4c34b84b51b4215ac29c931f0936115c03a801f139a006400a890b00d902d60388c090b4a168c125858b07d6036c06180b5148e12d40388c0904960fac2d185a501b602d49898473231a264a05ac5a50b46)))) (q (q (ReplayFast.packedGroup 6 0xcc112848b0192171420c8fe8803f00cc7028edf00aa3ce41758ff7091616ec02e801f25f600fc5128c3c80bb06b401940558066090c01fc35f1fa238149fd8f6e8077038406f8fe921863eca019cedf1c0a3f0c0a1802700661e1c3768d251fb900ce7e88edf006a3fcc1af83a6803f1c9c3c292a91fa1004e1e493d0800b144406280cb004a011c10b8d0506be3f441cd863f100234ac02b86b50efe41ec68f8233024249343f787f50ec205dc37480e500c50006002824d00760002002c1ad0003013c00082cf07d601d4019805506be0a2c3558265056a162c009824b20d2001418d80a30a4624543eb87dd03922e545c986d70f0a1be446192d325523f1a009c001059e0fac03a803300aa0d7c0098265056a162c1218237010e277c05c80210bba243c0378b9280270004167824d04922ec415a857d042a01d4009895d051a0dbc1ba81750755004e00082cf07d60872002c511000900061f18001009e004c01f801f001a01f403c907905fe134c284805d0785007e000801f007e013c22883c5078e05342698bbb23ca27ba02ec6a513dd00fe009831b009e0fac03a89d115f60a7456f82bc803f000400983eb020a15ec228807902661b0c059801100d60bfc10981e9042a007c152805f012a111c6368344803f187c96d81cf1361000603a804f00aa0d7c009831b07d6162c00f8649002201ac08280fb009615bc48a8aed039200042498449187630a486e8997010603ac69582ad010a0ac47e440018b1601ac025891503922bb408285790ade04cc13083e3042a015403a82cb054a00045c985c9042213ac86e401f8b16013c1f5809b0b16013c1f58215003e030c8c68a46803f01d4027805506be004c1f5821508e24c7c990801f02b608ec0d2803f03de12f200fc58b07d6124410a931f08e201d4027805506be004c4cb801f038200fc19c861f00ba03ac267818b037d00fe2c583e300260c6c02783eb00aa01d42238431007e0cc414e820505f611742ee8234807f012c164822703c224540008b9315da2dec640817b0aea1dcc2758652803f004c18d804f07d64afc19b844500962f3448a803e8027013c1f582150496004c04380b9002201b406b81510042080498f801f09ba26ba05cc0750b16026c03587b7020a02e40258ccd08e2454c47740b980d602e204dc49b1326030a009c24b07d604cc10a83e3017a026c00886c30f6e099c059801300f2301c06c821302a607a206cc24b01361b0c10a813307d60f8c1338013180e11b405e824d009e46dc09b80870f6e004405c89ee8137026c06c86c907c6092c02780dd0482021c03680d7004211542ee891681bb06141f1855d009e01d42c5813500da3f0c7398f7d03ca3eda06cc3e30496013c10a829308a2004c603808701b204d403640d986ea02f6367806b2202026a037c5550c0e381c0378fde81370f8c2ae804f07d601d42c5849b1326161204ac339068610f414f818281132a7c2e781a6810f162c04a405580aa06b41f18087017a1574127804f00aa01d42c583eb25123fcc6808e7d1c063f3c7f082430c2200941cd84fb00ce14b47b6877f0f06085c9fd80470f121f9436a80c50196015c0ae83bb0aa604740b5819502ae059c3a187cd00962e1c62182cf15d9021e0278087030a0f8c03a858b1fe639f47018fcf004a13ec43484c70135021e02a8075009e03ec04392891fe639f412180891c063db44f98fce810f03ec06c804f00ea162c0b98ff31cfa3f84296808707ce3f3a06cc3eb07c6015418d83b50aba02f45508aa701b247ac53282cf10b9036602787a50f3a1dec3e090cf21b2012c0358aac81a70cb40c740bd80ea261a04dcf870aba3f8202ac0dd07c6092c02780750b163f0473e8fcf1fe6380c01284fb074e21a43c38f870dda06e402a8265059e20e415580bc80ab03741268075009e380c73e80251fe63f3c27d83a70f061f942c583e310d23e1c2ae8fe10a5a154c32487870dda3f04125822d01361b24367804b00aa0cbc05ecd251fb5026e324804f1f8204cc10a83eb049601d41c082930aee061c8b5800d002608a41158c07025a04bc036849a80ab04ac5be405386ae097c4718d190505012e0198055004603ec0258b5100a62d6405e81230136014c5ac804b16a202f401980550bd24a741f980d3168e053c5a940d382c2012c5a880bd00a62d6494e83f301a62d5c091803300aa008c07d81df0bd206440a78b53091206049998b37076a0f841bd8b4f014e2902069c3eb006502f6076803280ab0644019805501f602f40fa805300962d645ad86ad07522d4202ac0530066110c1c34053888200ca025c4370067064401983e3169e029c5aa81fd116e22ec02780d30f821f1c37b90e523f2009402a81c100a603645ac804b15c6043414d8594821b00cc02788bb116e2d540c881fd07c62d3c05380d30f821f143e386f723f2439401280550382014c06c8b5900962b8c2be810502661d5c18d834509da22b411b82a1044a0ae4177404b8f3a1cfc5c38a53140a0194116804b0ac2092a06ccb55006601540e083e3169e013c06987c10e7e1f14380843d04ca2d44571812314a608b4125831b16e5034e0c88b551126036202ac13d00660f8c5a7819116aa22dc45d804f088a10fc5ac8b510d6e224c2f491c90f8a1f043e387b10e7e1bdc8fc802500aa) (q (ReplayFast.packedGroup 6 0x1bec0bf815c80ef03e451c4065801a040c000807900ca03dc01783a308e2083416081dd228a1d344db406d81a24ac454c4065801a006e000801a809b15cc1bf86af0c5604e4914404782120442022c5d11939010636c804500922bda01cc00d08821772016c2a90ae61d14904880a80470dac50d400f9016011c03280250121003625d800d00e200041cc81c7088606cc148400d888200340638443086e0004148400d8886008c362800d005e10e4087400d80461b1401c810f0d8a00b400687f3001d00e6016800d00721b14418810b13be0abc28482448047008c089402d80460a5a006c0f70d8a110c0068023052e003e08589de801b003407b83e1062208dc007806d0119003e36280230732256a006c6c5001a0c5401c86790a8605bc43c85fe801b3dd45d28f750bee17ec2ef400b83fe00d2003c0790003010400580b5000209cc006804100022fd40038005005a0134445841f08cd0036020800117ea001c04f89bf104a00341318bdb001e0a1a006c007008200045fa89bf00162d22000c00d005a010400580770082001c00285c9000101de2ee8276808301dc020802d012601ec043827680f711142ee8093005a01dc020893d0cea136c20f88e480ef0104003809d04e600445d589be809b00b4003819880830104016c02d058e01dc04a808302b605540ac832723ca134c125807b009a0f22041c02d058e32f400380770105025601682c700ee03fc04d4077a6a200b603b811f005a025400389cd000201c40024077812a002c05d8076812b025404980778a124dec006800700ed02560038035087e024c00380950a8e06a4003800503ae374476981b71d9e3b541cd821b0b5a143c48b80e913de3b5c0ea8800812b001c0fd40938886040a016c0930206110c0164093823e026c04980948137026c65e80928137001c002831b0002026c8f2813702aa056401084d304961274026833305ba03c204dc007000a000409e81d7132e3b746e8855522663b5204ac00701fe0ba401a4093801a001c2848077a21a19ec04f400d80ee187c017861b012a435c88081cd013608ac006809306e5026e0508076812b01dc30f824d00ee186c017861f04560dbc006837502ea024e125850901fa2f7c52c814912aa0aea041c001000901de0038005088a0002026c28d04ad00060008007009a01dc6e884231bf501de03b8000809b00040268077801601dc003804b807a012a03bc549000e239400f841d1c9a136c03b81b101f50136000800703ae152402689bf122e036c18580830381021e49e842311c9020e00386a9020e3b4c76b8ecf07362004296821b0b5a1e1404a87188003001c7408549000209da025d3d1259a0302000c0071fea3f4c0058077038203ec0418fc5065a0ca4000870f0095020e0038e07020e090c0414053848605e475e402d816a002e005801110bd002e049802d000e06f400580870016001c9bd8e39005e00b40de801101a60702005c02d000e234c01a81ff04b2002c0298a94805b00443248093005a02740038071000a00d427c8e39127a2a540298dd10a8e3b4c76792a9043616b43c087830db61f9404d87090ba2132a04dc0071da6001427c854d019e02562878ed4805b001c038800501260c6c32485c91dba096471c893d04ea09f417a8dd1005a3b4c1218753037e3af439f89f3220628c2049c0110225021e01c816c810b058c1444083851e3dc2040c5cf194e00d203ec039194d000600080f480f3000455440778002079a01bc001006d01d600089aa80df0004166406d80021c1a035c001092d01a6000829480c70004879405f9c0e1934700405d9fbe19347ec405580022aa45538a6502e621fc049400b80e2234c01a80710206141c0e581ff0732014c0059200806b015402e8063006a001403881032402141c0e583990017002c007820923020a0c0e9821f0d9a0d4201ac0630572017402a8fd31fea13d40db811f1f1614bc2a48fd3006a3a04199805f00ca32b41f38d7d0c56062495589f12231018e02e8f8b036e0e2c16d8fc500e200142978fd31fea13d401a80631d020ccc02f8065195a0d1c6be8649030a0dca031c1b705b606b47e2405f9fa600d474081090e71017602a81b700a60e2c16d8fc51fa63fd427a81b71c0e01747b88047020e015a02ec24300ab234c03880051e763f4c18081ad1d0100fe000815e807701c48d7801f80760b9c00f8e73185239d420e8e7a803f089400f803b05ce371c00289e90e4a1f942e4822506020b846148b5f103a01dc7bf93391f9100ee112826b022e00ce112824c803f0894002827d003e09dc08b803b1ce60b64738401f800a09f400f82e71ce5007e2e48225000a09f42738c2909b6001422986a9196639d2002ce050066007c65e803f006602047e182431ede007c1638e7f1fe63f441af800527f500fe00f8033007e04dc7d9403f80aa3fdc01f82dd1f8501560198cbd003d00fe0198fd1003e0b1c73f80251fe6090c0948f6e806700cc126403b944a4d4a019c01f022e3fdc6148fef083a3f4200fcff301d617241af8fd11dbe351c3c386ed0efe41ec00f839b00660c6c70280271a0a00fc79c80551ede085c023812903b6347c98d800500b61ad417b85eb0502029473f813f028200ec30680ab0daa200c7c4806902ed0156019803f04863ce201fcfd11dbe) (ReplayFast.packedGroup 6 0x13c09e824b088a003c019871b0032042450d8239139900360278053001a008400a801a801b00240398009006a014c038800503ae0054006831b000204ec2e78ab700220964018401580a60c6c0008339087a110462881070029003602980090636005c01c850f00aa00341a24055808600ec3028cc680a70004004805300aa21542ee89cc80ab110400080ae80a70044032402f805e0e8a028c1090902064c05680cd048d01366e88ed303ee3b52018c031132e374476e8e391da6014c308400d808201342ee800d002200c2026c0ef049100fe1218049007d012e00b803b0072349437386d7191200fa001c2810005004e1408012801f0a04007401d80de0072024d22b0039011e68c801c802f005c79b4045802e31f2021c0171e5d010600b8eac807b005c795403b802e378a01cc0171e6100de14c801c806708dc00e4031828e09e403a86f11aa1005e0278016804300346534017844a00840048017126d00961ab825e80430024010807d00650086000891d044a013c498401780022472007c445001e001c0008017001a040c04380111436026400e827b00420cdc012802d22ce08f2012c01d000209ec003800d0022286c19b802515320cac5634025887e0024012823f15322b1c55a89cb115500960168c650479008601080a5004a0c6c01b86f1036a04ec43d8877090200c201bca99158e29ec2f58044804b02940168a9915a648241534021847a08fc1518c64802f003c003827b0002009410084450042110c0f18017153e09743788ac8802f10fc2218017047a08fc11188cf0375005e2218017087e00dc2218a2f11b62a9a01bc043153a07f4044402586ea003e0018e510381000e0e08341000e03b40018001154d000e001801d001e00041b28009008e286a007c04f00020d1c12e80a503fa167c0da8077119613c429785572245000e00e8573087e013c076837f00061aec007803700022aec44d8acf113a09742f480a503fa28e40da807701aa1f041298025015201041a6812502e100de54789a103d9003e00e80ed00061aec2b9843f009e0dfc007800110e62a1c43a81f9151a28e405281fd036a17a43e088cb0152192c018400f803a000401b843f067a00e450d93910c561aec2b9800f03fa0234110808b0f9212c2007c15102361aec2b9804f23ba1f043e6873f032e00ec05281b500ee080c15b821904aa2204007403b857e088a01cd3a30d2500de19e820b025a313c0a880ff0002286c46c90d903e602c2001c573087e0cf4001812d02a2000446c8ac9158e2a2455a85cd0d5e09fa001c43f000600045444003806e07240018a7b165e195c0264003814a18ac3578573009e0dfc0008ac7111a224455a86570116000c3d987710f461d0c1449103046208bc12a85cd033a46ec41682530f7214741fb91e1116900de0008ac8805b235c0164031814a15cc87e936904061f04278851b0e7e1d9c0429102805704f4358847f020e14d42e981f1041e044c0de87c50f8648ec213831f0eae4384313802b240e03ea015c61106021dfc17987510589007e080832d003100760008a64803300240de401780d200dc0358b6e802b01e4628927d00da007435d8a988027220402a4009809e0024009802b002e192405a801506be0014519805f00ba143c0248019198e04c200cc607065a015c7e94015802e1924015801f007a142401c8c4b0bba296408a8269049600fc30d8019002a02fc14282ba802f007c0418017012e012c00f803d004241da00bc2c700260024081800506be00c401d80171bf610446ff403b801200ec7ec8fc708223f5a01dc103000a004c163802b00120d7c018858d00763efc7db84111f7900ee02480130a1e040c1af803b05aa331a01dc0130092143c081835f058e00140008ce51cea3f2c012803b0fae1f743ed86d70dd61f9492d92d100b601642ad908d014e048c0a284cd03d500ee009801f03b232f47e94031800215643f387e30f0a1b6c0498be31f8d00ae00f823b022e0024060401f849a002408b803b1e763cd420e8f2e8027000400982711e6d004e0048013022e049a009cfc1026e3ec416e8cbd1fe9002625d801f026e0b1c0818005000200247018fcf1cfa3ec401584fb012600c43bf8fe10dae00fc0cd8fdb079a0f5c7f3841700920ec47fa83a10a1a142402886150c36018403f4009801200fc22d83d900250026081835f003e0b1c00281a10012019c049877f01221b5c6fe925b1fa9019e7e48dfb1cea3f1c2968067038500260d0810306be007c09b82c7000a000404a8ce51f9237ec73a8fc71f5a14b401280670a1e01241e783d10436026c37787e1011e4bb4851855b019606142c78649092a11240ae879b0dc2002438c80e501c616c42d781a28137086c024850f0dae1c741d092d30b523f2c2148eb4812b007c1638103000a024c3c080910db637f47ea850f009202547f181171f760b54292409583b230a47dd40938c2220046e24091820600142968137058e00043bf87830dae1f949828649006237147388e770436143c969871d085216a42d685b314b23ad475040318f0e1bd401880e6803f040c00281af003e3cc479b8de31e5e393402486110efe1b5c3e583cd007d023656381fd0445021e13d800481071104221800d000200e40278aab155a01cc2e6804b177d01ee0fe85712482))) (q (ReplayFast.packedGroup 4 0x1c0068001000a0cfc3878a1b000600b402381c1000e000400686bb05662a041b3801c800b0004006833f0e1e000c4e0820d063e004a001c00d0002192400480190636013c19f8331000600141218049001e008c50d83650102001c00081fd09ca1f1c37b87c10ece008c35789c514fe2ac45468121211e47e486592b1004e01ea007c00700021abc4e08a7b158e003c0fa85cf0f9d0016000800d000e040c00c804f000a153c198833f063600240228041001e008c50d820506ca005c2c683970076092401c8029008611d41ce850f074e00f4663877f04360462007c00d000227041fe810105f1000e0068001009e192400780028033000400680070012040c1268019008e006c0fe84e50f8a1ffc00f89b304b60084066811f1d1a3a3a011c001142a1eac4e24021800e000400489b3037a096c013801b020600147db854f1f820e9c3c086db0c463ee43178cda803f0034000800700120064023801b03fa13943e190e1049a040c3878a1b023e12dc02880070002002408180050a9e2114015804c8037003400089c114f60c7c0de8101143638441b283fc8033001c016864902060aa40318004802b00345638ac9003e008a009cac9005e29ea007c13d002500360068443002a0034027813d001e002401f80b7009500560048001001a) (q (ReplayFast.packedGroup 2 0x400480030682013c5648ac70b9e2eac01a40038382001c0068001001e000c00282070022286c51c87c50e02013c0fe831b00120404020814b04863b544688ebc800b00340038001001e0cc400289c1158e03cc53d400f800e003400080050006003c0168047138e26cc008820c801f000400a89c0800b) (ReplayFast.packedGroup 1 0x83000205cc003800d000646fc3638691067a013c0048005005a1dac0238037004a2eac0054005801a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35566 : (runProg 6 (evenMask 217) (s35566,get4 s35566 0) p35566).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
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
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 53] [30] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 53] [30] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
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
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h38 h42 h84 h86 h88 h90 h94 h100 h102 h104 h106 h108
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u108 (R u104 (R u100 Z1849 100) 104) 108)
  have u98 := (R u108 (R u104 (R u100 Z1855 100) 104) 108)
  have u116 := (R u108 (R u104 (R u100 Z1861 100) 104) 108)
  have u68 := (R u108 (R u104 (R u100 Z1862 100) 104) 108)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35566 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3861,(R Z7630 u116 116),(R u1 Z3 1)⟩,⟨(R u79 Z785 79),Z5032,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2121,(R Z6046 u88 88),Z2121,Z2121⟩,⟨(R u127 Z3063 127),(R (R Z6802 u68 68) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z244,(R (R (R Z4279 u38 38) u86 86) u102 102),Z244,Z244⟩,⟨Z1129,(R Z5351 u86 86),Z1129,Z1129⟩,⟨(R u42 Z2361 42),Z6182,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u63 Z3237 63),(R Z6958 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u26 Z471 26),Z4743,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1367,Z5505,Z1367,Z1367⟩,⟨(R u49 Z2550 49),(R (R Z6389 u88 88) u116 116),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3434,(R Z7136 u98 98),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4873 u38 38) u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5802 u38 38) u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u127 Z2847 127),(R Z6594 u99 99),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3633,(R (R Z7402 u88 88) u99 99),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3885,(R (R Z7737 u98 98) u99 99),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5086 u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u42 Z2155 42),Z6087,(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R u108 Z3116 108),(R (R Z6860 u68 68) u116 116),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4356,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1185,(R (R (R Z5382 u38 38) u86 86) u102 102),Z1185,Z1185⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6222 u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3258 127),Z7026,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4765,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u26 Z1398 26),(R (R Z5622 u38 38) u102 102),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R Z2669 u20 20),Z6436,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3488,(R Z7193 u99 99),Z3488,Z3488⟩⟩,⟨⟨Z708,Z4909,Z708,Z708⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5832,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2885 u40 40),Z6668,(R Z2885 u40 40),(R Z2885 u40 40)⟩,⟨Z3684,(R Z7459 u99 99),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z88,Z4042,Z7817,Z88⟩,⟨Z969,Z5145,Z969,Z969⟩,⟨(R u108 (R u100 Z2285 100) 108),(R Z6115 u88 88),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R u127 Z3164 127),(R Z6892 u99 99),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z349,Z4539,Z349,Z349⟩,⟨Z1248,(R Z5410 u86 86),Z1248,Z1248⟩,⟨(R u104 Z2494 104),(R Z6294 u88 88),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u127 Z3291 127),Z7062,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z576,Z4802,Z576,Z576⟩,⟨Z1439,(R (R Z5678 u38 38) u102 102),Z1439,Z1439⟩,⟨(R u113 Z2743 113),(R Z6482 u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3539,(R Z7224 u116 116),Z3539,Z3539⟩⟩,⟨⟨(R u15 Z732 15),(R Z4948 u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1912,(R Z5958 u68 68),Z1912,Z1912⟩,⟨(R u113 Z2955 113),(R Z6714 u68 68),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3758,(R (R Z7509 u88 88) u116 116),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z194,Z4144,Z194,Z194⟩,⟨(R Z1070 u86 86),(R Z5315 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2339,Z6154,Z2339,Z2339⟩,⟨(R u94 Z3212 94),Z6931,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u1 Z415 1),Z4696,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u26 Z1297 26),Z5452,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u113 Z2533 113),(R Z6354 u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3326,(R Z7094 u88 88),Z3326,Z3326⟩⟩,⟨⟨Z618,(R (R Z4840 u38 38) u102 102),Z618,Z618⟩,⟨(R u94 Z1483 94),Z5731,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2790,(R Z6556 u98 98),Z2790,Z2790⟩,⟨Z3575,Z7289,Z3575,Z3575⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4993 u38 38) u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u104 (R u100 Z2061 100) 104),(R Z6015 u68 68),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z6749 u68 68),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩,⟨Z3810,(R (R Z7543 u88 88) u116 116),Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3868,(R Z7646 u98 98),(R u1 Z18 1)⟩,⟨(R u79 Z789 79),Z5051,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R Z2131 u106 106),Z6054,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z3092 u44 44),(R Z6816 u68 68),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z261,(R Z4292 u86 86),Z261,Z261⟩,⟨Z1154,(R Z5359 u86 86),Z1154,Z1154⟩,⟨Z2377,(R Z6194 u98 98),Z2377,Z2377⟩,⟨(R u63 Z3244 63),(R Z6972 u98 98),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u42 (R u26 Z478 26) 42),Z4748,(R u42 (R u26 Z478 26) 42),(R u42 (R u26 Z478 26) 42)⟩,⟨Z1375,Z5587,Z1375,Z1375⟩,⟨(R u113 Z2576 113),(R Z6398 u88 88),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3451,Z7159,Z3451,Z3451⟩⟩,⟨⟨Z689,Z4891,Z689,Z689⟩,⟨Z1606,(R (R Z5807 u38 38) u102 102),Z1606,Z1606⟩,⟨Z2855,(R Z6600 u99 99),Z2855,Z2855⟩,⟨Z3642,(R Z7409 u88 88),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3986 u86 86),(R (R Z7756 u98 98) u116 116),(R u1 Z38 1)⟩,⟨(R u84 Z906 84),(R (R Z5093 u38 38) u102 102),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z2189,(R Z6092 u116 116),Z2189,Z2189⟩,⟨(R u63 Z3127 63),(R (R Z6878 u68 68) u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z315 15),Z4456,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1192,(R (R (R Z5387 u38 38) u86 86) u102 102),Z1192,Z1192⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6232,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3263 127),Z7036,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4786 u86 86),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u26 Z1406 26),Z5640,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R (R Z2673 u20 20) u36 36),Z6446,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3496,Z7201,Z3496,Z3496⟩⟩,⟨⟨Z712,Z4917,Z712,Z712⟩,⟨Z1782,Z5853,Z1782,Z1782⟩,⟨Z2912,(R Z6692 u116 116),Z2912,Z2912⟩,⟨Z3708,Z7488,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4052,Z7842,(R u1 Z92 1)⟩,⟨(R (R (R u84 (R Z1019 u68 68) 84) u88 88) u116 116),(R (R Z5161 u38 38) u102 102),(R (R (R u84 (R Z1019 u68 68) 84) u88 88) u116 116),(R (R (R u84 (R Z1019 u68 68) 84) u88 88) u116 116)⟩,⟨Z2295,Z6122,Z2295,Z2295⟩,⟨Z3177,Z6900,Z3177,Z3177⟩⟩,⟨⟨Z359,(R (R Z4600 u38 38) u102 102),Z359,Z359⟩,⟨Z1274,(R Z5414 u86 86),Z1274,Z1274⟩,⟨(R u49 Z2510 49),(R Z6311 u98 98),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3295 127),Z7070,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R Z587 u44 44),Z4811,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1464,Z5703,Z1464,Z1464⟩,⟨Z2753,Z6490,Z2753,Z2753⟩,⟨Z3545,(R Z7251 u98 98),Z3545,Z3545⟩⟩,⟨⟨(R u15 Z737 15),Z4953,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1922 u102 102),(R Z5964 u68 68),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2965,(R Z6729 u68 68),Z2965,Z2965⟩,⟨Z3762,(R (R Z7523 u88 88) u98 98),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4188,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1075,(R Z5324 u86 86),Z1075,Z1075⟩,⟨Z2343,(R Z6159 u116 116),Z2343,Z2343⟩,⟨(R u94 Z3216 94),(R Z6937 u99 99),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u1 Z426 1),Z4716,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u26 Z1304 26),Z5462,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u113 Z2537 113),(R (R Z6363 u88 88) u98 98),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3352,(R Z7104 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z630 15),Z4848,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u94 Z1536 94),Z5743,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z6562 u98 98),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,⟨Z3591,Z7305,Z3591,Z3591⟩⟩,⟨⟨(R u79 Z757 79),Z5006,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 Z2065 104),(R Z6022 u68 68),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u63 Z3024 63),(R (R Z6761 u68 68) u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3817,(R Z7555 u88 88),Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3875,(R Z7658 u99 99),(R u65 Z23 65)⟩,⟨(R u79 Z794 79),Z5055,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u42 Z2141 42),(R Z6063 u98 98),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R Z3096 u44 44),(R (R Z6826 u68 68) u116 116),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R Z272 u38 38),(R Z4299 u86 86),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1171,(R (R (R Z5364 u38 38) u86 86) u102 102),Z1171,Z1171⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z6199 u99 99),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u127 Z3250 127),Z6981,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z507 u106 106),Z4753,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1387,Z5602,Z1387,Z1387⟩,⟨(R u49 Z2598 49),(R Z6410 u98 98),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3456,Z7168,Z3456,Z3456⟩⟩,⟨⟨(R Z695 u30 30),Z4898,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R Z1630 u30 30),(R (R Z5811 u38 38) u102 102),(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨Z2872,(R Z6619 u116 116),Z2872,Z2872⟩,⟨Z3651,Z7430,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4005,(R Z7765 u98 98),(R u1 Z42 1)⟩,⟨Z935,Z5100,Z935,Z935⟩,⟨(R u108 Z2219 108),Z6098,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u63 Z3140 63),(R (R Z6882 u68 68) u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4480 u38 38) u102 102),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1202,(R Z5395 u86 86),Z1202,Z1202⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z6255 u98 98),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u63 Z3267 63),(R Z7044 u99 99),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4791 u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u84 Z1425 84),Z5650,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u49 Z2717 49),(R Z6455 u98 98),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3505,(R (R Z7206 u88 88) u99 99),Z3505,Z3505⟩⟩,⟨⟨(R u94 Z716 94),(R Z4937 u86 86),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R Z1788 u36 36),Z5869,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2930 49),Z6700,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3719,(R (R Z7498 u88 88) u116 116),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u99 99),(R (R Z4086 u38 38) u102 102),(R (R Z139 u68 68) u99 99),(R (R Z139 u68 68) u99 99)⟩,⟨Z1025,Z5168,Z1025,Z1025⟩,⟨Z2315,(R Z6134 u99 99),Z2315,Z2315⟩,⟨(R Z3199 u30 30),(R Z6907 u98 98),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨Z370,(R (R Z4612 u38 38) u102 102),Z370,Z370⟩,⟨(R Z1283 u90 90),Z5432,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u113 Z2525 113),Z6328,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3300 127),(R Z7083 u88 88),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4829 u38 38) u102 102),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R Z1469 u30 30),(R (R Z5719 u38 38) u102 102),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2768,(R (R Z6536 u98 98) u99 99),Z2768,Z2768⟩,⟨Z3553,(R Z7256 u98 98),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z744 79),Z4963,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1990,(R Z5978 u68 68),Z1990,Z1990⟩,⟨(R u42 (R u26 Z2981 26) 42),(R (R Z6734 u68 68) u88 88),(R u42 (R u26 Z2981 26) 42),(R u42 (R u26 Z2981 26) 42)⟩,⟨Z3769,(R (R Z7529 u88 88) u98 98),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4264 u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1082,(R Z5341 u86 86),Z1082,Z1082⟩,⟨Z2348,Z6164,Z2348,Z2348⟩,⟨Z3220,(R Z6946 u88 88),Z3220,Z3220⟩⟩,⟨⟨(R u65 Z441 65),Z4732,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R u26 Z1311 26) u30 30),(R (R Z5479 u38 38) u102 102),(R (R u26 Z1311 26) u30 30),(R (R u26 Z1311 26) u30 30)⟩,⟨(R u49 Z2542 49),(R Z6370 u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3375,Z7112,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z645 79),Z4854,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u94 (R Z1549 u90 90) 94),Z5749,(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨(R u63 Z2814 63),(R Z6568 u98 98),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3613,(R Z7319 u88 88),Z3613,Z3613⟩⟩,⟨⟨(R u15 Z761 15),Z5010,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u104 (R Z2080 u102 102) 104),Z6030,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u127 Z3045 127),(R (R Z6779 u68 68) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨Z3829,(R Z7563 u88 88),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3881,(R Z7685 u116 116),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5077 u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u42 Z2145 42),(R Z6068 u99 99),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u108 Z3107 108),(R (R Z6844 u68 68) u98 98),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4308 u86 86),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1179 u88 88),(R Z5369 u86 86),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R (R Z2399 u102 102) u106 106),Z6210,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u127 Z3254 127),(R Z7007 u99 99),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R (R Z4759 u38 38) u102 102),(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨Z1393,Z5606,Z1393,Z1393⟩,⟨(R (R Z2645 u99 99) u116 116),(R Z6416 u99 99),(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,⟨Z3463,Z7172,Z3463,Z3463⟩⟩,⟨⟨(R u94 Z703 94),Z4902,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R Z1657 u88 88),(R (R Z5815 u38 38) u102 102),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2881,Z6660,Z2881,Z2881⟩,⟨Z3668,(R Z7449 u98 98),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4016 u38 38) u102 102),(R Z7783 u99 99),(R u65 Z66 65)⟩,⟨(R u84 Z949 84),Z5123,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u108 Z2274 108),Z6106,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u127 Z3153 127),(R Z6887 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4518 u38 38) u102 102),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1235,(R Z5406 u86 86),Z1235,Z1235⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6282 u116 116),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u63 Z3271 63),Z7051,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4797 u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u84 Z1429 84),Z5657,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u113 Z2732 113),(R Z6460 u99 99),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3524,(R Z7213 u88 88),Z3524,Z3524⟩⟩,⟨⟨(R u15 Z727 15),(R (R (R Z4943 u38 38) u86 86) u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1893 u38 38),Z5887,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2946 113),(R Z6708 u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3735,(R (R Z7503 u88 88) u99 99),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4112,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1046,Z5189,Z1046,Z1046⟩,⟨Z2329,Z6140,Z2329,Z2329⟩,⟨Z3208,Z6915,Z3208,Z3208⟩⟩,⟨⟨(R u104 Z394 104),Z4640,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R u26 Z1290 26),Z5441,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u113 Z2529 113),Z6344,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3319,(R Z7089 u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u108 Z604 108),Z4835,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u94 Z1479 94),(R (R Z5723 u38 38) u102 102),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R Z2777 u38 38),(R Z6546 u98 98),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3569,Z7270,Z3569,Z3569⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4982 u38 38) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 Z2007 104),(R (R Z5992 u68 68) u98 98),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R Z3012 u106 106),(R Z6744 u68 68),(R Z3012 u106 106),(R Z3012 u106 106)⟩,⟨Z3794,(R (R Z7535 u88 88) u99 99),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4270 u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1089,(R Z5347 u86 86),Z1089,Z1089⟩,⟨(R u42 Z2354 42),Z6174,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3224,(R Z6953 u88 88),Z3224,Z3224⟩⟩,⟨⟨(R u65 Z450 65),Z4738,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1362,Z5497,Z1362,Z1362⟩,⟨(R u49 Z2546 49),(R Z6379 u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3397,(R Z7131 u98 98),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z656 79),Z4858,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5790 u38 38) u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u127 Z2837 127),(R Z6580 u99 99),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3618,Z7397,Z3618,Z3618⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z5025 u38 38) u102 102),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u42 Z2087 42),Z6035,(R u42 Z2087 42),(R u42 Z2087 42)⟩,⟨(R u127 Z3056 127),(R (R Z6794 u68 68) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨Z3854,Z7577,Z3854,Z3854⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3863,(R Z7631 u116 116),(R u1 Z4 1)⟩,⟨(R u79 Z786 79),Z5033,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2125,(R Z6047 u88 88),Z2125,Z2125⟩,⟨Z3068,(R (R (R Z6803 u68 68) u88 88) u116 116),Z3068,Z3068⟩⟩,⟨⟨Z247,(R (R (R Z4280 u38 38) u86 86) u102 102),Z247,Z247⟩,⟨Z1130,(R Z5352 u86 86),Z1130,Z1130⟩,⟨Z2364,Z6184,Z2364,Z2364⟩,⟨(R u63 Z3238 63),(R Z6968 u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u42 Z472 42),Z4745,(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1369,Z5506,Z1369,Z1369⟩,⟨(R u49 Z2551 49),(R (R Z6390 u88 88) u116 116),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3437,(R Z7141 u99 99),Z3437,Z3437⟩⟩,⟨⟨Z669,(R (R Z4874 u38 38) u102 102),Z669,Z669⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5803 u38 38) u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 Z2849 127),(R Z6595 u99 99),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3635,(R Z7405 u88 88),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z35,Z3886,(R (R Z7739 u98 98) u99 99),Z35⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5087 u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u42 Z2156 42),Z6088,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R Z3119 u116 116),(R Z6861 u68 68),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z300,Z4360,Z300,Z300⟩,⟨Z1186,(R (R (R Z5384 u38 38) u86 86) u102 102),Z1186,Z1186⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6226,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3259 127),Z7033,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4766,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1400,(R (R Z5623 u38 38) u102 102),Z1400,Z1400⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z6438 u116 116),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3489,Z7198,Z3489,Z3489⟩⟩,⟨⟨(R u94 Z709 94),Z4910,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5833,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u104 Z2888 104),Z6670,(R u104 Z2888 104),(R u104 Z2888 104)⟩,⟨Z3686,Z7467,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4044,(R Z7837 u116 116),(R u1 Z89 1)⟩,⟨(R u84 Z998 84),(R (R Z5157 u38 38) u102 102),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u108 (R u100 Z2286 100) 108),(R Z6116 u88 88),(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R u127 Z3165 127),Z6895,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z353,Z4542,Z353,Z353⟩,⟨Z1254,(R Z5411 u86 86),Z1254,Z1254⟩,⟨(R u108 (R u104 Z2497 104) 108),(R Z6296 u88 88),(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨(R u127 Z3292 127),Z7066,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z579,(R (R Z4804 u38 38) u102 102),Z579,Z579⟩,⟨(R u84 Z1440 84),(R (R Z5679 u38 38) u102 102),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u113 Z2744 113),(R Z6483 u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3540,Z7225,Z3540,Z3540⟩⟩,⟨⟨(R u15 Z734 15),(R Z4949 u86 86),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1918 u102 102),(R Z5959 u68 68),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2956 113),(R Z6716 u68 68),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3759,(R Z7510 u88 88),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z4156 u38 38) u102 102),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1071 u86 86),(R Z5316 u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2340,Z6155,Z2340,Z2340⟩,⟨(R u94 Z3213 94),(R Z6932 u88 88),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u1 Z420 1),Z4700,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u26 Z1298 26),(R (R Z5455 u38 38) u102 102),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u113 Z2534 113),(R Z6356 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3327,(R Z7097 u98 98),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z619 15),Z4845,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1499,Z5739,Z1499,Z1499⟩,⟨(R Z2800 u102 102),(R (R Z6558 u98 98) u116 116),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3578,(R Z7290 u116 116),Z3578,Z3578⟩⟩,⟨⟨(R u79 Z753 79),Z4998,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u104 (R u100 Z2062 100) 104),(R (R Z6018 u68 68) u116 116),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R (R Z3017 u90 90) u106 106),(R (R Z6750 u68 68) u88 88),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩,⟨Z3811,(R Z7545 u88 88),Z3811,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3869,(R (R Z7649 u98 98) u116 116),(R u65 Z19 65)⟩,⟨(R u79 Z790 79),Z5052,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R Z2133 u106 106),Z6055,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3093,(R Z6817 u68 68),Z3093,Z3093⟩⟩,⟨⟨Z268,(R Z4296 u86 86),Z268,Z268⟩,⟨Z1155,(R Z5360 u86 86),Z1155,Z1155⟩,⟨Z2378,(R Z6195 u98 98),Z2378,Z2378⟩,⟨(R u63 Z3247 63),Z6978,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z486,Z4749,Z486,Z486⟩,⟨Z1376,(R (R Z5589 u38 38) u102 102),Z1376,Z1376⟩,⟨(R (R Z2593 u98 98) u116 116),(R Z6399 u88 88),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,⟨Z3452,Z7161,Z3452,Z3452⟩⟩,⟨⟨(R Z692 u30 30),Z4893,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R Z1627 u30 30),(R (R Z5808 u38 38) u102 102),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2859,Z6608,Z2859,Z2859⟩,⟨Z3644,(R Z7410 u88 88),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3988 u86 86),(R Z7758 u98 98),(R u1 Z39 1)⟩,⟨(R (R Z915 u86 86) u90 90),Z5097,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R Z2212 u44 44),Z6093,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3128 63),(R Z6879 u68 68),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z318 15),Z4458,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1196,(R (R (R Z5388 u38 38) u86 86) u102 102),Z1196,Z1196⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6238 u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3264,Z7038,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z543 79),(R Z4787 u86 86),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u26 Z1407 26),Z5643,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2700,Z6447,Z2700,Z2700⟩,⟨Z3498,(R Z7202 u88 88),Z3498,Z3498⟩⟩,⟨⟨(R u94 Z713 94),Z4918,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1783,Z5858,Z1783,Z1783⟩,⟨(R u49 Z2920 49),Z6695,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3710,(R Z7489 u88 88),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4058 u86 86),(R Z7850 u116 116),(R u1 Z104 1)⟩,⟨(R (R (R u84 (R Z1021 u68 68) 84) u88 88) u116 116),(R (R Z5162 u38 38) u102 102),(R (R (R u84 (R Z1021 u68 68) 84) u88 88) u116 116),(R (R (R u84 (R Z1021 u68 68) 84) u88 88) u116 116)⟩,⟨Z2300,(R Z6130 u98 98),Z2300,Z2300⟩,⟨Z3185,Z6902,Z3185,Z3185⟩⟩,⟨⟨Z364,(R (R Z4604 u38 38) u102 102),Z364,Z364⟩,⟨Z1277,(R Z5415 u86 86),Z1277,Z1277⟩,⟨(R u49 Z2514 49),(R Z6312 u98 98),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3297 127),Z7080,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R Z588 u44 44),Z4812,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1466,Z5705,Z1466,Z1466⟩,⟨Z2755,Z6492,Z2755,Z2755⟩,⟨Z3547,(R Z7253 u98 98),Z3547,Z3547⟩⟩,⟨⟨(R u15 Z741 15),Z4954,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1923,(R Z5966 u68 68),Z1923,Z1923⟩,⟨Z2966,(R Z6730 u68 68),Z2966,Z2966⟩,⟨Z3763,(R (R Z7525 u88 88) u98 98),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4254 u86 86),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1077,(R Z5325 u86 86),Z1077,Z1077⟩,⟨Z2344,(R Z6160 u116 116),Z2344,Z2344⟩,⟨Z3217,(R Z6943 u116 116),Z3217,Z3217⟩⟩,⟨⟨(R u65 Z434 65),Z4722,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1308 26),Z5463,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u113 Z2538 113),(R (R Z6364 u88 88) u98 98),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3357,Z7105,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z631 15),(R (R Z4850 u38 38) u102 102),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u94 Z1542 94),Z5744,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z6563 u98 98),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3593,(R (R Z7311 u88 88) u99 99),Z3593,Z3593⟩⟩,⟨⟨Z758,Z5007,Z758,Z758⟩,⟨(R u104 (R u100 Z2073 100) 104),(R Z6023 u68 68),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u63 Z3025 63),(R Z6762 u68 68),(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3826,(R Z7556 u88 88),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3876,(R Z7659 u99 99),(R u65 Z24 65)⟩,⟨Z810,Z5056,Z810,Z810⟩,⟨(R u42 Z2142 42),(R Z6064 u98 98),(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R Z3097 u44 44),(R Z6827 u68 68),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z275,(R Z4300 u86 86),Z275,Z275⟩,⟨Z1174,(R Z5365 u86 86),Z1174,Z1174⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z6200 u99 99),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u127 Z3251 127),(R Z6997 u98 98),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z4755,(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨Z1389,Z5603,Z1389,Z1389⟩,⟨(R u49 Z2610 49),(R Z6411 u98 98),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3458,Z7169,Z3458,Z3458⟩⟩,⟨⟨(R Z696 u30 30),Z4899,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1631,(R (R Z5812 u38 38) u102 102),Z1631,Z1631⟩,⟨Z2874,Z6623,Z2874,Z2874⟩,⟨Z3661,(R Z7431 u116 116),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4006,(R (R Z7766 u98 98) u116 116),(R u1 Z43 1)⟩,⟨(R Z940 u20 20),Z5101,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u108 Z2225 108),Z6100,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3149,(R Z6883 u68 68),Z3149,Z3149⟩⟩,⟨⟨(R u79 Z334 79),Z4500,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1203 u20 20),(R Z5396 u86 86),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z6256 u98 98),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u63 Z3268 63),Z7047,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4793 u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1426,Z5651,Z1426,Z1426⟩,⟨(R u49 Z2719 49),(R Z6456 u98 98),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3506,(R Z7209 u88 88),Z3506,Z3506⟩⟩,⟨⟨(R u94 Z717 94),(R Z4939 u86 86),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R Z1789 u36 36),Z5870,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2932 49),(R Z6702 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3722,(R Z7499 u88 88),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z146,(R (R Z4088 u38 38) u102 102),Z146,Z146⟩,⟨Z1037,Z5183,Z1037,Z1037⟩,⟨Z2318,(R Z6135 u99 99),Z2318,Z2318⟩,⟨(R Z3200 u30 30),(R Z6908 u99 99),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R Z377 u40 40),(R (R Z4616 u38 38) u102 102),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨(R Z1285 u90 90),(R (R Z5434 u38 38) u102 102),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u113 Z2526 113),Z6334,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3316,(R (R Z7085 u88 88) u98 98),Z3316,Z3316⟩⟩,⟨⟨Z594,Z4830,Z594,Z594⟩,⟨(R Z1470 u30 30),(R (R Z5720 u38 38) u102 102),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2774 u38 38),(R Z6538 u98 98),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3563,(R Z7263 u99 99),Z3563,Z3563⟩⟩,⟨⟨(R u79 Z745 79),Z4964,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z2001 u40 40),(R Z5982 u68 68),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u42 (R u26 Z2984 26) 42),(R Z6735 u68 68),(R u42 (R u26 Z2984 26) 42),(R u42 (R u26 Z2984 26) 42)⟩,⟨Z3773,(R (R Z7530 u88 88) u98 98),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4265 u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1083,(R (R (R Z5343 u38 38) u86 86) u102 102),Z1083,Z1083⟩,⟨(R u42 Z2349 42),Z6166,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u94 Z3221 94),(R Z6947 u88 88),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u65 Z446 65),Z4733,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R u26 Z1313 26) u30 30),(R (R Z5480 u38 38) u102 102),(R (R u26 Z1313 26) u30 30),(R (R u26 Z1313 26) u30 30)⟩,⟨(R u49 Z2543 49),(R Z6371 u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3378,(R Z7115 u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z646 79),Z4855,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u94 (R (R Z1551 u86 86) u90 90) 94),Z5750,(R u94 (R (R Z1551 u86 86) u90 90) 94),(R u94 (R (R Z1551 u86 86) u90 90) 94)⟩,⟨(R u63 Z2815 63),(R Z6571 u99 99),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3614,(R Z7356 u98 98),Z3614,Z3614⟩⟩,⟨⟨(R u15 Z762 15),Z5011,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2083,Z6031,Z2083,Z2083⟩,⟨(R u127 Z3049 127),(R (R Z6790 u68 68) u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨Z3830,(R (R Z7564 u88 88) u116 116),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3882,(R Z7686 u116 116),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5079 u38 38) u86 86) u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u42 Z2146 42),Z6072,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u108 Z3109 108),(R (R (R Z6845 u68 68) u98 98) u116 116),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z4309 u86 86),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R Z1180 u88 88),(R Z5370 u86 86),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R (R Z2400 u102 102) u106 106),Z6212,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u127 Z3255 127),(R Z7008 u99 99),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z512,Z4760,Z512,Z512⟩,⟨Z1394,Z5607,Z1394,Z1394⟩,⟨Z2652,Z6420,Z2652,Z2652⟩,⟨Z3464,(R Z7188 u88 88),Z3464,Z3464⟩⟩,⟨⟨Z704,Z4903,Z704,Z704⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5816 u38 38) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2882 u40 40),(R Z6663 u116 116),(R Z2882 u40 40),(R Z2882 u40 40)⟩,⟨Z3670,(R (R Z7450 u98 98) u116 116),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4036,(R Z7793 u99 99),(R u65 Z67 65)⟩,⟨(R u84 Z950 84),Z5124,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u108 Z2275 108),Z6110,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u127 Z3154 127),Z6888,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4519 u38 38) u102 102),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u26 Z1236 26),(R Z5407 u86 86),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u108 (R u104 Z2491 104) 108),Z6286,(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨(R u63 Z3272 63),Z7052,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z562,(R Z4798 u86 86),Z562,Z562⟩,⟨Z1430,Z5659,Z1430,Z1430⟩,⟨(R u113 Z2733 113),Z6472,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3525,(R Z7214 u88 88),Z3525,Z3525⟩⟩,⟨⟨(R u15 Z728 15),(R Z4944 u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1894 u38 38),(R Z5915 u98 98),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2947 113),Z6711,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3739,(R Z7504 u88 88),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4126 u86 86),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1048,Z5190,Z1048,Z1048⟩,⟨Z2330,Z6146,Z2330,Z2330⟩,⟨Z3209,Z6916,Z3209,Z3209⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z4680,(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨(R u26 Z1291 26),Z5442,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u113 Z2530 113),Z6346,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3320,(R Z7091 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u108 Z607 108),Z4836,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u94 Z1480 94),(R (R Z5724 u38 38) u102 102),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R Z2778 u38 38),(R Z6547 u98 98),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3570,Z7279,Z3570,Z3570⟩⟩,⟨⟨(R u79 Z749 79),Z4987,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u104 Z2013 104),(R (R Z5994 u68 68) u99 99),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R Z3013 u90 90),(R (R Z6745 u68 68) u116 116),(R Z3013 u90 90),(R Z3013 u90 90)⟩,⟨Z3795,(R (R (R Z7536 u88 88) u99 99) u116 116),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4271 u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1092,(R Z5348 u86 86),Z1092,Z1092⟩,⟨(R u42 Z2355 42),Z6176,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u63 Z3233 63),(R Z6955 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4739,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1363,Z5502,Z1363,Z1363⟩,⟨(R u49 Z2547 49),(R Z6380 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3399,(R Z7133 u98 98),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4870 u38 38) u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5792 u38 38) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 Z2840 127),(R Z6587 u99 99),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3619,(R Z7398 u88 88),Z3619,Z3619⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z5026 u38 38) u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2095,Z6036,Z2095,Z2095⟩,⟨(R u127 Z3057 127),(R (R (R Z6796 u68 68) u88 88) u98 98),(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨Z3858,(R Z7596 u98 98),Z3858,Z3858⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3864,Z7632,(R u1 Z8 1)⟩,⟨(R u79 Z787 79),Z5044,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2128,Z6050,Z2128,Z2128⟩,⟨Z3071,(R (R Z6804 u68 68) u88 88),Z3071,Z3071⟩⟩,⟨⟨Z249,(R Z4282 u86 86),Z249,Z249⟩,⟨Z1135,(R (R (R Z5354 u38 38) u86 86) u102 102),Z1135,Z1135⟩,⟨(R u42 Z2367 42),Z6186,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u63 Z3239 63),Z6969,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u26 Z473 26),Z4746,(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1370,Z5507,Z1370,Z1370⟩,⟨(R u113 Z2572 113),(R Z6393 u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3439,(R Z7143 u99 99),Z3439,Z3439⟩⟩,⟨⟨Z671,(R (R Z4875 u38 38) u102 102),Z671,Z671⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5804 u38 38) u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 Z2850 127),(R Z6596 u99 99),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3639,(R Z7407 u88 88),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3974,(R (R Z7740 u98 98) u99 99),(R u1 Z36 1)⟩,⟨Z864,Z5089,Z864,Z864⟩,⟨(R (R u42 Z2159 42) u44 44),(R Z6090 u116 116),(R (R u42 Z2159 42) u44 44),(R (R u42 Z2159 42) u44 44)⟩,⟨Z3124,(R Z6870 u68 68),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z308 15),Z4428,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1190,(R (R (R Z5385 u38 38) u86 86) u102 102),Z1190,Z1190⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6228,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3260 127),(R Z7034 u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4767,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1401,(R (R Z5624 u38 38) u102 102),Z1401,Z1401⟩,⟨(R (R Z2671 u20 20) u36 36),Z6442,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3491,(R Z7199 u116 116),Z3491,Z3491⟩⟩,⟨⟨Z710,(R (R Z4912 u38 38) u102 102),Z710,Z710⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5835,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u104 Z2899 104),Z6672,(R u104 Z2899 104),(R u104 Z2899 104)⟩,⟨Z3688,Z7485,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4049,Z7839,(R u1 Z90 1)⟩,⟨(R (R u84 (R Z1017 u68 68) 84) u88 88),(R (R Z5159 u38 38) u102 102),(R (R u84 (R Z1017 u68 68) 84) u88 88),(R (R u84 (R Z1017 u68 68) 84) u88 88)⟩,⟨(R u108 (R u100 Z2288 100) 108),Z6118,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R u127 Z3166 127),(R Z6898 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z354,Z4544,Z354,Z354⟩,⟨Z1261,(R Z5412 u86 86),Z1261,Z1261⟩,⟨(R u108 (R u104 Z2498 104) 108),Z6298,(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨(R u127 Z3293 127),Z7067,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z582,Z4809,Z582,Z582⟩,⟨(R Z1443 u90 90),Z5696,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u113 Z2745 113),Z6487,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3542,Z7226,Z3542,Z3542⟩⟩,⟨⟨(R u15 Z735 15),(R Z4950 u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1919 u102 102),(R Z5962 u68 68),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2958 113),(R (R Z6717 u68 68) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3760,(R Z7511 u88 88),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4176,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1072 u86 86),(R (R (R Z5318 u38 38) u86 86) u102 102),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2341,Z6156,Z2341,Z2341⟩,⟨Z3214,Z6934,Z3214,Z3214⟩⟩,⟨⟨(R u1 Z423 1),Z4708,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u26 Z1302 26),Z5460,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u113 Z2535 113),(R (R Z6361 u88 88) u98 98),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3328,(R Z7098 u99 99),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z621 15),Z4846,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u94 Z1529 94),Z5740,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R Z2801 u86 86),(R (R Z6559 u98 98) u116 116),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3579,(R Z7291 u116 116),Z3579,Z3579⟩⟩,⟨⟨(R u79 Z754 79),Z4999,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u104 (R u100 Z2063 100) 104),(R (R Z6019 u68 68) u116 116),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨Z3018,(R Z6751 u68 68),Z3018,Z3018⟩,⟨Z3813,(R Z7553 u88 88),Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3873,(R Z7650 u98 98),(R u65 Z20 65)⟩,⟨(R u79 Z792 79),Z5053,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z2134 u106 106),Z6056,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z3094 u44 44),(R (R Z6819 u68 68) u98 98),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4297 u86 86),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1167,(R Z5361 u86 86),Z1167,Z1167⟩,⟨Z2384,(R Z6196 u98 98),Z2384,Z2384⟩,⟨(R u127 Z3248 127),(R Z6979 u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z496,Z4750,Z496,Z496⟩,⟨Z1381,Z5595,Z1381,Z1381⟩,⟨Z2594,(R Z6400 u88 88),Z2594,Z2594⟩,⟨Z3454,Z7162,Z3454,Z3454⟩⟩,⟨⟨Z693,Z4895,Z693,Z693⟩,⟨(R Z1628 u30 30),(R (R Z5809 u38 38) u102 102),(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨Z2860,Z6615,Z2860,Z2860⟩,⟨Z3645,Z7421,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3998,(R (R Z7763 u98 98) u116 116),(R u1 Z40 1)⟩,⟨Z917,Z5098,Z917,Z917⟩,⟨(R Z2214 u44 44),Z6095,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3137 63),(R Z6880 u68 68),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4460,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1197,(R (R (R Z5389 u38 38) u86 86) u102 102),Z1197,Z1197⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6242,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3265 63),(R Z7039 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4788 u86 86),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u26 Z1410 26),Z5647,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u49 Z2706 49),Z6448,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3500,(R Z7203 u88 88),Z3500,Z3500⟩⟩,⟨⟨(R u94 Z714 94),Z4919,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R Z1786 u36 36),Z5859,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2921 49),Z6696,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3716,(R (R Z7491 u88 88) u98 98),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4060 u86 86),Z7851,(R u65 Z126 65)⟩,⟨(R (R (R u84 (R Z1022 u68 68) 84) u88 88) u116 116),(R (R Z5163 u38 38) u102 102),(R (R (R u84 (R Z1022 u68 68) 84) u88 88) u116 116),(R (R (R u84 (R Z1022 u68 68) 84) u88 88) u116 116)⟩,⟨Z2303,(R Z6131 u98 98),Z2303,Z2303⟩,⟨Z3194,(R Z6903 u88 88),Z3194,Z3194⟩⟩,⟨⟨Z365,(R (R Z4606 u38 38) u102 102),Z365,Z365⟩,⟨Z1280,(R Z5416 u86 86),Z1280,Z1280⟩,⟨(R u49 Z2520 49),(R Z6316 u99 99),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3298 127),Z7081,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R Z589 u44 44),Z4826,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1467,Z5706,Z1467,Z1467⟩,⟨Z2757,(R (R Z6534 u98 98) u99 99),Z2757,Z2757⟩,⟨Z3550,(R (R Z7254 u98 98) u116 116),Z3550,Z3550⟩⟩,⟨⟨(R u79 Z742 79),Z4955,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1977,(R Z5970 u68 68),Z1977,Z1977⟩,⟨(R u42 Z2977 42),(R Z6731 u68 68),(R u42 Z2977 42),(R u42 Z2977 42)⟩,⟨Z3764,(R (R Z7527 u88 88) u98 98),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4256 u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1079,(R Z5326 u86 86),Z1079,Z1079⟩,⟨Z2345,Z6162,Z2345,Z2345⟩,⟨(R u94 Z3218 94),Z6944,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u65 Z437 65),Z4724,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R u26 Z1309 26) u30 30),(R (R Z5477 u38 38) u102 102),(R (R u26 Z1309 26) u30 30),(R (R u26 Z1309 26) u30 30)⟩,⟨(R u113 Z2540 113),(R (R Z6366 u88 88) u99 99),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3359,Z7106,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z634 15),Z4851,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u94 (R (R Z1547 u86 86) u90 90) 94),Z5747,(R u94 (R (R Z1547 u86 86) u90 90) 94),(R u94 (R (R Z1547 u86 86) u90 90) 94)⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z6564 u98 98),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,⟨Z3595,(R (R Z7317 u88 88) u116 116),Z3595,Z3595⟩⟩,⟨⟨(R u15 Z759 15),Z5008,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u104 (R u100 Z2074 100) 104),(R Z6026 u68 68),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u63 Z3035 63),(R Z6763 u68 68),(R u63 Z3035 63),(R u63 Z3035 63)⟩,⟨Z3827,(R (R Z7561 u88 88) u116 116),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3879,Z7677,(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z5073 u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u42 Z2143 42),(R Z6066 u99 99),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u108 Z3100 108),(R Z6828 u68 68),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z284,(R Z4304 u86 86),Z284,Z284⟩,⟨(R Z1176 u88 88),(R Z5367 u86 86),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2397 u106 106),Z6202,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3252 127),(R Z6999 u98 98),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z4756,(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1390,Z5604,Z1390,Z1390⟩,⟨(R u113 Z2633 113),(R Z6412 u98 98),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3460,(R Z7170 u116 116),Z3460,Z3460⟩⟩,⟨⟨(R Z697 u30 30),Z4900,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u94 Z1644 94),(R (R Z5813 u38 38) u102 102),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨Z2877,Z6624,Z2877,Z2877⟩,⟨Z3663,Z7432,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4007,(R (R Z7767 u98 98) u116 116),(R u1 Z44 1)⟩,⟨(R Z941 u20 20),Z5116,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2241 u99 99),Z6102,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u127 Z3151 127),Z6884,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4512,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1205 u20 20),(R Z5404 u86 86),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2477 u44 44),(R Z6260 u99 99),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3269 63),Z7049,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4795 u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1427,Z5652,Z1427,Z1427⟩,⟨(R u113 Z2727 113),(R Z6458 u99 99),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3517,(R Z7211 u88 88),Z3517,Z3517⟩⟩,⟨⟨Z719,(R Z4940 u86 86),Z719,Z719⟩,⟨Z1871,Z5871,Z1871,Z1871⟩,⟨(R u113 Z2940 113),(R Z6703 u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3724,(R Z7500 u88 88),Z3724,Z3724⟩⟩⟩,⟨⟨⟨Z152,Z4108,Z152,Z152⟩,⟨Z1038,Z5187,Z1038,Z1038⟩,⟨Z2326,(R Z6136 u99 99),Z2326,Z2326⟩,⟨(R Z3201 u30 30),Z6913,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R Z378 u40 40),(R (R Z4617 u38 38) u102 102),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨(R Z1286 u90 90),Z5439,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u113 Z2527 113),Z6336,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3317,(R (R Z7086 u88 88) u99 99),Z3317,Z3317⟩⟩,⟨⟨(R u108 Z595 108),Z4832,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R Z1471 u30 30),(R (R Z5721 u38 38) u102 102),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2775,(R Z6539 u98 98),Z2775,Z2775⟩,⟨Z3564,(R Z7264 u99 99),Z3564,Z3564⟩⟩,⟨⟨(R u79 Z746 79),Z4965,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z2002 u40 40),(R (R Z5990 u68 68) u98 98),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2992,(R (R Z6738 u68 68) u98 98),Z2992,Z2992⟩,⟨Z3774,(R (R Z7531 u88 88) u99 99),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4267 u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1086,(R Z5344 u86 86),Z1086,Z1086⟩,⟨Z2351,Z6168,Z2351,Z2351⟩,⟨(R u94 Z3222 94),(R (R Z6949 u88 88) u98 98),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4735 u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R u26 Z1314 26) u30 30),Z5484,(R (R u26 Z1314 26) u30 30),(R (R u26 Z1314 26) u30 30)⟩,⟨(R u49 Z2544 49),(R Z6372 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3380,Z7116,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z647 79),Z4856,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u94 (R (R Z1552 u86 86) u90 90) 94),Z5751,(R u94 (R (R Z1552 u86 86) u90 90) 94),(R u94 (R (R Z1552 u86 86) u90 90) 94)⟩,⟨(R u63 Z2826 63),(R Z6572 u99 99),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3615,(R Z7361 u98 98),Z3615,Z3615⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z5021 u38 38) u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u42 Z2084 42),Z6032,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u127 Z3050 127),(R Z6791 u68 68),(R u127 Z3050 127),(R u127 Z3050 127)⟩,⟨Z3831,(R (R Z7565 u88 88) u116 116),Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3883,Z7687,(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z5084 u86 86),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u42 Z2153 42),Z6079,(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨Z3110,(R (R Z6846 u68 68) u98 98),Z3110,Z3110⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z4311 u86 86),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1181,(R Z5371 u86 86),Z1181,Z1181⟩,⟨Z2401,Z6218,Z2401,Z2401⟩,⟨(R u127 Z3256 127),(R Z7013 u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z513 15),Z4763,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u26 Z1395 26),(R (R Z5619 u38 38) u102 102),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2658,Z6428,Z2658,Z2658⟩,⟨Z3465,Z7190,Z3465,Z3465⟩⟩,⟨⟨(R u94 Z705 94),(R Z4905 u86 86),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5823,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2883 u40 40),(R Z6664 u116 116),(R Z2883 u40 40),(R Z2883 u40 40)⟩,⟨Z3680,(R Z7451 u98 98),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4038,Z7814,(R u65 Z69 65)⟩,⟨(R u84 Z951 84),(R (R Z5139 u38 38) u102 102),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u108 (R u100 Z2276 100) 108),Z6112,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u127 Z3162 127),Z6889,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4520 u38 38) u102 102),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u26 Z1239 26),(R Z5408 u86 86),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨(R u108 Z2492 108),Z6290,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u63 Z3273 63),(R Z7054 u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z565,Z4800,Z565,Z565⟩,⟨(R u84 Z1437 84),(R (R Z5676 u38 38) u102 102),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u113 Z2738 113),Z6479,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3530,(R Z7217 u98 98),Z3530,Z3530⟩⟩,⟨⟨(R u15 Z730 15),(R Z4946 u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1896 u38 38),(R Z5955 u68 68),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2952 113),Z6712,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3745,(R Z7506 u88 88),Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z4128 u86 86),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1063,Z5192,Z1063,Z1063⟩,⟨Z2331,Z6147,Z2331,Z2331⟩,⟨(R u94 Z3210 94),Z6917,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u1 Z411 1),Z4684,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u26 Z1292 26),Z5450,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u113 Z2531 113),Z6348,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3321,(R (R Z7092 u88 88) u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u108 Z610 108),Z4837,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u94 Z1481 94),Z5728,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R Z2779 u38 38),(R Z6548 u98 98),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3572,Z7282,Z3572,Z3572⟩⟩,⟨⟨(R u79 Z750 79),Z4988,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2019,(R (R Z5996 u68 68) u99 99),Z2019,Z2019⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z6746 u68 68),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩,⟨Z3799,(R (R Z7537 u88 88) u99 99),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4272 u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1095,(R Z5349 u86 86),Z1095,Z1095⟩,⟨Z2358,(R Z6177 u88 88),Z2358,Z2358⟩,⟨(R u63 Z3234 63),(R (R Z6956 u88 88) u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z455,Z4740,Z455,Z455⟩,⟨Z1364,Z5503,Z1364,Z1364⟩,⟨(R u49 Z2548 49),(R Z6387 u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3432,(R (R Z7134 u98 98) u116 116),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4871 u38 38) u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5794 u38 38) u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 Z2841 127),(R (R Z6590 u99 99) u116 116),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3620,(R Z7399 u88 88),Z3620,Z3620⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z5027 u38 38) u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2096,Z6038,Z2096,Z2096⟩,⟨(R u127 Z3061 127),(R (R Z6798 u68 68) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨Z3859,(R Z7604 u99 99),Z3859,Z3859⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3866,(R (R Z7643 u98 98) u99 99),(R u1 Z14 1)⟩,⟨(R u79 Z788 79),Z5048,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z2130 u106 106),Z6052,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3086,(R (R Z6805 u68 68) u88 88),Z3086,Z3086⟩⟩,⟨⟨Z258,(R Z4284 u86 86),Z258,Z258⟩,⟨Z1153,(R Z5357 u86 86),Z1153,Z1153⟩,⟨(R Z2372 u38 38),Z6188,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u63 Z3242 63),Z6970,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u42 (R u26 Z475 26) 42),Z4747,(R u42 (R u26 Z475 26) 42),(R u42 (R u26 Z475 26) 42)⟩,⟨Z1371,Z5508,Z1371,Z1371⟩,⟨(R u113 Z2574 113),(R Z6394 u88 88),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3445,(R Z7144 u99 99),Z3445,Z3445⟩⟩,⟨⟨Z680,Z4879,Z680,Z680⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5806 u38 38) u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 Z2852 127),(R Z6598 u99 99),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3641,(R (R Z7408 u88 88) u116 116),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3976,(R Z7755 u98 98),(R u1 Z37 1)⟩,⟨(R Z887 u20 20),Z5090,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R u42 Z2162 42) u44 44),(R Z6091 u116 116),(R (R u42 Z2162 42) u44 44),(R (R u42 Z2162 42) u44 44)⟩,⟨(R u63 Z3125 63),(R Z6873 u68 68),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4436 u38 38) u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1191,(R (R (R Z5386 u38 38) u86 86) u102 102),Z1191,Z1191⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6230,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3261 127),(R Z7035 u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4784 u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1404,Z5639,Z1404,Z1404⟩,⟨(R (R Z2672 u20 20) u36 36),Z6444,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3495,Z7200,Z3495,Z3495⟩⟩,⟨⟨(R u94 Z711 94),Z4916,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5837,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z6691 u116 116),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,⟨Z3699,(R Z7486 u116 116),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4051,(R Z7841 u116 116),(R u1 Z91 1)⟩,⟨(R (R (R u84 Z1018 84) u88 88) u116 116),(R (R Z5160 u38 38) u102 102),(R (R (R u84 Z1018 84) u88 88) u116 116),(R (R (R u84 Z1018 84) u88 88) u116 116)⟩,⟨(R u108 (R Z2291 u106 106) 108),Z6120,(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨Z3175,Z6899,Z3175,Z3175⟩⟩,⟨⟨Z356,(R (R Z4592 u38 38) u102 102),Z356,Z356⟩,⟨Z1273,(R Z5413 u86 86),Z1273,Z1273⟩,⟨(R u49 Z2509 49),(R Z6310 u98 98),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3294 127),(R Z7068 u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z586,Z4810,Z586,Z586⟩,⟨Z1447,Z5702,Z1447,Z1447⟩,⟨Z2750,Z6488,Z2750,Z2750⟩,⟨Z3543,Z7237,Z3543,Z3543⟩⟩,⟨⟨(R u15 Z736 15),(R Z4951 u86 86),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R Z1920 u102 102),(R Z5963 u68 68),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2961,(R (R Z6728 u68 68) u116 116),Z2961,Z2961⟩,⟨Z3761,(R (R (R Z7522 u88 88) u98 98) u99 99),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4184,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1074 u86 86),(R Z5323 u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2342,(R Z6158 u116 116),Z2342,Z2342⟩,⟨Z3215,(R Z6936 u98 98),Z3215,Z3215⟩⟩,⟨⟨(R u1 Z424 1),Z4712,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u26 Z1303 26),Z5461,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u113 Z2536 113),(R (R Z6362 u88 88) u98 98),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3351,Z7101,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z622 15),Z4847,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u94 Z1530 94),Z5742,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R (R Z2802 u86 86) u102 102),(R (R Z6560 u98 98) u116 116),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3589,Z7292,Z3589,Z3589⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z5003 u38 38) u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u104 Z2064 104),(R Z6021 u68 68),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u63 Z3019 63),(R (R Z6754 u68 68) u98 98),(R u63 Z3019 63),(R u63 Z3019 63)⟩,⟨Z3816,(R (R Z7554 u88 88) u116 116),Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3874,(R Z7651 u98 98),(R u65 Z21 65)⟩,⟨(R u79 Z793 79),Z5054,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2135,(R Z6062 u98 98),Z2135,Z2135⟩,⟨(R Z3095 u44 44),(R Z6825 u68 68),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4298 u86 86),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1168,(R Z5362 u86 86),Z1168,Z1168⟩,⟨Z2390,(R Z6198 u99 99),Z2390,Z2390⟩,⟨(R u127 Z3249 127),Z6980,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z506 u90 90),(R Z4752 u86 86),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1382,(R (R Z5599 u38 38) u102 102),Z1382,Z1382⟩,⟨(R u49 Z2597 49),Z6404,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3455,(R Z7167 u116 116),Z3455,Z3455⟩⟩,⟨⟨(R Z694 u30 30),Z4897,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R Z1629 u30 30),(R (R Z5810 u38 38) u102 102),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2870,Z6616,Z2870,Z2870⟩,⟨Z3649,(R Z7424 u98 98),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4000,(R Z7764 u98 98),(R u1 Z41 1)⟩,⟨Z934,Z5099,Z934,Z934⟩,⟨(R u108 Z2218 108),Z6096,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u63 Z3139 63),(R (R Z6881 u68 68) u116 116),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z328 79),Z4468,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1198,(R Z5393 u86 86),Z1198,Z1198⟩,⟨Z2454,Z6246,Z2454,Z2454⟩,⟨(R u63 Z3266 63),(R Z7043 u98 98),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z545 79),(R (R (R Z4790 u38 38) u86 86) u102 102),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1413,Z5648,Z1413,Z1413⟩,⟨(R u49 Z2707 49),(R Z6454 u98 98),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3501,(R (R Z7205 u88 88) u98 98),Z3501,Z3501⟩⟩,⟨⟨Z715,Z4920,Z715,Z715⟩,⟨(R Z1787 u36 36),Z5867,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2927 49),Z6697,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3718,(R Z7497 u88 88),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4080,(R Z7852 u116 116),(R u65 Z128 65)⟩,⟨Z1023,(R (R Z5164 u38 38) u102 102),Z1023,Z1023⟩,⟨Z2313,(R Z6132 u98 98),Z2313,Z2313⟩,⟨Z3198,Z6905,Z3198,Z3198⟩⟩,⟨⟨Z367,(R (R Z4608 u38 38) u102 102),Z367,Z367⟩,⟨(R Z1282 u90 90),(R Z5417 u86 86),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u49 Z2524 49),Z6320,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3299 127),(R Z7082 u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R Z590 u44 44),Z4827,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1468 u30 30),(R (R Z5717 u38 38) u102 102),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨Z2764,(R (R Z6535 u98 98) u99 99),Z2764,Z2764⟩,⟨Z3551,(R Z7255 u98 98),Z3551,Z3551⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4957 u38 38) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1989,(R (R Z5974 u68 68) u88 88),Z1989,Z1989⟩,⟨(R u26 Z2978 26),(R Z6733 u68 68),(R u26 Z2978 26),(R u26 Z2978 26)⟩,⟨Z3765,(R (R (R Z7528 u88 88) u98 98) u116 116),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4262 u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1080,(R Z5340 u86 86),Z1080,Z1080⟩,⟨Z2347,Z6163,Z2347,Z2347⟩,⟨(R u94 Z3219 94),Z6945,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u65 Z440 65),Z4728,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R u26 Z1310 26) u30 30),(R (R Z5478 u38 38) u102 102),(R (R u26 Z1310 26) u30 30),(R (R u26 Z1310 26) u30 30)⟩,⟨Z2541,(R (R Z6368 u88 88) u99 99),Z2541,Z2541⟩,⟨Z3372,(R Z7108 u98 98),Z3372,Z3372⟩⟩,⟨⟨Z643,Z4853,Z643,Z643⟩,⟨(R u94 (R (R Z1548 u86 86) u90 90) 94),Z5748,(R u94 (R (R Z1548 u86 86) u90 90) 94),(R u94 (R (R Z1548 u86 86) u90 90) 94)⟩,⟨Z2806,(R Z6566 u98 98),Z2806,Z2806⟩,⟨Z3596,(R Z7318 u88 88),Z3596,Z3596⟩⟩,⟨⟨(R u15 Z760 15),Z5009,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 (R u100 Z2075 100) 104),(R Z6028 u68 68),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u63 Z3037 63),(R Z6777 u68 68),(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z3828,(R Z7562 u88 88),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3880,Z7683,(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5075 u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u42 Z2144 42),(R Z6067 u99 99),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨Z3101,(R (R Z6842 u68 68) u98 98),Z3101,Z3101⟩⟩,⟨⟨(R Z294 u86 86),(R Z4306 u86 86),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R Z1177 u88 88),(R Z5368 u86 86),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2398 u102 102),Z6204,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3253 127),(R Z7000 u98 98),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4757,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1392,Z5605,Z1392,Z1392⟩,⟨(R u113 Z2635 113),(R Z6414 u99 99),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3462,(R Z7171 u116 116),Z3462,Z3462⟩⟩,⟨⟨Z702,Z4901,Z702,Z702⟩,⟨(R u94 Z1645 94),(R (R Z5814 u38 38) u102 102),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R Z2880 u40 40),Z6659,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3665,Z7433,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4008,(R Z7768 u98 98),(R u1 Z45 1)⟩,⟨(R u84 Z948 84),(R (R Z5118 u38 38) u102 102),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u108 (R u100 Z2273 100) 108),Z6104,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R u127 Z3152 127),Z6885,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4517 u38 38) u102 102),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1207 u20 20),(R Z5405 u86 86),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2478 u40 40),Z6272,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3270 63),(R Z7050 u116 116),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4796 u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u84 Z1428 84),(R (R Z5654 u38 38) u102 102),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u113 Z2731 113),(R Z6459 u99 99),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3519,(R (R Z7212 u88 88) u116 116),Z3519,Z3519⟩⟩,⟨⟨(R u15 Z726 15),(R Z4941 u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1892 u38 38),Z5872,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2943 113),(R Z6706 u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3733,(R (R Z7502 u88 88) u98 98),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4110,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1044,Z5188,Z1044,Z1044⟩,⟨Z2327,Z6139,Z2327,Z2327⟩,⟨(R Z3203 u30 30),(R Z6914 u116 116),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u104 Z383 104),(R (R Z4620 u38 38) u102 102),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1287,Z5440,Z1287,Z1287⟩,⟨(R u113 Z2528 113),(R Z6338 u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3318,(R Z7087 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u108 Z601 108),Z4834,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u94 Z1478 94),(R (R Z5722 u38 38) u102 102),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R Z2776 u38 38),(R Z6540 u98 98),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3566,(R Z7269 u116 116),Z3566,Z3566⟩⟩,⟨⟨(R u79 Z747 79),Z4980,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 Z2006 104),(R (R Z5991 u68 68) u98 98),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z3002,(R Z6742 u68 68),Z3002,Z3002⟩,⟨Z3793,(R (R Z7533 u88 88) u99 99),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4269 u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1088,(R Z5346 u86 86),Z1088,Z1088⟩,⟨Z2352,Z6170,Z2352,Z2352⟩,⟨(R u94 Z3223 94),(R (R Z6950 u88 88) u99 99),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u65 Z449 65),Z4736,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1341,Z5486,Z1341,Z1341⟩,⟨(R u49 Z2545 49),(R Z6378 u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3395,Z7117,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z648 79),Z4857,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1553,Z5752,Z1553,Z1553⟩,⟨(R u127 Z2834 127),(R Z6579 u99 99),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3616,Z7387,Z3616,Z3616⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z5024 u38 38) u102 102),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u42 Z2086 42),Z6034,(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨(R u127 Z3051 127),(R Z6792 u68 68),(R u127 Z3051 127),(R u127 Z3051 127)⟩,⟨Z3832,(R Z7566 u88 88),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3884,(R (R Z7733 u98 98) u99 99),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5085 u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u42 Z2154 42),Z6080,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u108 Z3113 108),(R (R Z6847 u68 68) u98 98),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R Z4336 u38 38) u102 102),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1184,(R Z5372 u86 86),Z1184,Z1184⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6220,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3257 127),Z7014,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z517 15),Z4764,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u26 Z1397 26),(R (R Z5621 u38 38) u102 102),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R Z2668 u36 36),Z6434,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3467,(R Z7192 u98 98),Z3467,Z3467⟩⟩,⟨⟨(R u94 Z707 94),Z4908,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5828,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2884 u40 40),Z6667,(R Z2884 u40 40),(R Z2884 u40 40)⟩,⟨Z3683,(R Z7452 u98 98),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),Z4040,(R Z7815 u116 116),(R (R Z87 u68 68) u98 98)⟩,⟨(R u84 Z952 84),Z5144,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u108 (R u100 Z2277 100) 108),(R Z6114 u88 88),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u127 Z3163 127),(R Z6891 u98 98),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4537,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u26 Z1242 26),(R Z5409 u86 86),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨(R u108 Z2493 108),Z6292,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u63 Z3274 63),(R Z7058 u98 98),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z567,Z4801,Z567,Z567⟩,⟨(R u84 Z1438 84),(R (R Z5677 u38 38) u102 102),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u113 Z2739 113),Z6480,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3536,(R Z7218 u99 99),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z731 15),(R Z4947 u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1897,(R Z5956 u68 68),Z1897,Z1897⟩,⟨(R u113 Z2953 113),(R Z6713 u68 68),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3756,(R Z7508 u88 88),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z4140,(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨Z1064,(R Z5314 u86 86),Z1064,Z1064⟩,⟨Z2338,Z6148,Z2338,Z2338⟩,⟨Z3211,Z6930,Z3211,Z3211⟩⟩,⟨⟨(R u1 Z414 1),Z4692,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u26 Z1296 26),Z5451,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u113 Z2532 113),(R Z6350 u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3325,(R Z7093 u88 88),Z3325,Z3325⟩⟩,⟨⟨(R Z612 u68 68),Z4838,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R u94 Z1482 94),Z5729,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨Z2781,(R Z6555 u98 98),Z2781,Z2781⟩,⟨Z3574,Z7288,Z3574,Z3574⟩⟩,⟨⟨(R u79 Z751 79),Z4989,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z2029 u99 99),(R Z6008 u68 68),(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z6747 u68 68),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩,⟨Z3800,(R (R Z7538 u88 88) u99 99),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R (R Z4277 u38 38) u86 86) u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1101 u30 30),(R Z5350 u86 86),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u42 Z2360 42),(R Z6178 u88 88),(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u63 Z3235 63),(R Z6957 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z459,(R (R Z4742 u38 38) u102 102),Z459,Z459⟩,⟨Z1366,Z5504,Z1366,Z1366⟩,⟨(R u49 Z2549 49),(R Z6388 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3433,(R Z7135 u98 98),Z3433,Z3433⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4872 u38 38) u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5795 u38 38) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 Z2846 127),(R (R Z6591 u99 99) u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3632,(R (R Z7401 u88 88) u98 98),Z3632,Z3632⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z5028 u38 38) u102 102),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2109,Z6044,Z2109,Z2109⟩,⟨(R u127 Z3062 127),(R (R Z6800 u68 68) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨Z3860,Z7622,Z3860,Z3860⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35566 ok35566)
