import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private def s37035 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490077) (lf 945863679390810160) (lf 57349)) (node (lf 1319055) (lf 9298239960631389061144) (lf 1319055) (lf 1319055)) (node (lf 14564335753) (lf 1004396184787566604) (lf 14564335753) (lf 14564335753)) (node (lf 16577781927) (lf 828743704423596040) (lf 16577781927) (lf 16577781927))) (node (node (lf 5033271307) (lf 3293523) (lf 1098987173346590780) (lf 5033271307)) (node (lf 102266259726474) (lf 963870381587218476) (lf 102266259726474) (lf 102266259726474)) (node (lf 8781650092566125297806) (lf 134155385077780) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175194319) (lf 6936642381429482881036) (lf 16175194319) (lf 16175194319))) (node (node (lf 14161240211) (lf 702645109250031640) (lf 14161240211) (lf 14161240211)) (node (lf 100617327796375) (lf 8043744282121173909550) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061571270) (lf 134152364744754) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577781943) (lf 6936741465019331723284) (lf 16577781943) (lf 16577781943))) (node (node (lf 7969822190145161576584) (lf 702645107706527768) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 138551351550108) (lf 8855419053356566134862) (lf 138551351550108) (lf 138551351550108)) (node (lf 1826911) (lf 1004417079669555274) (lf 1826911) (lf 1826911)) (node (lf 1139548160517701820) (lf 972878685722574886) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1597587) (lf 3408175) (lf 1044949469739221040) (lf 1597587)) (node (lf 4362346525) (lf 7895990175650529263644) (lf 4362346525) (lf 4362346525)) (node (lf 13893197963) (lf 936825694683004940) (lf 13893197963) (lf 13893197963)) (node (lf 16175145189) (lf 101164196954120) (lf 16175145189) (lf 16175145189))) (node (node (lf 1946263557) (lf 3473761) (lf 8707809066472044118084) (lf 1946263557)) (node (lf 11068532865973856059404) (lf 981890277923356716) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 16175079633) (lf 882810541734133802) (lf 16175079633) (lf 16175079633)) (node (lf 111225898279995991999184944) (lf 7231889365801174908940) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 83572884127876) (lf 107214061027372) (lf 83572884127876) (lf 83572884127876)) (node (lf 1116998273120780440) (lf 8265006136212335362102) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 12691900407449987498008) (lf 127556168122472) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 136905775325369) (lf 846777894948012052) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12550627467) (lf 927825091356885016) (lf 12550627467) (lf 12550627467)) (node (lf 869299194305118368) (lf 9150593986731289870426) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 123709890961617) (lf 1044949469739343952) (lf 123709890961617) (lf 123709890961617)) (node (lf 2023663) (lf 882798990016774186) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1220741) (lf 3506491) (lf 1098986073163857970) (lf 1220741)) (node (lf 352291) (lf 8855301932278463594524) (lf 352291) (lf 352291)) (node (lf 15906513093) (lf 1004393986301149204) (lf 15906513093) (lf 15906513093)) (node (lf 15906726091) (lf 945857085945036808) (lf 15906726091) (lf 15906726091))) (node (node (lf 13892968591) (lf 3244397) (lf 7969939310119389642832) (lf 13892968591)) (node (lf 4362477615) (lf 1080983764853276716) (lf 4362477615) (lf 4362477615)) (node (lf 1089988771729391762) (lf 122608700391472) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16443662547) (lf 846777894411141132) (lf 16443662547) (lf 16443662547))) (node (node (lf 14429642899) (lf 131948912074796) (lf 14429642899) (lf 14429642899)) (node (lf 9224227824150620029082) (lf 8265069188806141919290) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 104576584825608357357961242) (lf 891820491177246788) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599027) (lf 1098981673104015380) (lf 16980599027) (lf 16980599027))) (node (node (lf 103914386186389) (lf 9297942723055982067736) (lf 103914386186389) (lf 103914386186389)) (node (lf 1613957) (lf 860280996443275272) (lf 1613957) (lf 1613957)) (node (lf 1990887) (lf 990910671653404760) (lf 1990887) (lf 1990887)) (node (lf 3162371) (lf 8707746001783609655338) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13356032135) (lf 3227975) (lf 972891881070067792) (lf 13356032135)) (node (lf 12416508041) (lf 9298167905236374257692) (lf 12416508041) (lf 12416508041)) (node (lf 44535523139655) (lf 1004417076045676564) (lf 44535523139655) (lf 44535523139655)) (node (lf 139104396091627) (lf 7969930263337716285448) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10035389090458612383752) (lf 3187075) (lf 1099005867192025180) (lf 10035389090458612383752)) (node (lf 133053390700723) (lf 7600896323561772761134) (lf 133053390700723) (lf 133053390700723)) (node (lf 1761367) (lf 129749620351024) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 1098986070613721100) (lf 2023543) (lf 2023543))) (node (node (lf 101715094462613) (lf 1116988373152940067) (lf 101715094462613) (lf 101715094462613)) (node (lf 35738221912093) (lf 8265105220901695832128) (lf 35738221912093) (lf 35738221912093)) (node (lf 68725718605853) (lf 134153572704324) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672121417788) (lf 8707836061681529323540) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 8117414155484147122316) (lf 8265069170114444247064) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 14564253893) (lf 1004417075240370184) (lf 14564253893) (lf 14564253893)) (node (lf 16443547845) (lf 134156257165407) (lf 16443547845) (lf 16443547845)) (node (lf 3244301) (lf 120958627840048) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 548869) (lf 3490079) (lf 1062957271447273520) (lf 548869)) (node (lf 1269903) (lf 864776894657429532) (lf 1269903) (lf 1269903)) (node (lf 972891882010476680) (lf 105015709630476) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 66528037642343) (lf 8117233999950018412552) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 9597722763) (lf 3408215) (lf 1098992670904811580) (lf 9597722763)) (node (lf 1053944579064422538) (lf 1116992771199516716) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 62128917192783) (lf 122607895887910) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040911055) (lf 8117234002149041668108) (lf 16040911055) (lf 16040911055))) (node (node (lf 1946329107) (lf 878297595049787416) (lf 1946329107) (lf 1946329107)) (node (lf 9076653869361651826838) (lf 9298122879135705120814) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798001593970114710) (lf 107764958822468) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528440295513) (lf 846758097833033748) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 3959660571) (lf 7084252369413516525592) (lf 3959660571) (lf 3959660571)) (node (lf 516143) (lf 9298167932724164952142) (lf 516143) (lf 516143)) (node (lf 778319) (lf 1044957722653294666) (lf 778319) (lf 778319)) (node (lf 1056879) (lf 1098981674311974950) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1409359877) (lf 3375413) (lf 990907372917112880) (lf 1409359877)) (node (lf 6509830169) (lf 9150368772665060474908) (lf 6509830169) (lf 6509830169)) (node (lf 8634058124478159274122) (lf 972854491702034444) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16712081641) (lf 909801896485978120) (lf 16712081641) (lf 16712081641))) (node (node (lf 10537246853) (lf 3162467) (lf 1098997069488259140) (lf 10537246853)) (node (lf 91277957943850287122137102) (lf 1135012667535654956) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5839151123) (lf 972882534281707562) (lf 5839151123) (lf 5839151123)) (node (lf 111225898279994892218925104) (lf 101164465389580) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 1677910035) (lf 105557411594275) (lf 1677910035) (lf 1677910035)) (node (lf 94902964506261946789871642) (lf 8265105215404137693238) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 16711885015) (lf 16376070239) (lf 16711885015) (lf 16711885015)) (node (lf 1121531563521933528) (lf 936849887495585812) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1286173) (lf 1080947480969183256) (lf 1286173) (lf 1286173)) (node (lf 106115624272032) (lf 9150666047623862812768) (lf 106115624272032) (lf 106115624272032)) (node (lf 1013431976714764448) (lf 1062972121565462608) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 1958079) (lf 134151827488810) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1543577607) (lf 3440961) (lf 1099005864373452850) (lf 1543577607)) (node (lf 1368103) (lf 8043708243428550230044) (lf 1368103) (lf 1368103)) (node (lf 15906513037) (lf 101165002383380) (lf 15906513037) (lf 15906513037)) (node (lf 16846250187) (lf 1062950676256882696) (lf 16846250187) (lf 16846250187))) (node (node (lf 3288457225) (lf 3441009) (lf 1099005866386718800) (lf 3288457225)) (node (lf 62126769446957) (lf 1117015860944044076) (lf 62126769446957) (lf 62126769446957)) (node (lf 5973368901) (lf 122609103093808) (lf 5973368901) (lf 5973368901)) (node (lf 16846315731) (lf 990893082487259148) (lf 16846315731) (lf 16846315731))) (node (node (lf 7896026202252887867526) (lf 136352529055788) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4362575931) (lf 9150548933142830039098) (lf 4362575931) (lf 4362575931)) (node (lf 120410684874907) (lf 936856481008582724) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846315739) (lf 8707754996888236507156) (lf 16846315739) (lf 16846315739))) (node (node (lf 103914654638229) (lf 7084387477402337886232) (lf 103914654638229) (lf 103914654638229)) (node (lf 12027664488512300269574) (lf 105015709597704) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1089999768121016514) (lf 134154915668056) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3227907) (lf 882803388063301680) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1677795333) (lf 3244363) (lf 134154512957522) (lf 1677795333)) (node (lf 1908921) (lf 837765192095219756) (lf 1908921) (lf 1908921)) (node (lf 100949364644900102929432590) (lf 972858889748545556) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175177957) (lf 1098992667415150600) (lf 16175177957) (lf 16175177957))) (node (node (lf 3422724115) (lf 3416479) (lf 3422724115) (lf 3422724115)) (node (lf 4094058517) (lf 7600923345159537033262) (lf 4094058517) (lf 4094058517)) (node (lf 103367511432038939215151174) (lf 16376389680) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121147447) (lf 1098992667683586060) (lf 8121147447) (lf 8121147447))) (node (node (lf 101715631349909) (lf 1135002771931029550) (lf 101715631349909) (lf 101715631349909)) (node (lf 8389107757) (lf 9150566950839874437184) (lf 8389107757) (lf 8389107757)) (node (lf 8389369885) (lf 1004417079401119814) (lf 8389369885) (lf 8389369885)) (node (lf 139105067245789) (lf 1099005862360186900) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 270351) (lf 8043744270026546003992) (lf 270351) (lf 270351)) (node (lf 15638077639) (lf 1004423672310235144) (lf 15638077639) (lf 15638077639)) (node (lf 7986815079) (lf 6272523563778688778248) (lf 7986815079) (lf 7986815079)) (node (lf 3457297) (lf 882808885621522480) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1138821) (lf 3227943) (lf 134153706717232) (lf 1138821)) (node (lf 1564823) (lf 1008892084880769052) (lf 1564823) (lf 1564823)) (node (lf 1044953874766004360) (lf 882782499154460684) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 1621361843598311524) (lf 828753600028393480) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 11476787339) (lf 3178841) (lf 1098999267974676540) (lf 11476787339)) (node (lf 33538124898317) (lf 963872580610506796) (lf 33538124898317) (lf 33538124898317)) (node (lf 1513271053890756686) (lf 1004418176765280294) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1974385) (lf 747674507178983436) (lf 1974385) (lf 1974385))) (node (node (lf 1677893637) (lf 927825091357073432) (lf 1677893637) (lf 1677893637)) (node (lf 136902151184567) (lf 9298140893534214635566) (lf 136902151184567) (lf 136902151184567)) (node (lf 5973401625) (lf 122609103994954) (lf 5973401625) (lf 5973401625)) (node (lf 1693419988264484952) (lf 936830091722620948) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 6107389979) (lf 8264843990133075312664) (lf 6107389979) (lf 6107389979)) (node (lf 1564847) (lf 8855419057754612645974) (lf 1564847) (lf 1564847)) (node (lf 1827023) (lf 134155385520202) (lf 1827023) (lf 1827023)) (node (lf 1007711) (lf 1098992669428416550) (lf 1007711) (lf 1007711)))) (node (node (node (lf 4630683653) (lf 3359031) (lf 990910671452045360) (lf 4630683653)) (node (lf 10805813401) (lf 7600896313666168111132) (lf 10805813401) (lf 10805813401)) (node (lf 14027415693) (lf 1044912086343999500) (lf 14027415693) (lf 14027415693)) (node (lf 1925227) (lf 1062924286098276360) (lf 1925227) (lf 1925227))) (node (node (lf 122887) (lf 3342691) (lf 1099005865581412420) (lf 122887)) (node (lf 131403384938639) (lf 1080977167783411756) (lf 131403384938639) (lf 131403384938639)) (node (lf 63227757748243) (lf 1062954526829281322) (lf 63227757748243) (lf 63227757748243)) (node (lf 132507124957392) (lf 909804095509233676) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 3691175955) (lf 113262784528428) (lf 3691175955) (lf 3691175955)) (node (lf 103916399648939) (lf 9150666024534118629430) (lf 103916399648939) (lf 103916399648939)) (node (lf 15101272217) (lf 936852082962071612) (lf 15101272217) (lf 15101272217)) (node (lf 1121530463204868280) (lf 1044936278552674324) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 51131384569869) (lf 6862972505321892069400) (lf 51131384569869) (lf 51131384569869)) (node (lf 680003) (lf 105013293342740) (lf 680003) (lf 680003)) (node (lf 843811) (lf 990907373118521426) (lf 843811) (lf 843811)) (node (lf 8658067553) (lf 972878685991010346) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 9597689991) (lf 3547567) (lf 1062952878501363772) (lf 9597689991)) (node (lf 11745419399) (lf 8043744272225569259548) (lf 11745419399) (lf 11745419399)) (node (lf 15906611341) (lf 846758100181942292) (lf 15906611341) (lf 15906611341)) (node (lf 68727060930667) (lf 7748479262460251439112) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 5435924489) (lf 3539313) (lf 1098999269451071570) (lf 5435924489)) (node (lf 1466419) (lf 1135043453861691436) (lf 1466419) (lf 1466419)) (node (lf 5570600981) (lf 122609640030256) (lf 5570600981) (lf 5570600981)) (node (lf 139104933028083) (lf 7231970430594467725324) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 48929945329673) (lf 837765192095219747) (lf 48929945329673) (lf 48929945329673)) (node (lf 4094124077) (lf 9150593969139103825978) (lf 4094124077) (lf 4094124077)) (node (lf 9224371956933029609626) (lf 1004421477313478724) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846119099) (lf 8560226080294565445652) (lf 16846119099) (lf 16846119099))) (node (node (lf 103914386137229) (lf 7600923333064909127704) (lf 103914386137229) (lf 103914386137229)) (node (lf 15503843527) (lf 1004406080123928584) (lf 15503843527) (lf 15503843527)) (node (lf 7315693637) (lf 1044957723861254236) (lf 7315693637) (lf 7315693637)) (node (lf 3350935) (lf 134152364376112) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1122439) (lf 3408207) (lf 134155184046172) (lf 1122439)) (node (lf 32438747504683) (lf 981880382318559276) (lf 32438747504683) (lf 32438747504683)) (node (lf 114912858300559) (lf 1044940126843371540) (lf 114912858300559) (lf 114912858300559)) (node (lf 1957999) (lf 1098997065461727240) (lf 1957999) (lf 1957999))) (node (node (lf 5570453523) (lf 3359103) (lf 5570453523) (lf 5570453523)) (node (lf 20670021652) (lf 8855301942174068244526) (lf 20670021652) (lf 20670021652)) (node (lf 135804250415315) (lf 846774592856358962) (lf 135804250415315) (lf 135804250415315)) (node (lf 7986667575) (lf 8707908114877520871436) (lf 7986667575) (lf 7986667575))) (node (node (lf 119309428007061) (lf 1080971125838446656) (lf 119309428007061) (lf 119309428007061)) (node (lf 139101174472891) (lf 9298167925027583557696) (lf 139101174472891) (lf 139101174472891)) (node (lf 16980353243) (lf 1004423676470984774) (lf 16980353243) (lf 16980353243)) (node (lf 139105067049149) (lf 101166210220070) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 516123) (lf 9298122867041077215256) (lf 516123) (lf 516123)) (node (lf 15637995657) (lf 1062972116733624328) (lf 15637995657) (lf 15637995657)) (node (lf 6912794663) (lf 7231754255613330292744) (lf 6912794663) (lf 6912794663)) (node (lf 3408153) (lf 945859281344233520) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1204359) (lf 3244331) (lf 134153975185456) (lf 1204359)) (node (lf 8191210140627507527822) (lf 6715398554930970476572) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12175328513094792527882) (lf 1004411577950584844) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16712016103) (lf 828755799051681800) (lf 16712016103) (lf 16712016103))) (node (node (lf 7453250302387237781643) (lf 3318163) (lf 7453376426261984362564) (lf 7453250302387237781643)) (node (lf 59927477755949) (lf 1116994970222805036) (lf 59927477755949) (lf 59927477755949)) (node (lf 16174948559) (lf 134153237741606) (lf 16174948559) (lf 16174948559)) (node (lf 62129722695729) (lf 1098969577939058700) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 86321931657349) (lf 107212853051420) (lf 86321931657349) (lf 86321931657349)) (node (lf 12953526425) (lf 9150666020136072118318) (lf 12953526425) (lf 12953526425)) (node (lf 8120967257) (lf 118759604609112) (lf 8120967257) (lf 8120967257)) (node (lf 136905775554777) (lf 1044916484390125588) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 12550643867) (lf 783709901133545496) (lf 12550643867) (lf 12550643867)) (node (lf 11806492703664705601568) (lf 9150593984532266614870) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 106389051217826615441096736) (lf 1004421478118785104) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 2056439) (lf 1098999266498281510) (lf 2056439) (lf 2056439)))) (node (node (node (lf 13221568645) (lf 3522871) (lf 1062977062656868400) (lf 13221568645)) (node (lf 15100813465) (lf 9297996768450533867548) (lf 15100813465) (lf 15100813465)) (node (lf 15906611403) (lf 1062972117002059788) (lf 15906611403) (lf 15906611403)) (node (lf 8255266891) (lf 882806691161735176) (lf 8255266891) (lf 8255266891))) (node (node (lf 11745222795) (lf 3309929) (lf 1098999268645765190) (lf 11745222795)) (node (lf 1071961176664227982) (lf 1080981565829988396) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 120410953375891) (lf 14966784048) (lf 120410953375891) (lf 120410953375891)) (node (lf 8255332403) (lf 990868890009862156) (lf 8255332403) (lf 8255332403))) (node (node (lf 10268893319) (lf 123151745122339) (lf 10268893319) (lf 10268893319)) (node (lf 138001260109995) (lf 8265006138411358617658) (lf 138001260109995) (lf 138001260109995)) (node (lf 1794139) (lf 1044940129527726140) (lf 1794139) (lf 1794139)) (node (lf 8389615707) (lf 7674692292762348781588) (lf 8389615707) (lf 8389615707))) (node (node (lf 85837127663781805736280076) (lf 8043564126041450856472) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1728707) (lf 630578720997998600) (lf 1728707) (lf 1728707)) (node (lf 1925349) (lf 1062972121699680338) (lf 1925349) (lf 1925349)) (node (lf 8658034753) (lf 7231970447087142141994) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 11208351879) (lf 3293509) (lf 134153573433412) (lf 11208351879)) (node (lf 1035927981531652230) (lf 9150566931048665137180) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1062970472298791052) (lf 1004411578487455764) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 13429788193594314408036) (lf 1098981672298709000) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5436219401) (lf 3424633) (lf 8707854113463434182744) (lf 5436219401)) (node (lf 63225878437907) (lf 8855256906177794457646) (lf 63225878437907) (lf 63225878437907)) (node (lf 6241689621) (lf 122610311200816) (lf 6241689621) (lf 6241689621)) (node (lf 138555110105330) (lf 8707709956493916209164) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 10330573011789929414664) (lf 878307492130979886) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 68723570860061) (lf 8043708263219759530048) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725987057755) (lf 1062957277017636932) (lf 68725987057755) (lf 68725987057755)) (node (lf 68726792364093) (lf 8707809040083765051412) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 6936696433977169445004) (lf 9150449835259330035736) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 127008023109831) (lf 1004411577682149384) (lf 127008023109831) (lf 127008023109831)) (node (lf 1908965) (lf 1062977068226936936) (lf 1908965) (lf 1908965)) (node (lf 3293449) (lf 111063023042608) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1253513) (lf 3539279) (lf 7453367414664683094076) (lf 1253513)) (node (lf 90068884532266470469812234) (lf 1135002771930857516) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 131405532717199) (lf 1062972117538930708) (lf 131405532717199) (lf 131405532717199)) (node (lf 7449960495) (lf 1099008060578168840) (lf 7449960495) (lf 7449960495))) (node (node (lf 14161191059) (lf 3473791) (lf 14161191059) (lf 14161191059)) (node (lf 11437512784544503578646) (lf 8265069182209072152622) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 135804250415255) (lf 972882534818578482) (lf 135804250415255) (lf 135804250415255)) (node (lf 16712130743) (lf 6936723450620822208532) (lf 16712130743) (lf 16712130743))) (node (node (lf 6789122479188201341064) (lf 1008923977362178134) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 138551351550138) (lf 8265105228598277226574) (lf 138551351550138) (lf 138551351550138)) (node (lf 15101304989) (lf 134153706922054) (lf 15101304989) (lf 15101304989)) (node (lf 139104127525053) (lf 990883183661023270) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 778255) (lf 8855446045267516456984) (lf 778255) (lf 778255)) (node (lf 15638143173) (lf 1004384090159480844) (lf 15638143173) (lf 15638143173)) (node (lf 15638257831) (lf 8559919828922833928200) (lf 15638257831) (lf 15638257831)) (node (lf 3244315) (lf 134153035546672) (lf 3244315) (lf 3244315)))))) (node (node (node (node (node (lf 90117) (lf 3522845) (lf 972885277557686320) (lf 90117)) (node (lf 1564833) (lf 783712100156801052) (lf 1564833) (lf 1564833)) (node (lf 15638077577) (lf 105012756086796) (lf 15638077577) (lf 15638077577)) (node (lf 15503777959) (lf 6936642379230459625480) (lf 15503777959) (lf 15503777959))) (node (node (lf 2885902347) (lf 3391829) (lf 8117504244514963456060) (lf 2885902347)) (node (lf 128655344124075) (lf 981884780365135916) (lf 128655344124075) (lf 128655344124075)) (node (lf 8781650092566125265038) (lf 105014500917286) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175194287) (lf 7231790286609372577804) (lf 16175194287) (lf 16175194287))) (node (node (lf 14161436819) (lf 83565836787736) (lf 14161436819) (lf 14161436819)) (node (lf 135801968418983) (lf 8265105211006091182126) (lf 135801968418983) (lf 135801968418983)) (node (lf 8191327264458147414166) (lf 134155385323570) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577650871) (lf 7231889370199221420052) (lf 16577650871) (lf 16577650871))) (node (node (lf 7969822190145161560200) (lf 6420169582758764707864) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 532543) (lf 9298140911126400680014) (lf 532543) (lf 532543)) (node (lf 794719) (lf 1004418179181199434) (lf 794719) (lf 794719)) (node (lf 1139544861982818492) (lf 1044936279760633894) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 873778601320824964) (lf 3506479) (lf 1062963868517138480) (lf 873778601320824964)) (node (lf 6509830173) (lf 8043564128240474112028) (lf 6509830173) (lf 6509830173)) (node (lf 15772377291) (lf 945832893937762316) (lf 15772377291) (lf 15772377291)) (node (lf 16712016101) (lf 846751500763267080) (lf 16712016101) (lf 16712016101))) (node (node (lf 3020136461) (lf 3490145) (lf 1098993770953326660) (lf 3020136461)) (node (lf 1433647) (lf 1008911876090232876) (lf 1433647) (lf 1433647)) (node (lf 16175079633) (lf 1004410480452206634) (lf 16175079633) (lf 16175079633)) (node (lf 111225344864161882050265136) (lf 8560054939110678544396) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 85771907383428) (lf 107214597963820) (lf 85771907383428) (lf 85771907383428)) (node (lf 1531963) (lf 8855301946572114755638) (lf 1531963) (lf 1531963)) (node (lf 15101272279) (lf 127558315606120) (lf 15101272279) (lf 15101272279)) (node (lf 136905641238745) (lf 882806691967041556) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14698111115) (lf 963853888912719896) (lf 14698111115) (lf 14698111115)) (node (lf 106115624304824) (lf 9298167939321234718810) (lf 106115624304824) (lf 106115624304824)) (node (lf 123709890961569) (lf 1044957723055947856) (lf 123709890961569) (lf 123709890961569)) (node (lf 2023647) (lf 972870983906361386) (lf 2023647) (lf 2023647)))) (node (node (node (lf 13221666949) (lf 3350935) (lf 1098992670233722930) (lf 13221666949)) (node (lf 417827) (lf 9150449837458353291292) (lf 417827) (lf 417827)) (node (lf 14027366541) (lf 1004396185324437524) (lf 14027366541) (lf 14027366541)) (node (lf 15906726059) (lf 972878683709308936) (lf 15906726059) (lf 15906726059))) (node (node (lf 927837190347636870) (lf 3309933) (lf 1098993771758633040) (lf 927837190347636870)) (node (lf 62126769446959) (lf 1117012562409111596) (lf 62126769446959) (lf 62126769446959)) (node (lf 1089990970752647314) (lf 108864469516336) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16443662515) (lf 882806691430170636) (lf 16443662515) (lf 16443662515))) (node (node (lf 12282159239) (lf 131954482479148) (lf 12282159239) (lf 12282159239)) (node (lf 9224227824150619963546) (lf 8855364999165921312826) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 104576584825608357357895706) (lf 1004411581708681284) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599019) (lf 7969876226739257507860) (lf 16980599019) (lf 16980599019))) (node (node (lf 121506572230805) (lf 7084369463003828371480) (lf 121506572230805) (lf 121506572230805)) (node (lf 1630279) (lf 105012487651336) (lf 1630279) (lf 1630279)) (node (lf 1892547) (lf 1044957723592818776) (lf 1892547) (lf 1892547)) (node (lf 3187075) (lf 8707908131370195288106) (lf 3187075) (lf 3187075)))) (node (node (node (lf 7305658333200028598407) (lf 3293511) (lf 1044949475108126800) (lf 7305658333200028598407)) (node (lf 15637880999) (lf 9150666010240467468316) (lf 15637880999) (lf 15637880999)) (node (lf 61028197556295) (lf 945837291984273428) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175177963) (lf 8117504215927661133832) (lf 16175177963) (lf 16175177963))) (node (node (lf 10035389090458612367368) (lf 3219847) (lf 1099008066215313500) (lf 10035389090458612367368)) (node (lf 133053122240658) (lf 8264979110216524578862) (lf 133053122240658) (lf 133053122240658)) (node (lf 48934106587207) (lf 129755190755376) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121147507) (lf 7969930265536739541004) (lf 8121147507) (lf 8121147507))) (node (node (lf 119307280507029) (lf 1116988373153112110) (lf 119307280507029) (lf 119307280507029)) (node (lf 68723839311917) (lf 8855401031261475225664) (lf 68723839311917) (lf 68723839311917)) (node (lf 8389402717) (lf 134155385471044) (lf 8389402717) (lf 8389402717)) (node (lf 14020088513050138345532) (lf 1098997066267033620) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 8117414157133615890572) (lf 8855364980474223640600) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 15637995717) (lf 1004418174752014344) (lf 15637995717) (lf 15637995717)) (node (lf 2007269) (lf 134156258107500) (lf 2007269) (lf 2007269)) (node (lf 3293453) (lf 127555697705008) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 90119) (lf 3522847) (lf 134153572483120) (lf 90119)) (node (lf 1564827) (lf 927827290380140572) (lf 1564827) (lf 1564827)) (node (lf 1044949476048404616) (lf 860290892316508172) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 66528037642341) (lf 8707529810309797806088) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10403029131) (lf 3424599) (lf 1098993770416455740) (lf 10403029131)) (node (lf 33538393350187) (lf 1135007169977434156) (lf 33538393350187) (lf 33538393350187)) (node (lf 6510223439) (lf 860290894061338662) (lf 6510223439) (lf 6510223439)) (node (lf 16040911023) (lf 8559955859918876213260) (lf 16040911023) (lf 16040911023))) (node (node (lf 1946361877) (lf 864774695634100248) (lf 1946361877) (lf 1946361877)) (node (lf 9076653868811560468630) (lf 8265123225404600696878) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777753) (lf 122608701341764) (lf 1777753) (lf 1777753)) (node (lf 13872528070710259417176) (lf 882786895388868628) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 6107144219) (lf 7600761203478323494936) (lf 6107144219) (lf 6107144219)) (node (lf 1581247) (lf 9150666037728258162766) (lf 1581247) (lf 1581247)) (node (lf 1843423) (lf 1062960575552520266) (lf 1843423) (lf 1843423)) (node (lf 1056863) (lf 1098986072358551590) (lf 1056863) (lf 1056863)))) (node (node (node (lf 4630585349) (lf 3391797) (lf 1044950569250865200) (lf 4630585349)) (node (lf 532513) (lf 9297942725255005323292) (lf 532513) (lf 532513)) (node (lf 14027415749) (lf 990868890211549196) (lf 14027415749) (lf 14027415749)) (node (lf 16712081641) (lf 972852292208689160) (lf 16712081641) (lf 16712081641))) (node (node (lf 85771370446980) (lf 3195235) (lf 8560280149878373056580) (lf 85771370446980)) (node (lf 96218744414351) (lf 963883575726948396) (lf 96218744414351) (lf 96218744414351)) (node (lf 7718264915) (lf 1004423674591936554) (lf 7718264915) (lf 7718264915)) (node (lf 132507192107217) (lf 846753699786522636) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1677910023) (lf 105557613084716) (lf 1677910023) (lf 1677910023)) (node (lf 94905178124558541550665770) (lf 8855401025763917086774) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14564384921) (lf 16376389816) (lf 14564384921) (lf 14564384921)) (node (lf 1121531563521933496) (lf 945857086750343188) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 33537050976269) (lf 1116976278525018136) (lf 33537050976269) (lf 33537050976269)) (node (lf 565315) (lf 9298240000213807661152) (lf 565315) (lf 565315)) (node (lf 1013431976714698912) (lf 134154378010704) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 1126035162746568894) (lf 846777896424407082) (lf 1126035162746568894) (lf 1126035162746568894)))) (node (node (node (lf 2617319431) (lf 3473729) (lf 1099008063396741170) (lf 2617319431)) (node (lf 10847144907794593103878) (lf 8265069172313467502620) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15906611397) (lf 105015709696020) (lf 15906611397) (lf 15906611397)) (node (lf 16846250155) (lf 134152767733768) (lf 16846250155) (lf 16846250155))) (node (node (lf 5435940873) (lf 3457393) (lf 1099008065410007120) (lf 5435940873)) (node (lf 7583703085) (lf 1135030259721961516) (lf 7583703085) (lf 7583703085)) (node (lf 5973368853) (lf 114362027737136) (lf 5973368853) (lf 5973368853)) (node (lf 16846315699) (lf 1044936278015803404) (lf 16846315699) (lf 16846315699))) (node (node (lf 1253401) (lf 138546786959395) (lf 1253401) (lf 1253401)) (node (lf 35738222026797) (lf 9298122885732774887482) (lf 35738222026797) (lf 35738222026797)) (node (lf 9224371956933029675210) (lf 1004417079266902084) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846315707) (lf 7674755343157132083220) (lf 16846315707) (lf 16846315707))) (node (node (lf 121506840682645) (lf 7600896311467144855576) (lf 121506840682645) (lf 121506840682645)) (node (lf 12027736546106338197510) (lf 122607895642120) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1876069) (lf 134154914881624) (lf 1876069) (lf 1876069)) (node (lf 3293443) (lf 972875381952888880) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1188963496369373188) (lf 3293515) (lf 1044953873154637912) (lf 1188963496369373188)) (node (lf 1908873) (lf 864786790262095916) (lf 1908873) (lf 1908873)) (node (lf 100949364644899552838074382) (lf 1004421474092253204) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16980517101) (lf 1098993766926794760) (lf 16980517101) (lf 16980517101))) (node (node (lf 5570207763) (lf 3441021) (lf 5570207763) (lf 5570207763)) (node (lf 20670021682) (lf 7896071250339426730030) (lf 20670021682) (lf 20670021682)) (node (lf 103367511432038939215151126) (lf 105015709941810) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986896983) (lf 1098993767195230220) (lf 7986896983) (lf 7986896983))) (node (node (lf 119307817394325) (lf 1080971125167358006) (lf 119307817394325) (lf 119307817394325)) (node (lf 8389107741) (lf 9298140903429819285568) (lf 8389107741) (lf 8389107741)) (node (lf 15101305051) (lf 1004418178912763974) (lf 15101305051) (lf 15101305051)) (node (lf 139105067245757) (lf 1099008061383475220) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 778273) (lf 8265105198911463276568) (lf 778273) (lf 778273)) (node (lf 14027382921) (lf 1044940126038065160) (lf 14027382921) (lf 14027382921)) (node (lf 7047274567) (lf 630578717843881992) (lf 7047274567) (lf 7047274567)) (node (lf 3490065) (lf 891816085010481200) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1204357) (lf 3309863) (lf 936859778536783920) (lf 1204357)) (node (lf 1826967) (lf 1080949679992438812) (lf 1826967) (lf 1826967)) (node (lf 1663051) (lf 1004410478438940684) (lf 1663051) (lf 1663051)) (node (lf 136905372803303) (lf 6936723444023752441864) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13624270987) (lf 3359067) (lf 8707908141265799938108) (lf 13624270987)) (node (lf 59927477723179) (lf 981886979388424236) (lf 59927477723179) (lf 59927477723179)) (node (lf 1712335) (lf 1004421475300212774) (lf 1712335) (lf 1712335)) (node (lf 62129856946281) (lf 6936723446222775697420) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 204821) (lf 1080971123154092056) (lf 204821) (lf 204821)) (node (lf 12416639129) (lf 8855446057362144362542) (lf 12416639129) (lf 12416639129)) (node (lf 66526963769431) (lf 122609506648144) (lf 66526963769431) (lf 66526963769431)) (node (lf 13872528070710259417176) (lf 945837291111579668) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 85232590957988797898440714) (lf 8855139800492854706200) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1581121) (lf 9150566962934502342742) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 945870277333106768) (lf 1843297) (lf 1843297)) (node (lf 974959) (lf 1098993768940060710) (lf 974959) (lf 974959)))) (node (node (node (lf 9463472261) (lf 3408183) (lf 1044953867785797680) (lf 9463472261)) (node (lf 12953329821) (lf 8264979100320919928860) (lf 12953329821) (lf 12953329821)) (node (lf 14832722117) (lf 1044957718492545036) (lf 14832722117) (lf 14832722117)) (node (lf 8255283307) (lf 134149545787400) (lf 8255283307) (lf 8255283307))) (node (node (lf 385039) (lf 3178857) (lf 1099008064604700740) (lf 385039)) (node (lf 855780147877691534) (lf 1117005965339246636) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 63228026183699) (lf 134155385258026) (lf 63228026183699) (lf 63228026183699)) (node (lf 132506990739664) (lf 936825693676109836) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 5838659603) (lf 117653516083244) (lf 5838659603) (lf 5838659603)) (node (lf 138001394393267) (lf 9298239977124063477814) (lf 138001394393267) (lf 138001394393267)) (node (lf 136904298930329) (lf 1004418178241675324) (lf 136904298930329) (lf 136904298930329)) (node (lf 2056315) (lf 1062950677062189076) (lf 2056315) (lf 2056315))) (node (node (lf 85835946946058649289785356) (lf 7084333434206809341976) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1614019) (lf 105015977697340) (lf 1614019) (lf 1614019)) (node (lf 942115) (lf 1004423677276291154) (lf 942115) (lf 942115)) (node (lf 8658067521) (lf 990893084500525098) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 10134560903) (lf 3178821) (lf 134153036562492) (lf 10134560903)) (node (lf 15503581351) (lf 8265105201110486532124) (lf 15503581351) (lf 15503581351)) (node (lf 1062970472298791108) (lf 882786897200971796) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 62129722712109) (lf 7969840191345168711688) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 5436219405) (lf 3252619) (lf 1099005866520936530) (lf 5436219405)) (node (lf 3959873587) (lf 7084369475098456277038) (lf 3959873587) (lf 3959873587)) (node (lf 6241853509) (lf 118760074313776) (lf 6241853509) (lf 6241853509)) (node (lf 139104933028069) (lf 7674692288364302270476) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10330320810210796666888) (lf 837765192699297838) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 4094124061) (lf 9298167921729048674362) (lf 4094124061) (lf 4094124061)) (node (lf 9224371956382669815962) (lf 1004423676336767044) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9298289549712696230074) (lf 8707800032884510294036) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 121506572181645) (lf 7896071238244798824472) (lf 121506572181645) (lf 121506572181645)) (node (lf 13893165191) (lf 882810539452432392) (lf 13893165191) (lf 13893165191)) (node (lf 15906709733) (lf 1062970465587028060) (lf 15906709733) (lf 15906709733)) (node (lf 3178761) (lf 103366441533488) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10268778629) (lf 3440975) (lf 1062977067757174888) (lf 10268778629)) (node (lf 32438747488267) (lf 1008901980485435436) (lf 32438747488267) (lf 32438747488267)) (node (lf 131405666967751) (lf 1044916484390510612) (lf 131405666967751) (lf 131405666967751)) (node (lf 7584211047) (lf 1098999264485015560) (lf 7584211047) (lf 7584211047))) (node (node (lf 10134659219) (lf 3383707) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 9150449847353957941294) (lf 1499191) (lf 1499191)) (node (lf 119311441748119) (lf 882810542271004722) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712130803) (lf 1099005861823315980) (lf 16712130803) (lf 16712130803))) (node (node (lf 101715631349897) (lf 1008919579315667022) (lf 101715631349897) (lf 101715631349897)) (node (lf 139100906021021) (lf 9150666030031676768320) (lf 139100906021021) (lf 139100906021021)) (node (lf 14832853149) (lf 1044957722384859206) (lf 14832853149) (lf 14832853149)) (node (lf 139104664527069) (lf 846767993437683750) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 778267) (lf 8265123213309972791320) (lf 778267) (lf 778267)) (node (lf 14564335813) (lf 134149546172424) (lf 14564335813) (lf 14564335813)) (node (lf 16040927463) (lf 7674476113383164837896) (lf 16040927463) (lf 16040927463)) (node (lf 3424537) (lf 972880879511109680) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1597575) (lf 3309867) (lf 945870276460675120) (lf 1597575)) (node (lf 1318945) (lf 6862972507520915324956) (lf 1318945) (lf 1318945)) (node (lf 12175328519691862294538) (lf 909832137485139980) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1908967) (lf 6936741458422261956616) (lf 1908967) (lf 1908967))) (node (node (lf 1155085) (lf 3375457) (lf 8560226106682844512324) (lf 1155085)) (node (lf 59926672416781) (lf 1135009369000722476) (lf 59926672416781) (lf 59926672416781)) (node (lf 132506252353743) (lf 134155385225254) (lf 132506252353743) (lf 132506252353743)) (node (lf 70926084186161) (lf 765688905688498188) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 702645114753925252) (lf 783712100156727324) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 16711688377) (lf 9298239972726016966702) (lf 16711688377) (lf 16711688377)) (node (lf 6510288921) (lf 122610043519064) (lf 6510288921) (lf 6510288921)) (node (lf 136905775554745) (lf 1062930883168043028) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14698127515) (lf 819738698689380376) (lf 14698127515) (lf 14698127515)) (node (lf 96718788228421268288176160) (lf 9298167937122211463254) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 106390194929471084095537184) (lf 990906273606893648) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2056431) (lf 1099008062591434790) (lf 2056431) (lf 2056431)))) (node (node (node (lf 10000375941) (lf 3359035) (lf 134155988697136) (lf 10000375941)) (node (lf 15101075617) (lf 7600923335263932383260) (lf 15101075617) (lf 15101075617)) (node (lf 14832722061) (lf 134149814607884) (lf 14832722061) (lf 14832722061)) (node (lf 7181262891) (lf 891813890416492552) (lf 7181262891) (lf 7181262891))) (node (node (lf 13892706443) (lf 3342697) (lf 1099008064738918470) (lf 13892706443)) (node (lf 35737416622125) (lf 1117010363385823276) (lf 35737416622125) (lf 35737416622125)) (node (lf 133605092909203) (lf 105015977410608) (lf 133605092909203) (lf 133605092909203)) (node (lf 7718199347) (lf 1044912086343614476) (lf 7718199347) (lf 7718199347))) (node (node (lf 12282175639) (lf 123151745310764) (lf 12282175639) (lf 12282175639)) (node (lf 138001260109979) (lf 8855301948771138011194) (lf 138001260109979) (lf 138001260109979)) (node (lf 51133398278219) (lf 1062952873400983612) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615675) (lf 7969840197942238478356) (lf 8389615675) (lf 8389615675))) (node (node (lf 85837127663780156267462668) (lf 8264925054926368129048) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1613893) (lf 666607518017028104) (lf 1613893) (lf 1613893)) (node (lf 1990885) (lf 134154513014866) (lf 1990885) (lf 1990885)) (node (lf 8657969249) (lf 8560136020396645777450) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 13355835527) (lf 3342661) (lf 972886383511928902) (lf 13355835527)) (node (lf 1515687) (lf 9298140883638609985564) (lf 1515687) (lf 1515687)) (node (lf 1062970471896088716) (lf 909808494965243924) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 110016824881924623630630956) (lf 7674728314962298044424) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 10035389081661311385608) (lf 3449251) (lf 1098999269853724760) (lf 10035389081661311385608)) (node (lf 133603213631667) (lf 9150404811357684154414) (lf 133603213631667) (lf 133603213631667)) (node (lf 1531274456747098180) (lf 127556167467056) (lf 1531274456747098180) (lf 1531274456747098180)) (node (lf 136355885498596) (lf 1098981672567144460) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 10330573015638421454856) (lf 1008901980485435427) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 4362575917) (lf 8265069192104676802624) (lf 4362575917) (lf 4362575917)) (node (lf 53332555816989) (lf 1062957271447494724) (lf 53332555816989) (lf 53332555816989)) (node (lf 14020102025499227553884) (lf 1098993767732101140) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 8117288054694580748428) (lf 9298023787849274884120) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 118211393151111) (lf 909832137216704520) (lf 118211393151111) (lf 118211393151111)) (node (lf 16443613413) (lf 1062977070374420584) (lf 16443613413) (lf 16443613413)) (node (lf 3326217) (lf 114361557975088) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1138699) (lf 3178833) (lf 8560172059089269456956) (lf 1138699)) (node (lf 90068884532267569981440010) (lf 837769590141796396) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 131405532684431) (lf 134150351216660) (lf 131405532684431) (lf 131405532684431)) (node (lf 7449731119) (lf 6124985642184786214924) (lf 7449731119) (lf 7449731119))) (node (node (lf 12013723795) (lf 3506559) (lf 12013723795) (lf 12013723795)) (node (lf 11437512784544503480342) (lf 8855364992568851546158) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 135804116164807) (lf 1044940128856637490) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577880279) (lf 8707610881700160389140) (lf 16577880279) (lf 16577880279))) (node (node (lf 7969714099905612644488) (lf 1080981565829988387) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1135012671898730652) (lf 8855401038958056620110) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 139103322218653) (lf 134155385487430) (lf 139103322218653) (lf 139103322218653)) (node (lf 1139548161054703836) (lf 1062940778772693030) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 86441664369572614215221262) (lf 9150593950447406153752) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 14564237449) (lf 860278797688422412) (lf 14564237449) (lf 14564237449)) (node (lf 16040911047) (lf 8707493781512778776584) (lf 16040911047) (lf 16040911047)) (node (lf 3375389) (lf 891820483057057840) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 155653) (lf 3359007) (lf 990899676335603760) (lf 155653)) (node (lf 1826977) (lf 819740897712635932) (lf 1826977) (lf 1826977)) (node (lf 15638143113) (lf 76972189679628) (lf 15638143113) (lf 15638143113)) (node (lf 9076870068535266164902) (lf 7674512142180183867400) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5033385995) (lf 3424597) (lf 8560226102284798001212) (lf 5033385995)) (node (lf 128654538793098) (lf 1008906378532012076) (lf 128654538793098) (lf 128654538793098)) (node (lf 8781650092016033906830) (lf 860285396503117862) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040943823) (lf 7305577262904345001996) (lf 16040943823) (lf 16040943823))) (node (node (lf 7748434236364146507923) (lf 83567380365336) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 8855401021365870575662) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061571222) (lf 105015978426428) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9150697582724241866934) (lf 8560054943508725055508) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1269787) (lf 6715317487938654404632) (lf 1269787) (lf 1269787)) (node (lf 516155) (lf 8855446074954330406990) (lf 516155) (lf 516155)) (node (lf 778331) (lf 1004421477716131914) (lf 778331) (lf 778331)) (node (lf 1056891) (lf 134152767979558) (lf 1056891) (lf 1056891)))) (node (node (node (lf 1089541) (lf 3522863) (lf 134154377887792) (lf 1089541)) (node (lf 270361) (lf 8264925057125391384604) (lf 270361) (lf 270361)) (node (lf 14698504331) (lf 1004418175020449804) (lf 14698504331) (lf 14698504331)) (node (lf 16712016101) (lf 882780298319101960) (lf 16712016101) (lf 16712016101))) (node (node (lf 9887652997285959254020) (lf 3514795) (lf 8560262135479863541828) (lf 9887652997285959254020)) (node (lf 26941189349415) (lf 1080969471201902636) (lf 26941189349415) (lf 26941189349415)) (node (lf 1728595) (lf 936842187357421610) (lf 1728595) (lf 1728595)) (node (lf 111225898279995991998988336) (lf 8707628891700623392780) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 85772108734596) (lf 102258474057763) (lf 85772108734596) (lf 85772108734596)) (node (lf 67623924949019) (lf 8265069186607118663734) (lf 67623924949019) (lf 67623924949019)) (node (lf 136904298930391) (lf 129755191378028) (lf 136904298930391) (lf 136904298930391)) (node (lf 136905641238713) (lf 891813891221798932) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14698373275) (lf 981868287690637336) (lf 14698373275) (lf 14698373275)) (node (lf 869299194305118368) (lf 9150666044325327929434) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1013431976714764496) (lf 1062963874087403600) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 2023615) (lf 990885382684278826) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1613957) (lf 3375425) (lf 1098993769745367090) (lf 1613957)) (node (lf 1876101) (lf 9298023790048298139676) (lf 1876101) (lf 1876101)) (node (lf 15906611409) (lf 122605479002132) (lf 15906611409) (lf 15906611409)) (node (lf 16040943819) (lf 990893082218823688) (lf 16040943819) (lf 16040943819))) (node (node (lf 1006739465) (lf 3342701) (lf 1098997070293565520) (lf 1006739465)) (node (lf 7583703087) (lf 1135026961187029036) (lf 7583703087) (lf 7583703087)) (node (lf 8929206034056095482002) (lf 122608834625584) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880275) (lf 936849886958714892) (lf 16577880275) (lf 16577880275))) (node (node (lf 14429642887) (lf 136347495268387) (lf 14429642887) (lf 14429642887)) (node (lf 9224227823600260169882) (lf 9150512904345811009594) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 121510733439179) (lf 909834889686761540) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599003) (lf 8707745989688981749780) (lf 16980599003) (lf 16980599003))) (node (node (lf 103914386186381) (lf 8855256894083166552088) (lf 103914386186381) (lf 103914386186381)) (node (lf 47834057990151) (lf 122604673695752) (lf 47834057990151) (lf 47834057990151)) (node (lf 1990891) (lf 1062968272133914712) (lf 1990891) (lf 1990891)) (node (lf 3195139) (lf 101167015542832) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1122313) (lf 3162443) (lf 1062963873617641552) (lf 1122313)) (node (lf 15637733513) (lf 9298239962830412316700) (lf 15637733513) (lf 15637733513)) (node (lf 43435743043599) (lf 1004418175557320724) (lf 43435743043599) (lf 43435743043599)) (node (lf 16980484331) (lf 8560226073697495678984) (lf 16980484331) (lf 16980484331))) (node (node (lf 1543675923) (lf 3375485) (lf 1099008067020619880) (lf 1543675923)) (node (lf 133053390676114) (lf 8855274920576303972398) (lf 133053390676114) (lf 133053390676114)) (node (lf 65426781003847) (lf 16376127536) (lf 65426781003847) (lf 65426781003847)) (node (lf 8121147495) (lf 8117504218126684389388) (lf 8121147495) (lf 8121147495))) (node (node (lf 119309428007063) (lf 1116999921649516590) (lf 119309428007063) (lf 119309428007063)) (node (lf 68723839311901) (lf 8265123235300205346880) (lf 68723839311901) (lf 68723839311901)) (node (lf 6510321693) (lf 936857586962661446) (lf 6510321693) (lf 6510321693)) (node (lf 14020102025498287898684) (lf 1098999265290321940) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 270363) (lf 9150512885654113337368) (lf 270363) (lf 270363)) (node (lf 13356277897) (lf 972882532000006152) (lf 13356277897) (lf 13356277897)) (node (lf 1876165) (lf 5460866824533992112136) (lf 1876165) (lf 1876165)) (node (lf 3326221) (lf 129754720993328) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162407) (lf 909835981346619440) (lf 77978150488493595035746308)) (node (lf 1826971) (lf 963856087935975452) (lf 1826971) (lf 1826971)) (node (lf 1044953874094915720) (lf 846753702135431180) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 13282196226605860044900) (lf 1098959682065825800) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 11476770955) (lf 3490135) (lf 1098997068951388220) (lf 11476770955)) (node (lf 26941055131661) (lf 864793387331960876) (lf 26941055131661) (lf 26941055131661)) (node (lf 7583965263) (lf 1004410480183771174) (lf 7583965263) (lf 7583965263)) (node (lf 16040714415) (lf 1098959682334261260) (lf 16040714415) (lf 16040714415))) (node (node (lf 1946361877) (lf 864774695835664408) (lf 1946361877) (lf 1946361877)) (node (lf 12953526455) (lf 8855419035764380090414) (lf 12953526455) (lf 12953526455)) (node (lf 6510288983) (lf 108864470450246) (lf 6510288983) (lf 6510288983)) (node (lf 1693423836756623464) (lf 891794094777827348) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 3959644179) (lf 7895909108658213191704) (lf 3959644179) (lf 3959644179)) (node (lf 1564859) (lf 9298239990318203011150) (lf 1564859) (lf 1564859)) (node (lf 1827035) (lf 1062972121162809418) (lf 1827035) (lf 1827035)) (node (lf 1007735) (lf 7969885243834116915238) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1409392645) (lf 3424565) (lf 1062964968028782640) (lf 1409392645)) (node (lf 794657) (lf 8855256896282189807644) (lf 794657) (lf 794657)) (node (lf 14832771275) (lf 1004423672578670604) (lf 14832771275) (lf 14832771275)) (node (lf 1974505) (lf 990866690986606600) (lf 1974505) (lf 1974505))) (node (node (lf 1171471) (lf 3228003) (lf 8707854102468317904964) (lf 1171471)) (node (lf 131403384971431) (lf 981897974504865836) (lf 131403384971431) (lf 131403384971431)) (node (lf 6107586579) (lf 1044940128319766570) (lf 6107586579) (lf 6107586579)) (node (lf 1085498367919587536) (lf 882782497342357516) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 3691192343) (lf 107215269134380) (lf 3691192343) (lf 3691192343)) (node (lf 94905178124558541550665754) (lf 8855446061760190873654) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 136903762043033) (lf 882810542942093372) (lf 136903762043033) (lf 136903762043033)) (node (lf 1121531563521802424) (lf 972878684514615316) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 51129237020685) (lf 1134990677302935576) (lf 51129237020685) (lf 51129237020685)) (node (lf 581699) (lf 9298276037806919712880) (lf 581699) (lf 581699)) (node (lf 1013431976446263456) (lf 134155385569360) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 8658067577) (lf 882806693443436586) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 4764803079) (lf 3506497) (lf 882808893406216252) (lf 4764803079)) (node (lf 10847144912192639614982) (lf 8855364982673246896156) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14832672909) (lf 101165002645524) (lf 14832672909) (lf 14832672909)) (node (lf 15772246187) (lf 7231970428395444469768) (lf 15772246187) (lf 15772246187))) (node (node (lf 2214699017) (lf 3482023) (lf 8707836095766389784658) (lf 2214699017)) (node (lf 7583834161) (lf 1117024657037197356) (lf 7583834161) (lf 7583834161)) (node (lf 6241804357) (lf 122609505796144) (lf 6241804357) (lf 6241804357)) (node (lf 16309182643) (lf 1062950676525318156) (lf 16309182643) (lf 16309182643))) (node (node (lf 13745439023113) (lf 138546787147820) (lf 13745439023113) (lf 13745439023113)) (node (lf 35738222026781) (lf 9150566947541339553850) (lf 35738222026781) (lf 35738222026781)) (node (lf 8191345281055680184474) (lf 1004418178778546244) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846250203) (lf 7969930269934786052116) (lf 16846250203) (lf 16846250203))) (node (node (lf 103914654638221) (lf 8855274908481676066840) (lf 103914654638221) (lf 103914654638221)) (node (lf 12027736550504384708614) (lf 860290892048072712) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7315726437) (lf 134155385634904) (lf 7315726437) (lf 7315726437)) (node (lf 3318163) (lf 1044932977064558640) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10268778631) (lf 3342667) (lf 1062968271664152664) (lf 10268778631)) (node (lf 127555698213000) (lf 927837185984806956) (lf 127555698213000) (lf 127555698213000)) (node (lf 114912858300615) (lf 990873288258060308) (lf 114912858300615) (lf 114912858300615)) (node (lf 16980484325) (lf 8560262102494514708488) (lf 16980484325) (lf 16980484325))) (node (node (lf 3422740499) (lf 3506557) (lf 3422740499) (lf 3422740499)) (node (lf 169328817618964) (lf 8043645202929371578414) (lf 169328817618964) (lf 169328817618964)) (node (lf 103367511432038939215052822) (lf 122607895986226) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986896951) (lf 1098997065730162700) (lf 7986896951) (lf 7986896951))) (node (node (lf 101715094446217) (lf 1116994970222805027) (lf 101715094446217) (lf 101715094446217)) (node (lf 68723570745373) (lf 8855446067257749012544) (lf 68723570745373) (lf 68723570745373)) (node (lf 139103322218715) (lf 1004421477447696454) (lf 139103322218715) (lf 139103322218715)) (node (lf 139105067180253) (lf 6936741474914936373286) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 221207) (lf 8855401009271242670104) (lf 221207) (lf 221207)) (node (lf 15638143175) (lf 1044957718224109576) (lf 15638143175) (lf 15638143175)) (node (lf 7047274535) (lf 828739306377019400) (lf 7047274535) (lf 7047274535)) (node (lf 3522833) (lf 909830483788398640) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1597573) (lf 3326247) (lf 990902974870536240) (lf 1597573)) (node (lf 1564815) (lf 1116978477548273692) (lf 1564815) (lf 1564815)) (node (lf 12175328519692063694914) (lf 891817738975625228) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16175145191) (lf 8707610875103090622472) (lf 16175145191) (lf 16175145191))) (node (node (lf 11476885643) (lf 3391835) (lf 1099005865044541500) (lf 11476885643)) (node (lf 59926403964941) (lf 1008908577555300396) (lf 59926403964941) (lf 59926403964941)) (node (lf 15101206735) (lf 1004423674323501094) (lf 15101206735) (lf 15101206735)) (node (lf 70926084186217) (lf 7674593209172499939340) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 237589) (lf 85764860043292) (lf 237589) (lf 237589)) (node (lf 16711622839) (lf 9150593962542034059310) (lf 16711622839) (lf 16711622839)) (node (lf 53332287348761) (lf 122609640865874) (lf 53332287348761) (lf 53332287348761)) (node (lf 1693423836756508760) (lf 972858889278455828) (lf 1693423836756508760) (lf 1693423836756508760))) (node (node (lf 10537361555) (lf 9150287705672744402968) (lf 10537361555) (lf 10537361555)) (node (lf 11806208975238779502624) (lf 9298140915524447191126) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 53332555800657) (lf 1004418179583852624) (lf 53332555800657) (lf 53332555800657)) (node (lf 974943) (lf 8560262118987189125158) (lf 974943) (lf 974943)))) (node (node (node (lf 10000343173) (lf 3424567) (lf 134154914824240) (lf 10000343173)) (node (lf 15100813469) (lf 8855274910680699322396) (lf 15100813469) (lf 15100813469)) (node (lf 15906463941) (lf 1062954524816015372) (lf 15906463941) (lf 15906463941)) (node (lf 7315742795) (lf 1098976174740488200) (lf 7315742795) (lf 7315742795))) (node (node (lf 647183) (lf 3211625) (lf 1098992671575900230) (lf 647183)) (node (lf 1071961176664260774) (lf 1135020364117164076) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 102158438020456222074355730) (lf 122607492284464) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1990771) (lf 945832893065068556) (lf 1990771) (lf 1990771))) (node (node (lf 5838921751) (lf 117660831105068) (lf 5838921751) (lf 5838921751)) (node (lf 103916399583387) (lf 7600923351756606799930) (lf 103916399583387) (lf 103916399583387)) (node (lf 16711884953) (lf 972882535489667132) (lf 16711884953) (lf 16711884953)) (node (lf 8389615731) (lf 134152767832084) (lf 8389615731) (lf 8389615731))) (node (node (lf 85837127537679366701088780) (lf 7600842268271616311320) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1630403) (lf 127558314950719) (lf 1630403) (lf 1630403)) (node (lf 106994141370981130044981282) (lf 1044957723190165586) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658034801) (lf 1062950678538584106) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 11208302727) (lf 3195205) (lf 936856486981271620) (lf 11208302727)) (node (lf 12282290311) (lf 8855401011470265925660) (lf 12282290311) (lf 12282290311)) (node (lf 990906280788394124) (lf 1004410478975811604) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 68727060930661) (lf 8560136001704948105224) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 3288604681) (lf 3375481) (lf 1099008065544224850) (lf 3288604681)) (node (lf 32439284424723) (lf 8043600166933097791534) (lf 32439284424723) (lf 32439284424723)) (node (lf 6241853461) (lf 122610042732592) (lf 6241853461) (lf 6241853461)) (node (lf 1135043461982863588) (lf 8117414146134136815628) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 84628054144109948558278664) (lf 864786790262095907) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 8389107771) (lf 9150666026733141884986) (lf 8389107771) (lf 8389107771)) (node (lf 1810525) (lf 1044942878508122180) (lf 1810525) (lf 1810525)) (node (lf 2072701) (lf 1098992668220456980) (lf 2072701) (lf 2072701))) (node (node (lf 121508719730837) (lf 8265006119719660945432) (lf 121508719730837) (lf 121508719730837)) (node (lf 15503909063) (lf 1004410478170505224) (lf 15503909063) (lf 15503909063)) (node (lf 16443580645) (lf 134155183317084) (lf 16443580645) (lf 16443580645)) (node (lf 3211529) (lf 107764488110128) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10268778629) (lf 3457359) (lf 134155989352552) (lf 10268778629)) (node (lf 58827831894059) (lf 1080959575597105196) (lf 58827831894059) (lf 58827831894059)) (node (lf 131405532717255) (lf 1044957719029415956) (lf 131405532717255) (lf 131405532717255)) (node (lf 7584211023) (lf 8707908112678497615880) (lf 7584211023) (lf 7584211023))) (node (node (lf 10403094675) (lf 3408255) (lf 10403094675) (lf 10403094675)) (node (lf 11437260579116744491030) (lf 9298023799943902789678) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 135804250415303) (lf 1004410480989077554) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712130791) (lf 747678905225494548) (lf 16712130791) (lf 16712130791))) (node (node (lf 119309428072601) (lf 1080977167783411747) (lf 119309428072601) (lf 119309428072601)) (node (lf 139101174472861) (lf 9298239982621621616704) (lf 139101174472861) (lf 139101174472861)) (node (lf 139103053766813) (lf 1062958376529264710) (lf 139103053766813) (lf 139103053766813)) (node (lf 139104664527037) (lf 882796790993518630) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 188431) (lf 8855419023669752184856) (lf 188431) (lf 188431)) (node (lf 15638077637) (lf 134155384979464) (lf 15638077637) (lf 15638077637)) (node (lf 16577798375) (lf 7969624018563054534664) (lf 16577798375) (lf 16577798375)) (node (lf 3490073) (lf 1044938474622779440) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1204363) (lf 3391789) (lf 972891874627551280) (lf 1204363)) (node (lf 2214830105) (lf 7084333436405832597532) (lf 2214830105) (lf 2214830105)) (node (lf 14698537163) (lf 909804096918732812) (lf 14698537163) (lf 14698537163)) (node (lf 136905372803301) (lf 8707628889501600137224) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1946263563) (lf 3408225) (lf 8707800059272789360708) (lf 1946263563)) (node (lf 59927477723149) (lf 927847081589604396) (lf 59927477723149) (lf 59927477723149)) (node (lf 1843409) (lf 105014769352746) (lf 1843409) (lf 1843409)) (node (lf 62129722499121) (lf 828755799320117260) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 702645114753925252) (lf 95660598984739) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 136902151184537) (lf 9298276001523035996206) (lf 136902151184537) (lf 136902151184537)) (node (lf 8120901657) (lf 120958627864668) (lf 8120901657) (lf 8120901657)) (node (lf 136905775456473) (lf 134150351093780) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12550627475) (lf 837753097467297816) (lf 12550627475) (lf 12550627475)) (node (lf 11806492703664705503264) (lf 9150666042126304673878) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 106390194929471084095471648) (lf 1004423677142073424) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2056415) (lf 101166478655530) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1155205) (lf 3391803) (lf 134156257165360) (lf 1155205)) (node (lf 1008911880453062808) (lf 8043645193033766928412) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 15906463885) (lf 134155385012236) (lf 15906463885) (lf 15906463885)) (node (lf 16040960235) (lf 909828288926007304) (lf 16040960235) (lf 16040960235))) (node (node (lf 11745222791) (lf 3178861) (lf 1098992671844335690) (lf 11745222791)) (node (lf 3288719405) (lf 1135024762163740716) (lf 3288719405) (lf 3288719405)) (node (lf 1089990970954113218) (lf 107756703440944) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577896691) (lf 1062926485121531916) (lf 16577896691) (lf 16577896691))) (node (node (lf 14429659287) (lf 123158389325868) (lf 14429659287) (lf 14429659287)) (node (lf 7010609527555859234970) (lf 9150449853951027707962) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 67626072629275) (lf 1062972120223285308) (lf 67626072629275) (lf 67626072629275)) (node (lf 8255332411) (lf 8560136008302017871892) (lf 8255332411) (lf 8255332411))) (node (node (lf 85837127663781805736230924) (lf 8855220865286147522584) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1459221259480481796) (lf 1004384089891045384) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1876163) (lf 134154512228434) (lf 1876163) (lf 1876163)) (node (lf 8657969217) (lf 8707709972986590625834) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 11208417415) (lf 3162439) (lf 134153707651142) (lf 11208417415)) (node (lf 1368201) (lf 8855446047466539712540) (lf 1368201) (lf 1368201)) (node (lf 1062970472298741900) (lf 1004413777510744084) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 13429734148749317144620) (lf 8707745983091911983112) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 10035389090457404407816) (lf 3506553) (lf 1099005866923589720) (lf 10035389090457404407816)) (node (lf 133603213598867) (lf 9297978763947629002798) (lf 133603213598867) (lf 133603213598867)) (node (lf 1531274456747098132) (lf 127550328922160) (lf 1531274456747098132) (lf 1531274456747098132)) (node (lf 138554908754148) (lf 7674728317161321299980) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 10330573015638421438472) (lf 1008901980485607470) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 4362575901) (lf 8855365002464456196160) (lf 4362575901) (lf 4362575901)) (node (lf 8389369947) (lf 1062972120760156228) (lf 8389369947) (lf 8389369947)) (node (lf 14020102025499227553852) (lf 8117540251321749930004) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 8117414157133615939732) (lf 7896134288639582126104) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8486466157489704943750) (lf 1004413776705437704) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906676933) (lf 134155988697183) (lf 15906676933) (lf 15906676933)) (node (lf 3178765) (lf 115461069619248) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1812045835) (lf 3211601) (lf 8707746011679214305340) (lf 1812045835)) (node (lf 102816082649227) (lf 864791188308672556) (lf 102816082649227) (lf 102816082649227)) (node (lf 8781650092566125297862) (lf 134153237594132) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175194347) (lf 666609713886167052) (lf 16175194347) (lf 16175194347))) (node (node (lf 14161207443) (lf 3539327) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669491) (lf 9150512897748741242926) (lf 135802102669491) (lf 135802102669491)) (node (lf 118211661586583) (lf 1044932977064927282) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880247) (lf 1098969578475929620) (lf 16577880247) (lf 16577880247))) (node (node (lf 7969822190145161576596) (lf 1080987068958376032) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1135012671898730652) (lf 9150548944137946316878) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16980353181) (lf 936859785985917002) (lf 16980353181) (lf 16980353181)) (node (lf 1139548161054703804) (lf 134151559053350) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1319067) (lf 9298167903037351002136) (lf 1319067) (lf 1319067)) (node (lf 15637979273) (lf 1004393985764278284) (lf 15637979273) (lf 15637979273)) (node (lf 16040911015) (lf 1098955284019249160) (lf 16040911015) (lf 16040911015)) (node (lf 3391773) (lf 909834881834975280) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 286725) (lf 3440927) (lf 1044942872669356080) (lf 286725)) (node (lf 1269911) (lf 837755296490553372) (lf 1269911) (lf 1269911)) (node (lf 1044953874766020804) (lf 1004400582834143244) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 1908841) (lf 7969660047360073564168) (lf 1908841) (lf 1908841))) (node (node (lf 5033517067) (lf 3359063) (lf 8707800054874742849596) (lf 5033517067)) (node (lf 128655344099466) (lf 1080963973643681836) (lf 128655344099466) (lf 128655344099466)) (node (lf 1712209) (lf 105015709843494) (lf 1712209) (lf 1712209)) (node (lf 16040943791) (lf 7674512144379207122956) (lf 16040943791) (lf 16040943791))) (node (node (lf 1220629) (lf 107212584615960) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925142) (lf 9150548926545760272430) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061472918) (lf 122608164470844) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2039929) (lf 101165002260500) (lf 2039929) (lf 2039929))) (node (node (lf 1946378259) (lf 6862891440528599253016) (lf 1946378259) (lf 1946378259)) (node (lf 516151) (lf 9150593980134220103758) (lf 516151) (lf 516151)) (node (lf 778327) (lf 1044946177043005514) (lf 778327) (lf 778327)) (node (lf 1056887) (lf 8707709970787567370278) (lf 1056887) (lf 1056887)))) (node (node (node (lf 872488965) (lf 3178801) (lf 972892974139195440) (lf 872488965)) (node (lf 4362346521) (lf 8855220867485170778140) (lf 4362346521) (lf 4362346521)) (node (lf 129207314800843) (lf 972882532268441612) (lf 129207314800843) (lf 129207314800843)) (node (lf 1908965) (lf 891787497708060680) (lf 1908965) (lf 1908965))) (node (node (lf 10537246859) (lf 3539297) (lf 8707836088069808390212) (lf 10537246859)) (node (lf 91277957943850287122169870) (lf 1116998268757737516) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 6107619411) (lf 1004418177033715754) (lf 6107619411) (lf 6107619411)) (node (lf 111225898279995991730552880) (lf 801717702841729036) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 1237015) (lf 102259078152236) (lf 1237015) (lf 1237015)) (node (lf 67623924883483) (lf 8855364996966898057270) (lf 67623924883483) (lf 67623924883483)) (node (lf 123709622509721) (lf 129757338861676) (lf 123709622509721) (lf 123709622509721)) (node (lf 136905641107641) (lf 909828289731313684) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 8043618171440365453450) (lf 1008889885857513496) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115624304800) (lf 9298239996915272777818) (lf 106115624304800) (lf 106115624304800)) (node (lf 8302034753247350751392) (lf 1062963868517261392) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 1958111) (lf 1062942977795948586) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1105927) (lf 3408193) (lf 8707908135768241799218) (lf 1105927)) (node (lf 1867908) (lf 7896134290838605381660) (lf 1867908) (lf 1867908)) (node (lf 14832771213) (lf 1004400583371014164) (lf 14832771213) (lf 14832771213)) (node (lf 16040943787) (lf 1044936277747367944) (lf 16040943787) (lf 16040943787))) (node (node (lf 3288457229) (lf 3375473) (lf 1098999269316853840) (lf 3288457229)) (node (lf 4362477613) (lf 1080987063388209196) (lf 4362477613) (lf 4362477613)) (node (lf 6241853523) (lf 111063492804656) (lf 6241853523) (lf 6241853523)) (node (lf 16577880243) (lf 972878683977744396) (lf 16577880243) (lf 16577880243))) (node (node (lf 14429905047) (lf 136347495456812) (lf 14429905047) (lf 14429905047)) (node (lf 1548349) (lf 8265105217603160948794) (lf 1548349) (lf 1548349)) (node (lf 138003542139091) (lf 1004413780731969604) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980598971) (lf 1098986071150592020) (lf 16980598971) (lf 16980598971))) (node (node (lf 88521223348365) (lf 9297978751853001097240) (lf 88521223348365) (lf 88521223348365)) (node (lf 12027736550504854511682) (lf 1004400582565707784) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1990851) (lf 1062972122102333528) (lf 1990851) (lf 1990851)) (node (lf 3219847) (lf 846774590507466800) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1677795335) (lf 3195211) (lf 134154378739792) (lf 1677795335)) (node (lf 1515657) (lf 819750793317302316) (lf 1515657) (lf 1515657)) (node (lf 100949364644900102929465358) (lf 972882532805312532) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104396091621) (lf 8707800026287440527368) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1812111379) (lf 3391869) (lf 1812111379) (lf 1812111379)) (node (lf 1089973376620322962) (lf 9150422825756193669166) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 47834326425623) (lf 16375341104) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121147479) (lf 8560226075896518934540) (lf 8121147479) (lf 8121147479))) (node (node (lf 88520954912905) (lf 1135002771930857507) (lf 88520954912905) (lf 88520954912905)) (node (lf 4094009373) (lf 8855419045659984740416) (lf 4094009373) (lf 4094009373)) (node (lf 68725987057693) (lf 936857580520210502) (lf 68725987057693) (lf 68725987057693)) (node (lf 139105067245805) (lf 8707908119275567382548) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 270359) (lf 9298086838244058185752) (lf 270359) (lf 270359)) (node (lf 14564335815) (lf 1004421473286946824) (lf 14564335815) (lf 14564335815)) (node (lf 1892455) (lf 6124949611188743929864) (lf 1892455) (lf 1892455)) (node (lf 3375377) (lf 16376070192) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1106053) (lf 3211559) (lf 990900775847247920) (lf 1106053)) (node (lf 1237135) (lf 981870486713892892) (lf 1237135) (lf 1237135)) (node (lf 1044953874766020744) (lf 882810539720867852) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 1621357445551800420) (lf 747672308155727880) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 13624254603) (lf 3539287) (lf 8560280145480326545468) (lf 13624254603)) (node (lf 59926672416811) (lf 927843783054671916) (lf 59926672416811) (lf 59926672416811)) (node (lf 7584096337) (lf 1004411579695415334) (lf 7584096337) (lf 7584096337)) (node (lf 8855513644349823500462) (lf 6272640659568023879692) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1677893637) (lf 927825091356811288) (lf 1677893637) (lf 1677893637)) (node (lf 106115288719513) (lf 9150566940944269787182) (lf 106115288719513) (lf 106115288719513)) (node (lf 8120901719) (lf 122608835559494) (lf 8120901719) (lf 8120901719)) (node (lf 1693423836756623448) (lf 909808493555744788) (lf 1693423836756623448) (lf 1693423836756623448))) (node (node (lf 6107127827) (lf 8043483061248158040088) (lf 6107127827) (lf 6107127827)) (node (lf 1564855) (lf 8265123247394833252438) (lf 1564855) (lf 1564855)) (node (lf 1827031) (lf 134153975357514) (lf 1827031) (lf 1827031)) (node (lf 1007727) (lf 8707800042780114944038) (lf 1007727) (lf 1007727)))) (node (node (node (lf 4630618117) (lf 3506485) (lf 134154512121904) (lf 4630618117)) (node (lf 6510092321) (lf 7084387479601361141788) (lf 6510092321) (lf 6510092321)) (node (lf 15906513099) (lf 1044940126306500620) (lf 15906513099) (lf 15906513099)) (node (lf 2040041) (lf 1044909887320358920) (lf 2040041) (lf 2040041))) (node (node (lf 122891) (lf 3309923) (lf 1098999268511547460) (lf 122891)) (node (lf 131403384971407) (lf 1008919572671741996) (lf 131403384971407) (lf 131403384971407)) (node (lf 63228026216531) (lf 1044957720505810986) (lf 63228026216531) (lf 63228026216531)) (node (lf 132507124990184) (lf 891789696731316236) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 5838675991) (lf 113254932701228) (lf 5838675991) (lf 5838675991)) (node (lf 94905178124558541550600218) (lf 9150593966940080570422) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16711950553) (lf 1004410481660166204) (lf 16711950553) (lf 16711950553)) (node (lf 1121531562716496056) (lf 990893083024130068) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 51131384569877) (lf 6715398552731947221016) (lf 51131384569877) (lf 51131384569877)) (node (lf 614467) (lf 122605479125012) (lf 614467) (lf 614467)) (node (lf 876647) (lf 1004421478253002834) (lf 876647) (lf 876647)) (node (lf 8658067569) (lf 936849888971980842) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 4765048839) (lf 3522881) (lf 1044938479991849020) (lf 4765048839)) (node (lf 12282355879) (lf 9150512887853136592924) (lf 12282355879) (lf 12282355879)) (node (lf 15906414733) (lf 122607895740436) (lf 15906414733) (lf 15906414733)) (node (lf 1941613) (lf 7674692286165279014920) (lf 1941613) (lf 1941613))) (node (node (lf 3288440841) (lf 3506545) (lf 1098997070427783250) (lf 3288440841)) (node (lf 11216124835161333678124) (lf 1135039055815114796) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 6241804309) (lf 115461539381296) (lf 6241804309) (lf 6241804309)) (node (lf 9224480056519836713138) (lf 134152767766540) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 18143619751945) (lf 138551552344108) (lf 18143619751945) (lf 18143619751945)) (node (lf 68723839311931) (lf 8855446063959214129210) (lf 68723839311931) (lf 68723839311931)) (node (lf 9224371956933029675162) (lf 972885278027612228) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846250171) (lf 8117504222524730900500) (lf 16846250171) (lf 16846250171))) (node (node (lf 121508719763613) (lf 9150422813661565763608) (lf 121508719763613) (lf 121508719763613)) (node (lf 14430101703) (lf 846751503112175624) (lf 14430101703) (lf 14430101703)) (node (lf 7047258181) (lf 1044956066809110620) (lf 7047258181) (lf 7047258181)) (node (lf 3326211) (lf 1062947375842476080) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10268778631) (lf 3359055) (lf 134154915610712) (lf 10268778631)) (node (lf 1400875) (lf 963865983540641836) (lf 1400875) (lf 1400875)) (node (lf 131405666967755) (lf 1004423673115541524) (lf 131405666967755) (lf 131405666967755)) (node (lf 1135039063399416036) (lf 8707836055084459556872) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 3422773267) (lf 3539325) (lf 3422773267) (lf 3422773267)) (node (lf 20669939732) (lf 8265006131814288850990) (lf 20669939732) (lf 20669939732)) (node (lf 119311441748167) (lf 860290894866645042) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986798679) (lf 1098999264753451020) (lf 7986798679) (lf 7986798679))) (node (node (lf 119307280490633) (lf 1116994970222878778) (lf 119307280490633) (lf 119307280490633)) (node (lf 106115557187741) (lf 9150593972437638709312) (lf 106115557187741) (lf 106115557187741)) (node (lf 123709890977949) (lf 990900776048754758) (lf 123709890977949) (lf 123709890977949)) (node (lf 139105067180221) (lf 8707628905994274553894) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 221199) (lf 9150548914451132366872) (lf 221199) (lf 221199)) (node (lf 14564253833) (lf 1062954524547579912) (lf 14564253833) (lf 14564253833)) (node (lf 7986798663) (lf 6936606350433440595976) (lf 7986798663) (lf 7986798663)) (node (lf 3375385) (lf 936852081955274800) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1138823) (lf 3162411) (lf 1044946171204288560) (lf 1138823)) (node (lf 1826959) (lf 1134992876326191132) (lf 1826959) (lf 1826959)) (node (lf 12175256455500754599946) (lf 891789698409218060) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16712016103) (lf 1098969577670623240) (lf 16712016103) (lf 16712016103))) (node (node (lf 13624500363) (lf 3490139) (lf 1099008064067829820) (lf 13624500363)) (node (lf 33538393350157) (lf 1080966172666970156) (lf 33538393350157) (lf 33538393350157)) (node (lf 15101206735) (lf 1044957720237375526) (lf 15101206735) (lf 15101206735)) (node (lf 62129722695761) (lf 8707610877302113878028) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 86321931657363) (lf 85766403620892) (lf 86321931657363) (lf 86321931657363)) (node (lf 136901614297241) (lf 9298167915131978907694) (lf 136901614297241) (lf 136901614297241)) (node (lf 66526426882073) (lf 118760075100248) (lf 66526426882073) (lf 66526426882073)) (node (lf 136905775554793) (lf 990873288056373268) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10537361547) (lf 9297861658262689251352) (lf 10537361547) (lf 10537361547)) (node (lf 11806492703664705601584) (lf 8855446079352376918102) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 106390194929471084095537232) (lf 972891875097378896) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 115457138689183988937637950) (lf 1098997067474993190) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1122437) (lf 3506487) (lf 134155183292464) (lf 1122437)) (node (lf 12953329817) (lf 9150422815860589019164) (lf 12953329817) (lf 12953329817)) (node (lf 13624713357) (lf 1062926485121916940) (lf 13624713357) (lf 13624713357)) (node (lf 7315742763) (lf 846777894142705672) (lf 7315742763) (lf 7315742763))) (node (node (lf 5301985295) (lf 3228009) (lf 8560262136579375169606) (lf 5301985295)) (node (lf 1071961176664260750) (lf 1008923970718318636) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 133605361377491) (lf 12819300400) (lf 133605361377491) (lf 133605361377491)) (node (lf 7986896947) (lf 972854491231944716) (lf 7986896947) (lf 7986896947))) (node (node (lf 10268893331) (lf 119852807774252) (lf 10268893331) (lf 10268893331)) (node (lf 138001394393259) (lf 8043645209526441345082) (lf 138001394393259) (lf 138001394393259)) (node (lf 1117015867454570648) (lf 1004421476776607804) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 8389615723) (lf 7231970434992514236436) (lf 8389615723) (lf 8389615723))) (node (node (lf 85837127663781805736280084) (lf 7895990173451506008088) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1663171) (lf 860264503768612872) (lf 1663171) (lf 1663171)) (node (lf 1892581) (lf 1062964968028889170) (lf 1892581) (lf 1892581)) (node (lf 8658034785) (lf 134152768012330) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 13355786375) (lf 3227973) (lf 972885284000301124) (lf 13355786375)) (node (lf 15503646887) (lf 8265123215508996046876) (lf 15503646887) (lf 15503646887)) (node (lf 1062963874826322060) (lf 891794096455729172) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 68727060930605) (lf 8707709954294892953608) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5436088329) (lf 3408249) (lf 8560280160873489334360) (lf 5436088329)) (node (lf 63225610002451) (lf 8264961095818015064110) (lf 63225610002451) (lf 63225610002451)) (node (lf 5973254165) (lf 120959097602096) (lf 5973254165) (lf 5973254165)) (node (lf 1135043461982863588) (lf 8560136003903971360780) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10330573015638421454868) (lf 864786790463569966) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 33539064438813) (lf 9298276008120105762874) (lf 33539064438813) (lf 33539064438813)) (node (lf 6510321755) (lf 1044957722250641476) (lf 6510321755) (lf 6510321755)) (node (lf 68727732019293) (lf 8117513229723985657876) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 121508719730829) (lf 8855301930079440338968) (lf 121508719730829) (lf 121508719730829)) (node (lf 14430036103) (lf 891817738707189768) (lf 14430036103) (lf 14430036103)) (node (lf 15638241477) (lf 134155385667676) (lf 15638241477) (lf 15638241477)) (node (lf 3227913) (lf 108863999754288) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1122437) (lf 3490127) (lf 134156257788012) (lf 1122437)) (node (lf 90068884478223274941366282) (lf 1116988373152940076) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 113813078204559) (lf 1062930883168428052) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584210991) (lf 1099005861554880520) (lf 7584210991) (lf 7584210991))) (node (node (lf 12013707411) (lf 3441023) (lf 12013707411) (lf 12013707411)) (node (lf 11437512784544503578662) (lf 8043708253324154880046) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 119311441649815) (lf 1004418177570586674) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712130775) (lf 828753600833699860) (lf 16712130775) (lf 16712130775))) (node (node (lf 119309428007049) (lf 1080977173353726030) (lf 119309428007049) (lf 119309428007049)) (node (lf 105565801365660) (lf 8043744299713359953998) (lf 105565801365660) (lf 105565801365660)) (node (lf 16980386013) (lf 1062972120894373958) (lf 16980386013) (lf 16980386013)) (node (lf 139104664395965) (lf 972868784883105830) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 778263) (lf 9298140881439586730008) (lf 778263) (lf 778263)) (node (lf 14027366537) (lf 666609717040283660) (lf 14027366537) (lf 14027366537)) (node (lf 15638257863) (lf 8117197971152999383048) (lf 15638257863) (lf 15638257863)) (node (lf 3522841) (lf 1062952873400696880) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1597579) (lf 3359023) (lf 990906273405468720) (lf 1597579)) (node (lf 270365) (lf 7600842270470639566876) (lf 270365) (lf 270365)) (node (lf 15772278987) (lf 936853735249412108) (lf 15772278987) (lf 15772278987)) (node (lf 16175145189) (lf 1098971776693911560) (lf 16175145189) (lf 16175145189))) (node (node (lf 3020005387) (lf 3440993) (lf 1098992671441682500) (lf 3020005387)) (node (lf 11068316686594672508940) (lf 963875879145439276) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 1974481) (lf 1004406082405629994) (lf 1974481) (lf 1974481)) (node (lf 62129454063665) (lf 6936741460621285212172) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 85772108734610) (lf 95662008287276) (lf 85772108734610) (lf 85772108734610)) (node (lf 16711622809) (lf 9150422830154240180278) (lf 16711622809) (lf 16711622809)) (node (lf 66526963769369) (lf 122610311954524) (lf 66526963769369) (lf 66526963769369)) (node (lf 136905775456441) (lf 1098976175545794580) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14698111123) (lf 864774695634173976) (lf 14698111123) (lf 14698111123)) (node (lf 106115557171361) (lf 8855446081551400173658) (lf 106115557171361) (lf 106115557171361)) (node (lf 106390194929471083827036192) (lf 1044949475577888848) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 2056383) (lf 846770192460939306) (lf 2056383) (lf 2056383)))) (node (node (node (lf 13221601413) (lf 3440955) (lf 134152768077874) (lf 13221601413)) (node (lf 319523) (lf 8265006121918684200988) (lf 319523) (lf 319523)) (node (lf 14832771269) (lf 860278798225293332) (lf 14832771269) (lf 14832771269)) (node (lf 16846266603) (lf 936849886690279432) (lf 16846266603) (lf 16846266603))) (node (node (lf 13892706439) (lf 3195245) (lf 1098997069890912330) (lf 13892706439)) (node (lf 62125695688749) (lf 1008926169741606956) (lf 62125695688749) (lf 62125695688749)) (node (lf 981902380672499858) (lf 107764957872176) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16846332147) (lf 134149814222860) (lf 16846332147) (lf 16846332147))) (node (node (lf 12282159251) (lf 131948911886371) (lf 12282159251) (lf 12282159251)) (node (lf 9224227824150620029098) (lf 9298023806540972556346) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 104575551798932480008470554) (lf 134155385405500) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8255135803) (lf 8707709960891962720276) (lf 8255135803) (lf 8255135803))) (node (node (lf 86322065875085) (lf 9150368770466037219352) (lf 86322065875085) (lf 86322065875085)) (node (lf 1876165) (lf 860278797419986952) (lf 1876165) (lf 1876165)) (node (lf 1925351) (lf 134155385585746) (lf 1925351) (lf 1925351)) (node (lf 8657838145) (lf 1098981674580410410) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 13355901063) (lf 3211591) (lf 972888582535184458) (lf 13355901063)) (node (lf 1908903) (lf 9150593952646429409308) (lf 1908903) (lf 1908903)) (node (lf 1695823) (lf 936830092729516052) (lf 1695823) (lf 1695823)) (node (lf 13429788191944845590572) (lf 1098986070345285640) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10035389090458612383756) (lf 3539321) (lf 1099008065946878040) (lf 10035389090458612383756)) (node (lf 102266796662930) (lf 7084387489496965791790) (lf 102266796662930) (lf 102266796662930)) (node (lf 1531274456746983444) (lf 127558314950704) (lf 1531274456746983444) (lf 1531274456746983444)) (node (lf 138555110105316) (lf 8707745985290935238668) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 84122774184073) (lf 1008913530592428078) (lf 84122774184073) (lf 84122774184073)) (node (lf 8389140541) (lf 8043744292016778559552) (lf 8389140541) (lf 8389140541)) (node (lf 6241869853) (lf 134153573490756) (lf 6241869853) (lf 6241869853)) (node (lf 14020102025499227422780) (lf 8560262109091584475156) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 8117414157133615939724) (lf 8043708241229526974488) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 14027382981) (lf 936853734980976648) (lf 14027382981) (lf 14027382981)) (node (lf 1941733) (lf 134155989672040) (lf 1941733) (lf 1941733)) (node (lf 3195149) (lf 118759604551728) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2885787659) (lf 3162451) (lf 1098986073834946620) (lf 2885787659)) (node (lf 129205167055019) (lf 927841584031383596) (lf 129205167055019) (lf 129205167055019)) (node (lf 8191291231262545068174) (lf 134150351478804) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175194343) (lf 828743704692031500) (lf 16175194343) (lf 16175194343))) (node (node (lf 12013756563) (lf 702645107102547992) (lf 12013756563) (lf 12013756563)) (node (lf 101717107859607) (lf 9298086850338686091310) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116066455) (lf 1062947375842844722) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577781975) (lf 828755799856988180) (lf 16577781975) (lf 16577781975))) (node (node (lf 7969822186296669536392) (lf 1117024662070427760) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 138551150198940) (lf 8265123242996786741326) (lf 138551150198940) (lf 138551150198940)) (node (lf 1135030266232520860) (lf 936859779543466058) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1139548161054572732) (lf 846777896155971622) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1319063) (lf 9150666008041444212760) (lf 1319063) (lf 1319063)) (node (lf 15638143185) (lf 860280996711710732) (lf 15638143185) (lf 15638143185)) (node (lf 16577781959) (lf 666607514862911496) (lf 16577781959) (lf 16577781959)) (node (lf 3440925) (lf 936856480001851440) (lf 3440925) (lf 3440925)))))))
set_option maxRecDepth 524288 in
private def p37035 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x358a901cf412116134483f5201a0163c74268902e8983040c26051ff8abe15945d051fda2ea18042e451fb881a104423683dca3f3160c3df859b22fa0e6a8fbc3b70c9a17228f9c58b23e50d061c68340a3eb07f41038178a3e714c411c85a8a3e308141098178a3df03e426151ed8b1e162c29b51eb8b1a163c25e46018c0217f43d551e9846205e28f3c3b901f213028f2c7470681478e1dc84c0a3c317ac026861100d6477e45c87d991321f628eec0b305510d0e1c68342a3b70e343a38342a3b306640ef51d78c9a025c14351d58f5a1d7a15cc39105713b661c5823307413a7e2f182469d373a6c7528e9f051e3b62752d0e905163a9274dce9b1d560a4c75e4fbd852e3ef28e9c5cf0c21474615a91cf8d161a1c2e451cd848201fc13c45ad894616b28e5c411081a11cc1ee51c9882243f420651c79592028c52f51c584b60c1c12c51c3885211bc22e51c1a38238840688ea8a383034c06c8deca37f3c1c71081511fbd386670c8eff02a23ec28dec041023546ee3cc872ea3731ebc3af51b7827a14128d8c38d0d7e1b0c1a2511f875e18ec88f91b0a36b07f4103817aa3670e3435f86c3067d46c6120808704f1216644c8858a35f07f41038180a35b178c36b51ab807a091a8d4c7770db1207e08a81b6903314642cd43a5871608ec1d247e9891e08b43dd85830cee0e2405983231136228447988cd100a207c47887e91196469415480df01c21a94353826f0bda012c03f80270c6e173413c881b1032226446987cb115a204400685b5049a04c437681fb0f2e06143998342a34f08ec1d351a58cee0e2416280b3054d468e1ba83a6a3431ecc1cc519f8b061eec247859ca33b0eac2e883bca337461c3d55199876a16442c783dc8307162c11d85ac82ff05fc0ff8182a32f040c26242f9870e0be23eac7d510a945ee1c1917aa32b00ac1de5193876a016c06083dca32323cc40f518f8b0616740da918d913a1ff647487fca31708dc8c4c13d030144ce899886ea30f1d0c3a085c8a30b191434743a987160c441d4518387160ea28c0c1ef01bd150e0c58542890316440608480a2ff160c117917b0b3a45f642688a3914a228a8bdc22f073945e601d8815004545de39f8191065945d633e87aaa2e716341c687510f5545c611d83a8a2df1b3408182e2a2db1af42e481e38dea1b6a0f0c1e103fa078a8aec5b522ba197a8b5c5f1009e0f323eac8e30fa945a63a387aaa2cf221c47987eea2cb010409151638bc641ba8b0c7c310a5457e2da915d917a2384454515b8d3219728acc69722af18d432e51558d32183a8a9c0ab037e071c10c5151866a08628a7d10f117945361de865f2297215c460c8d3118145260e280aaa28f073405551458e06051c183486590ca238442951439c86033c7ef514188863b1a0afc16702be086289fc6cb0ea20b9289ec703028e141289dc7170f5544e60ad8713226f1fd445288dca26b08040ff82b90f420c22894c683057104963a2854e823f0494009811ea24b023405551238b1616b288dc6350cbd3e86828825b1f0d3ac63a7833e902b03d4079821884f7032c064827b102a3ac4227911a9d6300ac7ff8449201121ae2f6913110bf1844406cfa1101920568918027102a11047594815804e3af213dc0c90166032c05a80ad04f621aa240c68d09010ade1c882b6901f1644346848484f73ac440a827a8f8f0024001912484f700ac0148f0b004a091c01580250012000c2db85bd1ffe32fc66084311ffa18d420c88670f8e203c42f9131225a3dd413d8ffb037e071c053806121fa441410c51198b221202758ceb1102b179440a4eb18056401c7ff91291d624462890c5d90bc642c240ac025048d1f463e888149d63002400380010be2092c1e5881310c72264431486b8192032c05a91232242009c004800300023acc21583df1d6221ac757513391e6231a42ec8e110c91f0e3e1885ca263001c00085ed049544be42e8fa191c222ca40bc8e1102d21ae31a84190bd60f2c3e6d12710cd09ee0158fff1eea00ac66080291e1632fc0128009000e000c05584310892005c00e801f011602347fe90091f4218ec20c886710d61f1c3e6885f103644b413d82771ff60c8c149860321fa3fa41bb811b046e04f410c512d80120004895c5eb079522d63e388b4a25300ac803825f1ee9449e3e3885ea24b18d420c51238056009c7565121804e00ac7568ebb004e0fd4759511f8832444c40d511d90ca238445e511b8886408a88cc3e91ff5445e3d786a6a22b238c40742b387220aca889c7cd10d544463da870ea21f2384406510d91a62062885c0f9024544264509107919a1fa2882c141028a008a09fc143027e008a881c139026e008a1d3c38b074d44063a2819b0a9d43fe1b78233074d0e6e1c1839a8dbf03dc17146d98dbe16ec36c4fbd85360a347de49ef8a36146428689ee952743fc1ad83491526155c54a50ffa1fe0d445508557154543fe59c8557166d43f624983dca1f73b240678e44a0e71a7c34e9072a1f303dc87bc6c305c543d60ff820703bd170e118813b0301006e00d85c304b143ce100820903bd43c62669068a1df170416d8258a08f411c34e86971fe9411e7fb869f21253f367e68fcf0d3e411a7e6c69d0d2e3f32876c313027605fa875c03b024543a614e829905263a6a873c22f0731) (ReplayFast.packedGroup 6 0x4b1e8b78344a58b234435252c38ffe4b063f98156a57f121c95d52bd834a154295dc62d0d654ae621484569007200c47752b78402083c0bd52b582760c22959c28506894ac6931859ca30346040dc52af825e056a956c2350af616aa955c5770b55494e11a9252a4f706f493d8154a553066c2a852a7883a1542946c2232519484e11d9212a54b108404c52a3883a1202950c235253f15e4909529d883a4a6e0d287510aa14a661e7847e8f1304340db46a9879e120c3d085068d471aa43c486a2a52f088494ac7bd07354a4e3b0878f0d494a463f5884ca51f1efc1cd528da33e4a2e8c681b8a513228c41152878f7e0e6c942d17d0b394a0e05a8466a503232c353527f8e8a1542468c84f11a149f60c5815d036e49ee3fe87f0a4f349bc2cf52778fea213293ac18b0e7249ce2538540a4e31674937c8a3119d49b634682b6a4d719ec15452698e721502933c20f030149962cd92638ec24986469889ca4bf467c92ed10901c1496e24f86b2a4b30e2c8b852578a62495611c9152a4a715e42d5522b90b2201a911c12f02ad487605980e080a708cc8c1405180a2014c10c5213893a16aa8fdc7cb100d477611b9182a3a307ec45751c38d021ab28d0c3cf0a0d150e39c8542a32b02d4070518fa24a02ac05c82b2a2ff232c35251758d060ad28a9c49d2245453608186cd05c9451e007801902451fa61c687e885630e4415851358076454a895c3b723f5447e1db91c2a1fb0eac8a650e78dce48aa752c39123a123f6111918e91f7146490948f9852e3a9240cc7b7103123de1c1917e91eb161491148f387224872474c74322e9239e043911e91c70e248ee48e18706468246dc3ab2329150e2c28542919b080c89a48a5875a44aa44cc033228d0e761c1839c854f0e241534279848209e213bc24104ed16762c1859c878f0eb41e343cd875a0f3217dc38705f5093611f824c849708fc12542a987120aa220cc3af08310bde1c382f685eb0e1c17a432b870a0caa44bc38321cd0e661c18398872f0e0c1cb439587060e52428c3b521f90ef61d583bc87930eb41e443cb875a0f2a25ac3b1096914fe2c2853e88cf1624233480590a22012427c851109d20e64288838904b214441247f790a21fda3f6c8510fd907ee45281fa900322944004877914a21da421c8a5112d1fae45287ea8feb22943fa400d908600323f2c8430fc91f6e42187da8f9722643e547e391321f8a440c8991101232e46688ca90eb233443a488591b62212416c8db1059222e46d888a91a723a4473489591d22252441c8e9110520f6474883c905723a4415481d91d22072455c8f311551f3e47987ce912723cc449488791e6221a437c8f310dd20ee479883a906323cc418419391a6064a434c8d310d11f8646987e090fb238c43e480b91c2202a3e0c8e10f8121fe470887e8f2f23e43cb48f191fa1e5a458c8f50f2d22be47d8796915b23dc3cb48ab91e21e5a2dac8ad0b6922a645585b4901722a42da4809916216d2403c8af0b6907ee40481fa900b202c0fd47f9900e07ea3e7c80503f5064e3fc8192801b1f3c00647cb8f9600323e4c7c900191f163e2800c8f831f0400652518446493e2c1859d113a23a4473924d8e761d7a194c38506510cb61c2832c865f0e1419745418b0a1502274c58709d113ae2c384ea89db161c276446b8b1211aa234c58908d1105e1d7841688370ebc20d4415875e10522cdc5830b35165e2c185968b33160c2cc522f845e48ba910c38d244104962c681248b5b162c2d651b78b1e46da8f2c38d23c947be1dc91eea33f08b48cf517b8f7e45ea8cbc6cd232d45de1c29176a2d70eb48b55129872244a2758c38d1d6144062ba9100a243179489042b587220ad2242c5910909152e2c6854a88530edc214447f8b2211fa23ec59108f9120e2c8848286130e3c184430b871e0c2a25ec3b909790d161c68344867f0e3419f433d871a0cf2262c3b9098912fe1dc84be8a13163c28445078b1e141a282c58f0a090c161c78304860f0e3c18350ff871a43fa1eec3b507b9130e1dc84c28a03163c28045038b1e140a1d1c38b07450e861c583a08b53162c2d445538b1a154a2a7c58d0a9d15362c6854c8aa316342a845a78b16169a2d2c58b0b4916ae2c585aaa46b0ed491a5231862e48c2916c52b245947ae1dc91eaa34708cc8d1513d8b1e44f28a2c38f2289492e2ea86d6a4931a0c358524782ae491644f87f391b61fca921c5c10dad4906021811a911b2294446483591b620d291fc6830d5d48f60cc81d8a47708cc1d35239847214c40c052378cc2199c2e442b18f560ac410c523580c2180c1ee5233817a02e40115231871e1be409d8306a45f160c3df859a89830ee4260522d827a3e4a915c7b70b0e488c2538893112a23cc474889b111220640f384eaa4531edc28c8565241e489e1119225914e06dc401c851100547e611791f8a447064439f84a70a8148863a3833ea43f46040da521d84fe0cfa90dc5190a1e2d822cfc5830b3d486628e85190a1e27aa90bc67f0cfa172290ac38f02760c12909c2230aca160c3db88190e16484644f88d991b62362907c583044615942cd520d96c6129c5b3520b9e8e42a426590a2a4133d9485784d121a1481e3cc877a89831b342604f938b1e1bfc1ea85069f173bf47c984d11f1548166408dbf09a2)) (q (ReplayFast.packedGroup 6 0x8a49274b2fa1fe494459791818af247ca5a8c13523012cbe8c1830f253e1ebc9b2865725262d44597873b05a64a743ae536d8bbe19ba94fcba916aa2cc43d8873b0ac60b4c3af929d91d620b41755251a53e460c3aa86d924a21ebc9b282cb253a0c349498b51165e044c1698fd11e3a4dae07b82dea6d3051c283525197521ec4928536595922a642b1873b0ebe4ac6930919ea54704f4283529d93f64a4e2b18b3ca4c70b141658a76a4a32ea45aa89ff045a1cec2b1924f8a3647ee2cd91c7a4c21d7a8c0c587070a1bc416988f185f220e641c88f0a2ff02d40598afca2671ec4958509184a20ae2811d2330571404e1698fc69487030415c494583ea03823f6c6f105f1150e2a187ed1486297c53187550db22514759c531149f12740c14945932a047c08993691e391fb62a18755043e1fb45278b6f0db215a408a894516d215ac1c09090928b062c39c8944974b10940d18550963f006408d4a4f8eaa293c36c849d163d2d3608a8f64963f15a458f4a4f8ad2293a52cc2092231293e1c58a4f14b2469c8b881830b5646a45a64a5994b2407c8e38ac91d66195c2289022969b19ec08a8f5496930c348c14a4f87161d5424686d9163e45c40c185ab149e0b2c5a48ab28373200c0dc4b498eaa1b6416280d3059629dc18c8481022a047c21d8e8c963f296481b91c715923afc32b8451207929661658ac8949f1d5436c8531022a047c78e4945836e200c8dc47ed843e150c5d4849d0b5615542b58ba50316045440f87ff105a0bc233dc171023d150e3d889450a862c7c531848f045a2d2451480b3058a28543f68b3d0aaa156452c8751034a4a742a88a4f082619ea5a4c48f0f6228541658657167a15542ac8a590ea206949519132967b195c165848f0f62467c93188a10f1e45fa58fc945163e2cf49468aa6968b0b1453b4b3d891e1d548c186d9022a3d5418c811e963f159c1118543128a2dcc58f930b113a1ff49494b1f8eaa122c5c58b1f0e661ce45d281a5083a4a8c2a98b190db204548c1830d22de0d1456680a3057a3afc78e803b22492c7e2b382230f6204543af88ed100206f40518acc946f200c3af49cf807602aa2a1c9450f62150c5b98b3d1486123c4b7c56724a1150e2a18a63146e158c247924e908304f48d045438ace088c2a18b5503121cec8c1830d16620b4c196884112db200440f45438ace088c3d8848f251a467c928889b113a22844b7896d232221bc44987fd11a6441c465810926ca273c8c0809d014247ec5a285432026120447391a515cd150e209841d0a862d324e7c567233e22743fe889f0fe61ec424792510446273c2b387b1091e49448cf889d0ffa088c3aa86d9022a2d240de8f55218a033c08f816f1cd125164a28b1f14c64da61658a14a6cf08242a848a9916a22a258fc48704464c2c44e87fd0ace2c7c949cacd014604540de4b1f928a4a3458f8aa6a317093c15a82b30f424a4a58fc567251a088c243930b113a1ff444f87f323060c6418689ab23162a224e7c319061a273c58f918b821604b40de80cf02a52d26285851b0a1a273c5a4807923154d8612782b92527083c1844945928a298c2b19292a267293c2a880b50cea104c899535f831a0cb2949c22d090e1ec42ce889d1142234c46592931429493e11687b1249d251624387b10446159c985889b113a228443787fd11a6441c4659361021225144a38acd23020274050936523f64d7a936c0c124d947ee05a867508ce11a407086a50d4e18d42f5804d0caa47ea9b2c73523714d8e42d83bca5ab09e402587cb1035042608492d4a527195c9495361814646029afc49315654d76308935b916a21529acc06526af0924303826ca577114495d5355846a16aa9a9c3cf09054d4601a805100454d3e1e7847ca69b49842cd534b883a11529a4c7f310920e729a3c5d50db54a9e3a292a6a68b0f4c23f48c78446146c08688c7241d4d0e09d817ca50f08bc94353418b72171436d52bd850a0a0432692bca67f17648d5533d806e4cee2ef8246a673222c44f5337821a06d299ac80110994cce05a80dea66308041d3532f832a065c011532d849209b2899c6a52266119a995c19923b54c662cf88c7a48a0572412c5e10db51fb633b80b310f221bc3f68825118e4c62994c6770166226c4509191220e232c98cd1a52632037a993c7990f0123163f288c4a64b1d1c3c053238cd61e02990c6fb0f5519ee33d84668d8f1b1c3d5531f8cf60a9a98ec7832637010474f5319852a1a9298bc041048d4c5642693139146167a988c02f01494c3e35e86daa61b0d943d9839aa617159c984c7b10b391fa616287e8a60f1e6c1a153058c860a0a981c7b307361d84980c8d3108d4bfe316925aa5fb046408b8022a5f7127495652f9814a18443efc8b50fbd4bde3a292f583364a9a93cd2790d494bce2cf924502b5498e3dd9263233d4bc62098466a5df19ac95d52ed85660ae43438286a57f19ac95f52eb8aee484a974d1090b3d4b9e1078178a5cb08e42d452e3873249dc0ad52e1816e11a2946c56725194b7e3a88552a5bb1a0c96dc62d0d614b6611b831923054b5e0868156a5ab061c0db528d8446123c16580a3233e4a3445081ef220e037a969c6f1026a13b2968c48f059a4a1a967c13b060d4b3633a9282a5970e6c94880dea5931d2c0ce82dd0689) (q (ReplayFast.packedGroup 6 0x9c5f74bff800651445df941517fe110c21b844f1b4a362c6ec8d7508c244b44308869083218eca078cb097ff2efc5ff802b1793096c5e44bff977e0974a2894151ab2112420548a5977e34345ff88a519c634245df825d0886113c6d280d917dd338e65f844f19c522965ff8d0d28a22efca0a8d2504ba096c66d8cc3197e2f0c2218437009a30546658cc7116611844524d2597fe343464ecbbf04ba300c64e86370c6a512422184371afa03645ed4c9d977e096c12e87a928a2193c35794150b9a1a6464e865d117e22d46848443182a359406c8bd6993b0e441c58c1b857a0b1c5784c03a8a235545f5844301b2367a5ffcd0d28a22efca0d825d17fe50645f54bff977e096c6928c030c6e18d45ff8bdf193a50946634bff97fe509460d4bdf977e097406780d317a62f7c2158bda98072efc12d8c03196e51662e68bbf0d321974147829b281e2ffaa15c6990536197260ac5eb0b9a50aa601cbbf04b60974a0a88bf116a300c65b85cd0d32515c5df9415019e2f5a601c5cd1806305434c94578bd6183aa0dcd0d28ae11045df825d2835515e6848bbea837506c5db8c1f9806036460f541ba83651565e180d317bd50a63e684189a43206c3f193fe9a1b2efc12e83bb28a22efc6908d0d17d62f0ca1483bd10a6215440b88b50c1e1a6434f8bef17be2fec217844917822f6c5db863b010e0a3416282769a1b2efc1dd94511a42236c42a88b5282a3432a29c2c50cb9511616282cd13653436a228d0d081551165df825b2889506666d80cf185d34365df83bb28a234842249419282a096c686545184be2efaa27c6c123c5513625085aaa8971b042e45449994250946a2544790c6201aa22ccb7019e30225e4c25d179134366928d0d0bd650aaa07c38d071e0e44141940f0501348612d8d210b9e342612d8d08a88720d43fc544181e21f02a1fc12f275250f689b8156a877176c3b986d4a873151425e5437809a01aaa1ac5c50dad4fbe0a593eea8671b048f35431801e0064090542f8eea1b72a16c38d071e357ca038cf2a857455465b5429a82a0e3c1c885e70bd6096402a8bd6a84f216446d5425871a0e44a11c64d012e0a22a10c88d115d22a64548610a83f18dc405541d8c761062989d313106d506e06780d11995506612d8d20a82f449c3e248a58f862292a0ac38f0722504e301806104b150463148728a81f16fca06c01704b1502e99a81b6a81317ac1e354058d2e1972a00c08101494fc636086d499170e341c781030d9a0b9a643c8c10cbd32163588c8388921aba61fc38d07224fc25fdc38d07224c125dfd401187e3214a008c8b280a2efc3cf838d071646ac1bb85e303ae1dea5dfcc8317f6321c13380cf177d50161c6838b06f132662e6915a99170e341c58c9906f230fc642cc8b071a0e3c6424c99987e0e341c79405191632161748c99190a501e36182e0a80b500c1c6820304160e2c3bc93f2a807177c8d55401a63632629ffc07f01494ff63aa86dca7f744641ee53f98d824d1a9fbc1d321d54fd63b986d8a7e7076c1bb53f1811a0a029f7c70706414fb62f593eb809a0f329f4c5eb23a54f9e27791e6a7cb01e40c053e381f204829f0c6c123dd2da633b8b68a77b145c9de53df870a1cec45552cb8f7a08ac16692caa7bb12ec28453db8c561aba363c6cb0d8d4f6609e817aa7af1e8435753d58ab21ce43d8822326160dac8e35365845a02d49b2859ea7a708dc1d053d1834a1d442a751fb8f6247ea9e7c23925554a46948839ca79b08ec2d553cb8e020c2a9e4c7b10ab216729e3c2350b514cce116848b26654f16378813505f54f0e18d9182a78343fc97653bf86da0d6454b53bd825e1b9c27553bb907a22c29dcd2610ec945e60469178a76f1ba4386528b8446062c2ad928b0b354ed654393b3825a1ba417d53b18dce4ea446e88a3111a167c0f384eaa75f4ebc562855b142d4ebe2ac8567141d4eb60a38508a5e708a497951338e7244ca9d5c22902b54ea6373870ea74f04b40978a80a74b04b49cf4195832a07629d1c10101fa08629d0c1df23b2065c143539f8f6e08a428f92f2a3731ce42ae91b8a73b089c9cdc35f11c145c61c7830d22e14e661c6819904314e5e0cc8342a72b066c9c9c4230aa12e2e9c98ba909162e2a9c9c48f091a2e1a9c8c68d0182120a9c1d38315994e3e03b8246a71b0f0412352a5832e02ec95247ed826a1fb29c5c011048d4e260e48814a70f0cbc1cd883d108d4e160469380a707123c564535da6ba0ef29c0c64305094cae1b9932aa51f08bc94752f78ae24bda9bfc19923c94df636186daa6f708ac8d287bd232221141ce53798316157c40f52bd974a069495e8342a6ef02d410f848b26164dd688480de819300cc05540c783120e1410f80c90366031c06787f90fe6054a064c7ff0ff61fcc3e780c902a54dbe9b7819f05bd4dce2ed86d6a6e3012c1264a438d1a290a9b7d16f26e60b82961c64b050d4ac60db81ed02a54a4e085821d036d2da616286a4965f4b0c0de45438eaa150c5978b730db24dbc0cc92b1154e0b2c32b9293206e40f45b7855d16d21d449b88551085e4092958c57325621ce45b453738d96153a9b7c7550db24dbc1bc8ff8a56315542bc91b925622dba9b8c4870b554dbe1658aa6a6cb119c94fc87511414a761699176a4a30b4c196524f8ac6) (ReplayFast.packedGroup 6 0x320ca3c8c7528be36d425384c91b8605bc5f6802b11b6214c42d885d0fb6106c005806a8197377ca3a8ddb0c9e52346c483af131e320c5da87a70b1616042c894771b860fec5f6931b18ea47c407580290e4e0fcc1f08da30d5a35cc27384e508c20134a3d886d10ce449c1e580d7019616c45c5800d0e22021446c87f8a8f751dc6e183f31b4652346c483e11ae611846ed8635082a367c29d8c33089a3742a3bc98f1906084c102850b09c635cc1f2931b02f5376ea3b947b1866376c2288dd11bb651ec61984cd089e355aa3dcddb1bbe51ec6e8949d1aae51742668db4a93b51ec6e8898f0882368ca2e8db5099e31d42638dc302de523aa3dd49d0ee6320c1dd86d9198611142e086c11b6a51ec691c7271a4552862228410a93b112c6ab538d8bca4e32a46c58f0b1a52346da8591293a10a400e84bea93b52346da85c523d551ee2c785911b863504a3d548da91a527463a549f802e4712a4ed31b1bbd526e2e890fca93316342c89497812e1934214549581ee524e36182e4a91b13446ab8433099e3742a43c7770afd27f63aa857e93ef005c055498fa90e370c4fb8c33131e3624a4a8d7307ce0fbca49498f990652346da9499131e1e9c2c5858d085a10e46d186ad094e27f44f95495990652346da9499292a355c4fb8c33131e525c2308ddb088a368aa4cc58d0b22129c4ef5497810200bc2e88635077a214c42e84a7083552564fb8c33290e370c4c7843f07f6524e6d1948f81a22fb24fbd48d1b6a162c2c6898f13ee1d542bf844d03a6355c2688c74a91b47ac3608ddea90f377ca3a8c83094e162c2c6850d13e527f624489f493ef521c4c787a70b2227dc63a89fd0afa523424386ad28f2355c2198d89291e04544c5548f8b1611846b9948f292312344fc548f990614341f08dc2a91b263c4fb948d18e927f64fb8c75290e263c4fe948da8f2368c21f8d5693fb162c4fe859113ce1e9c24384890d5a28024fbcc830b1a517c6da948d094e27daa46d48f131d521e4c7948d290e523e2be811ea91b31d44c7844b28f2355aa43c98f088a368c2c5859113ce122c4fe498f931e37442b18dd10b1616342ae89f2a8e70b34a394cdf8bc646aa4c7cdd10b1616344c789f70aae27f24c7cd230f3a263c3bd940304ce30cc66f80cf17d9263ea438c751ba2162c102820d0b1a178c8d58c3303b6263aa45c58f0b1a30d2a44c30b0641521e3ce945b290b4c6c3bd548380860482a40c0f7024151f60088428931f06b44c88557131d51ee2718d72a8d346ac0ed531f816e4c7a641cc831a45519e29a86d8a8cb163c2c89469091e519264bd46b0b39320e3d38c9728ce51ec64184450d5d320e3d38c831ba21e742c5858f040a08342c6947d171e157c2ae8a531736076c335877b02323a7aa3ecdd10f4e158ca3e947f8cd61abaa3ec58f0b1a155c5ca547ba8ce1e9c358547989a251de6ef9475a8ba36d2a39c7bd0cea08ac2469471995e0e72a37c7bb091e467ca35d26f0d4d4eee39f93bb2539519e64b858b0b1e337ca338ab7172e0b2418c8b60a8cf337c2c7858d28d62ae45c894671b4651bc22385571ba151be2c7858d172208141068c330536376ca2d844503b637442ad8a54a8d7325c2c7946b19bd51b612d82b8a8d70b2c1668319153d51a62c5858f0b222de42468b96a8cf163c2c8946589162deaa31c7bd072d4a0624f86b0995f4a044254c9799be1e9c10b858f04b6099c64b82b917da26dc06782a5186632bc046938113461abc15f89eca8c34c043af44c581f21312a2fc58f0b1a465aa2ec6c123d5465e07c84be986b0ee48cb4c19986a183a5fecc19246a2ff2a2dc5df262d5166337864108a951563d887648af715ec9e354518ea206941a154498942494aa16c237063a460aa12c5830ac62064a0dd2110e1d50661898308a82b4d6c3075407809e092a33cc24b049a19e4478c6e911e1501641e832ca2bf457ca0253ad8a5e16b26ddc7450a9501f603e87c082cb05d40b282189b4b020402687c09b3f020420c4d8b8bd601341e544198c6a10626bec637052a47326bac7470ef935962f693709abf17ac3084d55a22a1f126a2c703275935061ee8057082134962a291ee9a1b0a946694d098f720e64671cbef0e1d332e39391a8998f175436087230db5330e3b98c9d8bb61b72645c07b051131f60a8806a986b0b141254c1f8c6e197a60ac7270db5302639386d898071ee43878bff873a2fbe42788de97d71ee41ce4bdf8c5e1ca25edc5b928691f463e8885a9793322c5e48bd717a631f42688dba97af0e341c7940697a70b44a164bc9871a0e3c9b54bbf8d2e183a5dbc0810831229631b8635195a50946c347cda8a22efc45287cd176e30bc12e802717d52ede5df825d114a1f345df8bb7004e096c6044bb7977e22943e68bd3176e096ca0a8bd707762fbc5e18c15116e2304a2c863517bd1f3645287cd00562f245df47cd97fe51445df941517b61f3421b843108152f6ea288c0319b51f365ff8bef177e50545ed8c1f1a822f5c22187cd01b2330a5edcd4517b6110c3e680d9198d307e5f788a5004a1f1c3e684431d3e357a3e6cc9d19951f1e23087c70f9a44b25ffc25d177d2fbe4528bbf04ba2ffc5f78c1f17a72f4c0158027181d2f4e5e9802f176d307e5df825d0882307ca2a8bb6983f009c60f4bef986a)))) (q (q (ReplayFast.packedGroup 6 0x46f436f801d256516d698d8c3c89c7378c6eb87591a7d131698d8205187a378c6eb87591a7e07448c1838081e312ac004800701e10afe0ab9277073103c63d386af019603c465c82bf0d32349a15fcd1f0b1616345d38557175503c60208e9f04b64c5c2dc85bb0bca13146eb82170f4e0ae42c5858d1bc633a434c82bf09c603c453244e38b1a164415f84e3293210a40478c3918021a641478ace89c7081422d84e303a21a641d38acf0a770b1c5ba44e39b1a14ec6dc42bf958a2e9c15f8b10895732040038cdf17f10026003945b28062fe2003c007001210bca2d86388013001c06584ab0012138ca4c8c430b9a10cc62a802f0f8d138e0048c81019612ac00480072932310c2da8c6b18de138c62a842b1ba1138e2f18637052a4ba42e684e28b6b00246408007001216d4a2e8c650866132462a45b5801216d4a2e8c648b6b00242638c6e89c700bc2da90fd0d6a4ff2004c0cb0956001c256800929321f8c271945f0f3a08346a686bb1ac633d44ba834329291f8ea2f85cd2932138c6518d431a9a090414a86370762457c2168d4a89c75264271802f0b9a1f1e1de8637052a01fc0178b8089c74c6c6594323a6b6474a004c4ad293200246558ca328be13346534009852a090425680cb0b9a5264a2f87c709c635341d88323117a002466044e3a8be138c98d84cd1b7d1f1e06585ed0bd64c6c6b845b5805e0eac31b8295048216d48ae87e10ad24ffa271d31b1bad12ce01391e0895b179498b44ab8fc631e2191c637102e202c6be86bb064633d4a4a8d6281e3156c5d540099aba328c31b915a800f31d407884ad005e001c22584451982034c6a54007804e00bc06587a70d5e00240038d5d07f62fc2003d45f005e009c06587a70d5e00242558007004e10fc1fd8bdd178a2f82255cd4d07f62f8a004c027005e517c5df80091b0635345f183e5087e35ac3e38d948013001c2598d85087e2f146cc40078b9a00bc0048003000e351c6608d430c6a0a6c8ad88bd10ba202c255841a896710fc5de85cd004e00042c5858f0c6a2f146668be10d320a6c1f2915b1ad217ac27184b3172d2f1601387c701a62f141f28cc4977f517c6dc8d5d17e2371c21f83e51b5235dc27194648b6311842d844ad81e212b4a2d87e3a636378a256c0f118ea032c3d3864f0d5e517c5df87e3095a1a6498d8ce88fc718d404085cd19a20a6c8ad88c30fc6029406781a917c601e408f497b894e2b02256c041095a3a7c67444ad8c6a02041d785cd0b16163414d915b117a230c460885d0fc6106c05280cf035215fc3aa85cd0b1e129c25684ab12f61f248ae80470bce17b42f5919917b209746474bbf9992344413380cf17b92ef666480d31b012e062c5858d10b6215c3f28b80975f118445e885d1b3d2e0646080a50cbe06a44fe4b7b8bda012c125497583aa162c2c694868cf3190c14344af845e1efc1ce917d245d03c663a8c5d01e212bc31ccc6101a63112257c4af18aa00bc06585cf077a215c460844518f218d4a158c44895f10fc25744b3917a22fc3e188b5079a144c30644af875e032c97487a70b1e16342c88c6108c2112c63c86ad0b9a18d434b8d9f12ea2e045bd886710ba444c1df88b5117a201c30686590d6a12bc383875523d61b547ad40f198ba31d40658c5901e218e462a84b3089631e2259c5910b1e48d462083e5177a012c01384e718ca08fc04083af25d2173431a84b311662efc21f8c6089671f04259880a8c7331d462e80f10b22163c62c9235188208fc1d780cb25d2173c01783bd10b218e463c8635100e1ad48f584ab18c918e601785cf077a215445a85910b1e4ba42c586110c1e1114630848f091a03445bc8bbd0a1e0fbc63540f198b20814106809b1aae07646198c55019603c45de8057233232042db85c10eee1b72078c02f0b9e16442c78c59246a310411f8081075e4ba45d7858100960ef4640885310aa5174887885d0f8222d4632824d083604c407886110c1e18e43da86789aaf31646ab8c5518670f945de843f1865355e06580810b9e00bc1de885310ba106c31a8c790b1616342bf8773190131d663a8d5719014ba62c785910bda17ac620923518b1374663083fb01a22ef26abcc751aae374497483f31b5a0fec0688bf4a5d3517c6e684c71b7d377e0b891ec9ba331d4a2f8dd11b7d376ea1093bc9ba3355c63a8dc3899a358a6dac011050d368e3f7888709d9362624580b5045a4ba40704d438b1e16442f685eb191b323491a8d429ae748d42064c938b1e164464992351ad935c62c78591193648d46bd44c58b1e16342624d5798ea375a64ac58f0b2217b42f58c95246a35c263ad31b18e9348e01780a50fca4d8a641c6430cdd31d6a2e8c6f18ca13342638c5518d60fec5de83f3186703446304bed81ee0b925dac5e3271d263e2ed938e8197032c6d1898f1b862ed46ab843f17d9032e4c78dc31bbe51746da80cb098e3742065c0cb131e370c6ef8bb51aae51746da844d186610cc6c48c751ae60f94a474c7589c611842c5858f0b22146c5bc4bed9ba2377ca2e84c71b69263e4c78dde976b377ca2e8db50992370c4c7c58b0b1e032c0a58d230a6d16c602785f10795139e2c7858d097e47ac00c85c1233113960ea811e82df04bc11485150f62035e923859a8197376c0658d570ba252346c48635131e) (q (ReplayFast.packedGroup 6 0x48442cf541584ce176434e90c926f61d648708e77088e4ff60678ef2a77f06641a0537b8bb24252898c5e314ca17648724a65a26229949df937aa7bb21646dc53bf8bca0a3c14c829b0d3216e42e5904d1d823eac046828505460ab47d08f7ea6f7178c9bd53b186be2b3a9cac2c114e94dee34c930b20a54da61b48af4a26329947dfc5e320ed385670a835f06922a6a70aca8d06aa2aa2709c0fb05c5299670a8a650b72172c2f2825b04ce3efc14d8299051e4ec470985ed226239347dc9155011a22cc9ca8284a2631a7c2dc85cb18323e8470d82a30c71384e06c8e129f7f178c133825b0bca1a7c2e5930b1f124da483f4a658d3e29927d0c5ed1f1d29962e5879b0bca178c133877d1f4229949854f8f8c1e22cc45c910f10b244c41de4e159f1e38547df82990bca178c12d826726f54ec67688e93183237ba9bdcf8926f641fa9cac2a3221e2dea9bdc5cb26d3306472c4fbf9f1e38542e5879b0bca178c133877d1f420b2c532c36906ce0d6c532923b16e93e8683e8fa11832395a70acfbf1c2a1a649855365805e4ca6a0a83bca6171e6c2f1877d213d385698585e50bc6096c13393290b9638549b1ce79183317b460c4e159d2e033c70a53299dbe033c72e47d19b721f445bd530b9f7e1e6c22384430f024ca434c8acf0eb2178c12d8267215e3e649858e72a6531e6c223878126523efa9aec7070db14ca62f1825b04ce427c2218f9b21664ca473c535b859a2aa2994cdb910a6443c1628b7a9f7f3efc99453558fa20ef2994c5e304ce39640678edaa6333a4c0678e12a29f033c72b4fbf888610c47df9318a0f317b43074fbf8b72178c12d82671cb23e242f6804b229e3efc04682850546092c409881110b223046dc8c990c6a41e28a7c5ed054a18dc125914f19314c662f19096a57b18d4a4d509f959e4af41af836b154a43fc5094f8f84b6427c7c7530d91aa1c3a84fc5e50bc6099c84f8f911cd24c2e6dc85ed26154af65678a97257a0d3c91d8aa49f1f172c7c785ed0bca099c84e8e67183336e4025885310aa443c45a8c18a6174d6c8aa52f5802e0a12974c09505094b461568282a57b284c9df8acea567173c9ae52a78a2e50fa945c229263149d628993b0a12302f4848524f85964ca288fc645223d171e37d85c6a43300bc1de4d5d8f5a35728aac5cd22a944ce2ac9132a3e3122c9b251eb8f62493a8dec75125792d362b48b4ca1cf144c873496f86aa25ba662c5f3198927be90c89ee98f308b463c5169871a45a288dc5d1223545662e69158a3330b349bd515f86da4a328adc22d25a1367e2af92749033160c40c4cab852a367a0a1c1431955440609d9418a1fb1bec9ee501d8ae64e527abc22126193b8e111930a9cc315c49534df58ae64bd2479c74f11e5225e3df8896991312546444ddf8b1a44026e8c3791b8f0e040cc83449b73173c46d4da98bca46aa6cfc07f0c6e09da6c6d2ed0501171e2e3910500460f5c2834d81902a048a6bbc421017611fa6b8c70326d135a62f985f50f55357628c94249aaf1ba417c4d4b8bb209b26a3c56f26a9350e2ce929f08d135060cd854e9a5f08d42d34d278f421e6c36792169a1f1d246874d11840e07fc0ed4d0f833612dc2b9854e999b19142144cc58c7a174c2e44cb380b60862655c2550611329e6538cab01a2036475b4cab9bea034c7154ca7a03a39840678ee2994717b41254c9b844e055a64ac3b50c06461a61cc51318712e662c185871731265608989949927146c2b28f5c99230454089898893f7129c2af8f5693df27bc4fd89ef0a222e62647c2d305d9323634285c8991315ac20e85ab03fa08042a8879b223131e616280b3091e4dd48cf48f78f7e23da63ac6570f5e1a92637c0b5091a19d42344c61847616a262ec08d050d31663cd877a988b19d4a374c43a20605e25fec4cb09ae2ff46b14c41844606da61cc7b7275130ce453884f22f53056187817c980323643874bfda8ba35325fcc7b725152e9e3038009271a181c5fc8ba704b6326a5d3cd63020e135c64d8dcd04ba2e9a5fccbf928ba324412d8d1497f34e3426884cf0996358c6a98d511a161c9c5f891a90d8634bc1748cf497e3178c60a4bdd89aa37325dfc4d5099e36ba5d3c58b0b1e1e8c8f88ba6977b00742144b81977a323c12d8b80977b181c00484e7177a2efc2688c9307c22f725f0c3730efd2f762c7859119192f6607b8122977f132c5df4bc5820e00224bac1d1023d138e4ba85eb0bda35c42f585ed19262f642718bc525d12f662f585ed17012f165e28d4328ba13445de4bc58bd617b45c083e10bd617b412d8c8e977f35c4a2e8bbc8cb3215c460865892eb17ac2f68d7128ba25d45de84c91a8525d62f585ed0c0e51745de84cb098e001c64a844d12e92ef62c78591192248d46b54ba78e5614da5c0c58f0b22343c91a8c8892eb163c2c88bfc8fc7443c3e947c78076048231cc08d0509138e3938dde898b16342c8808f08510026262803d1d3e320400484c509c6111c22681d3023e163c2c88079081648d413645b59a82101a271c009098a074c08f867b089a111c0b68410898b001c2da8bf889571f0c8b540f184821734a0f40098f3a002425594850956002400380f1098a16d431c80411d3e138a31cc7a70f3a085c10681d12356096c15c838106fe16e42dd92d9061a) (ReplayFast.packedGroup 6 0x536e1638b670aba2dd2a6cc2290b32227c3f981570216298ca6a8a2ca3ff47fc53147ff905a1ffaa6bc2bd16322b644de8b1329ab08b428f94d38dd253363db94cca9a30b2c06a54cf881610442919420a99b506c2cf50cb8f7652b2864d0c90d32432aa10c68d0f521e9c1ee9193002e5082a65c59f2993227ca63c82d2971530e08f8f51a9863d42a62c2d31aad385e3cd8e16a9871a7c34e8f669ea33d4c34c8f50a983044c7b486991ed552e608982f0a96f1ba43f787f51062237417c82d3152e0dc456794af8f5a1c3aa55c51f158d52a63db82290a3e167a4fbc00f13ed529e21b847ea947269c28989a2a91f147c28b8ab6a8ef26ac56485151575206e249868e8fb31f6440d542180be4bb48a882b2a2d7204c431916aa24331641c04fbf8056526a77ec22f262939de16289988d370b145334633866a025497642cf866a0a1a06aca650bb20b3c06a8e770c66460c11b823313521a6c50946338bc6176418d8acd04ce091418c830d0c6626a41128a87025a1ba477e94a728ee3da40a888269cef0b3c2ec85e320ea035453282cf154a17642f185e5068e3efc5668267048a44844d48313150e1ba473b8aa5159a0d1c3dc8671058208ac53a83990d1a21244268ab111b221dc05a94ab0e2544865668aa5224239de06c8e76a2430b0453a868d068e1ee41138399109a1fac42488d9224218ca9fec2272951448655880b50296026ca3b80db29721c527dfc5d90bc60c545438fbf063e26a27dfc12d044e1e84394850b2946056c3f98849112e523a34dc10b023e3cc206ac0d5059e508206acfbf059e2994a5782670bb2178c73b839f06360c641869487048a1a6c34e85d90bc64ff44cd80cf01aa1ba4a5b8ef328ee17642f1912109ae3da2a5bc71311ba228c2cf89a70bb2178c24e90c8a7fb0e7c18d8319061a521c12285d90bc652dc9fe54bf892e448aa5bd4770bb203542f194b9296e4372a5cc1511ed152de34d869d0a1652e446e88a30b3e52e446e87f50a1652dc5428523150252ee08992a6a96f04b4a3254af859e099c2ec85e31cee29942f18fbf059e096c1338245295e1a6c34e85d9296e0b34985879b133e033c06a831314fa1ba4a5d8ef30b7a16eca5a94bf02f61b7c0e889cf06ee44940458344a97f083c88194bd811a0acaa5dc50b0e262374451859f0a622a8aa5cc50b0e2952de0678ef3029651dc0898f68a96b08040e69125056552be34d869d0bb2178ca5754b3a48e167aa57c7a128f21ca418a831f295e52c6166899ea95f142c16680d514fa04b42978aa3295b167c08992469f0b0dc41724633a7fa39da167cfbf0bb2178c53283470f421a64167872b159a18cc7c289a900f2392a7c2c5e50bc61a642ec87a10e562b3431985cb1f0a2a9492c9183158e08cc3db88c714254ed6374870e9f0b1a643dc82270732212441a82c114ea196c82c8fa11f09196e124824f276918ce0328d4b04921a642e5865b13524b6455287b907061a6449f89410ce20b041158a7507321a34127884d108a2ac454388770b121ba431988aa8cb7196c552925923062b1c10d82330f6e147c50980d9019e042c2cf889f113a1fcc3fe815703da06ca32dc7b9044e0e64424882d106a23649d98a8705e20bac0a882d12752451455c42cf9f7e1a64532825b04ce091432d831b06320c34566869913522a1c09686e90bc60b3ca5394ad01a637f2a56c699274a2b1c24e8e68a94f2a1c4d485bb28ee52347068e3502160b4ca52ca1306de2a5a167c6990bc6179406782cf0b963a6460c8ee0859f26a411283930bb2178c2f285b90b6e51dc16782a30d1e3bf4413850b081a11cc2084efd8f361eb43db8acf158e385e2bb877a904f1c3c46e87f528c90b3e1678827221e2dec0898efc8cb729947df86990bb2178c1a38aa5294a2b34a5389a906262a1c37487b904ce096c34c8347058208ac1cc8849109a236443b8e168c6718cc05a869901b211a42f59155116622dc40588c10e6a196a70bca750d1a2ac405a85d90bca19c470b870f01b252ae285846907861032a53cfbf0d322994a538aa4a953147c98a54a7868e1a642f285e30bb2099ca528acd0f72089c1cc884d10ee212446c825b0ce20b0453a868d1562529c70bc5e30bca172c70b8fa11cbd529e05a80d900ce11a41e185eb081a455428588b30f864ea41e654a58f421ca418a831f0a162a1c4d4812d0a5e2b1c44b88490fe6044c64d54a3844e142c06c9315291f14bc5634fbf9f7e523aa4ec8150235523e2ec85e321c9523617082e306de51d2a43cb450d1a44c29b1d22f22fa225a98ac7bf262a225a7dfd3631f7d384e3cd824f1c26111c3bd54858bda4acaa3cc2cd154d384e156879b0f4e1e841bc83810332073470982b0a2630e4c1a389ab15122acca3c812d0b120dd41b88a1522622a62a3dc2c514f151e62a18ad0a8ef074408d9475803a02aaa32c11302ad4d8e133825b0bc617942e590b326c63e6a597c21d165d384e7098344a6170b141668a6aa263042c0634a6594ca44c49859420a87f051ca15c24f061150961279100a843178c2ec9074a617178c985541f8fc22042a0ac6e90e254ede2458ab0a6171764985829921294dee06c90848fab1f5446d530b8f361df49bd930b0d361a74a0a935b06360c648d383a7061a2b444d68acb04362a2c28f93b72833))) (q (ReplayFast.packedGroup 6 0x46342cc48fda48e1662463c565044a1edc47e80cf118d23f6085851f0f6e23f4a59554b8cd2496aaa4c1470615551e250823b25555156085836b1dc6159c44f889d0fe61ff40aa81ed18810146028861f28aa496aaa2c36b103551563348050a69b4d34a2a55438f6e4ee2aa0c13509d54ee62b38ee306d64ee2a9fc7792799547e3d0951e90731ba41c3867121fe468c5a78bab05a61cec3d688391aad54f691d91a304660d1c2a14a2d8a3e1edca6a8a2d22630d9c9454a7b8f760e9c1a3814b2262123c28f822929aa167c44e88d32516281487f91a314f62a2c39d875ca51708a42cf889d0ffa042ca59928b2a7707b406781b2a7770e1c9dd5227a44e1672a9cd48d159954de188872aa98b0af456c8ae5025a5312a9ac75d0f1a1c3aa99c2bd144d52de5668a87142604b4a5b92d7843a4b5aa98d29f18dd54be00892ecaa5b1e8418d872a8d370b2c34d552b85960b145395529a2d6501a4cac14b02162652a93c7b10ac6166aa92c2c713ad548e2b585a4aa43129c275551f8a5e1ca2a8ec5231ae1546e60d930a905f047c41755198282130a979c12d25e523f60f688fcaa2f04b46ab55158aa2152c0cf91e2aa27148c91a5511858e2c8a942c7bf250a225aa87cb7313ae2db4a86c7b72625542e93b8c9aaa131b9c276550791a6235a989c229262554163dd859eaa071eec2cb55018ada1542a7fd23508154c4e9d9851f262553f660d930b272b4e5455240518bbe0142a7dc367148139be31982189cdb39b434c8e6ea26f0f3c347415ba26e056aa7cc75920e153de1ae9362988716f4621419d834a067426154f5877e102aa79c147061153c6292872ea9df205c65554eda3461b62a75c2cd153953a63cd83730f01427e1a3909e81b7442406d54078be2501aa6fc87708d1535e0ff8506a96b0b3453e548fa91e51daa4fc22106ca2382971c10b02a54b46a6f855083cf146456641bb837607940de415d8aee2b3a0acc15d03ce0562958c189022a48a2532c21f0ace3b8c40d889f113a033c3f987fd256125be0f681b6913320d46ab481b8ace3b8c8c681bc88e71ec44b740d5a46a464c159405194ca0354239881b00a24b643d085e30bb200dc12e872b1f5e460c10092590b7216dc44c94b5011e1a3c249847f07de0f3c4f7916280a303540288473258f178c7d7405194ca035423980511035419616594ce80a317942f1825d183601442ec87a10e5601e41f580330b7a1e842009163258e083c2839064a58f52d431987a90f4e0acc10c808d220a419624e89ee80a318cc34685b90f361e84028820f055e02e418480c929ae075c2148c591a824b1c1bc40518f521e9c3198033296a014434685bd0b721e6c159808d224a535c01181d708524e8c2a74e138f724b8a40dc47301aa299440d9065230607fc6a592d11c25523615e8b18a5a316e42db87a90f420ab4a4692d09d971a647655065a0ca352aa46c331293e0a12832cc1b055a384e7098ecd051a3ed27d7cecf053641da709c29b051e3a7240dc47301aa29947098d4b230608cc0fe85bb0b7216dc3cd85e3007a53447d7844718b20dfc1a2948d049e206a7d7c03d0b7253442f18faf01b2392a7d7d065051e3eba709c47301aa29943138d4b0b76178ca748e1318370b2c60d54e98bca10446a5840b0f42178c39590631836142c1e186710d1a48d429194daa0c741cc832869920c54b8e11392e2a9cf0af458d514981164522a6bc0c903ae114aa68cc5d06de4492a67c2c716e511ce1338472a99715c43bd49d993b2146c5b754bd834a0d12a10c0b9297947fe2f68b7b101a183a6d1c52f0a620c8260cc2c70f932d742458b6c88e71f2424e8472905f044c28e8f6288e70354a6887c904b617642f2882f081a11cc1e185e30f421ca46d192d91832387e70f90dd8a3a14644fc4e1f9752146c4ff4c198b9639c486e90a918323e5a6d1c2c70ce2536c5b9851916d920be532834701aa53443e48da30bc60b1c243850b068e387c1cf92d9061a47fc41789f9138a08b4a69482f844a50844178b2ca8431edca6551ff868e1e6c5d489ff1662150c09683750ef615c48ff94d89c3f142c5b98b6d045a1edc2cf889f105a2364a5c8c3913ae14ac5b14da38a160c6c18a831f058e2db459189d7045a20be096811302ae1fc441582f08f93534453285d90bca03541a385b7081610441e1850b0f920e7c6d1852f0a62148c12d830d299e537415e8b1915b22c1409686e9297213b4446882e9b471f241cf85e50bb21044285840b0786178c12d824525b20c3418d8e1f0d1a0f3ca6e82bd29ae2c645898ad9160a036409686e91b464eaa70fc5b90b6e1ea43d3868f0c66508427b84ef04320abc05c8e1ea9cb08a4a714e1fa9ca387c06780d91dd2075c0554e1f9cf20a3c70f54e58f36153c6668452a9c71ba46ae54e185363a32890c1131ea91f262f285d90822102c2f185b71836096c3e494cf046a168c89047c998361a3428583c30ce21f24a6dc2c716da2d745b9822d016a122c3db8469253e167a3e4cc1b0c661a342dd85b70f360c7c294942107ba08f400c81cf0392478c62c854f29b64822319c2090c660aca2a1c5431759043e3d680b50b12089438788dd11aa1fd443b81fb27be22ac0ab815b08ce039c04287390216043c033819383261f22a6fc1a503360dfaa6ec2bd1379) (q (ReplayFast.packedGroup 6 0x1b9c09782250f6a209a890c14b064a1a0c34680510f361e8446692590476469c9d394870f6a53ac89084870d3e060c2d58ccb1502505446e88d5111a20c46ab82d10d9e12949de848d1555448611d9120ab4f23649d45121893a448495586d895034e9c54082250dce209aa75c7b5274e0894a7595858dd2209a890c14b093a494c08f9120a9d7248c8e754b5864a1a3429194b5090e060c24694eaa96b0c9429186870d161a3402887a12b0a53ac9ac94792b4a52d437495a92b4e0c92ad4c7b50d821c3c28088dd078621dc63755a7893a4312ad2c24f028e44f4ad0c6cd06155616ac983249273093c18a94f2864b0c9449c9531859a2a8aa81c10b06ba0afaa56c2db06154d6e01d811c92730c9449c93a526b5528618f87a1283550fe127831504d9506e3179584a74b1e84a58862f2b0d4d6e49c832526b61a343d0947929d652c4a1294b5274a144c1668a9ea74b1ba4166838709121eec2c1879b0ce22a7c11680b523e204d4a828413113e226c44588ab0f9e13ac0c2853d094a154c550535b864a4d6c28c9478a6b724e419287bb0d0e1a2c34680510ce21e84a3c94eb29624d6424480790a56509495191b7296a0f0c25b86c10dd24e941179505113e2364a0a8607045e1a34a7584890f363bf46ae834726b61df43bf844b29414e96550822d016a155c6a15359859a29fe49685c89273146c19289390d1a53ac2448a7ea1970ee41da850094ff432c11487bb14fe52d2865c051049e0c5453dc62f271e09b249cc3250d1a24e424494ea9273052c53d948f12724e9c11490ca969301941364a7b85461a34192893909c229ea53fc12d295929ee11487bb28f253aca5a851f09125414989889b2a52569249cc14b064a24e4a47868d28f253ac24482cd0452541444f88d90f76567c54f4939849e1a1c345868d00a21e840a38939061524ee1dc86cd0b9124e6114947929d6147c2449505113621bc1668c6f125a0f0c2e486cd1a890c9696c86830d0e1a2c34680510f4221c4192893927860c6c0fe8233074624ec4d395a3142218bca96872f0da2047c086866f06fe3d448d88401055a09b249dd3c3046607f418d92d90d0e1a2c34680510f3619c43d087bb1276268448389810c5e54b439786d10d82142c4d691f127aa104c53f493b86361e8449d850b10f124ee46693a72786086ca564939864a1a3443888cd25b229ec4d38aaf150a2adc564948f274e4b644d38671044a1ed43748387127224ec0878acb2346284408592a694f70c943468871119a4b6433885830f7629ec55d89ab156651dc544812f04520e1c378859f113e226c44588ab09d612942c1879b0ce202d48f887cf082614f40c28553158529ee3dd83250d1a21c446692d914f6160c3cd86711342266c4d18387026a1ba411680b50a26167c8f8889f1136104c44588ab0f9e13ac29e8185094a29fe2a989a494f70c94346887125b2523c46694d50f7608a42cf889f11b24ea454048cd861a2d2412788cc864b0c9418d89498f4214a443cc62f0e5d0c9619287a1287e1a3443892d913562b2454487bb025a146c11494ac864b1a344388707064921c6247848d155d0c9602889490f4250fc96c868d14f629fc4d38aaf150a1ba409683870b121ed43cd8671016a0894637887310e221e443a883511b2234c40287971aae061419282d1152a43fc1a0837114220d1c565818b0e1a2afc34c84b70a9e15543b24a7f94f61e84a1f868d25b21ed4acb8a7f134254c4a814a7f8f6a08a42cf889b10de29fa986d313274a4d64a0a4a7fa9aa31bc53f4a7b8f6a1e84a1f84e125b20a8ca948a7b134e2a1437493b31062565c9864a7b89c20a8ca9492d92b2e1e84a1f86830d1a1ed496c8a7b13361ba4a0d950294f71ed498982292aaa231c44f8a0511b208cc388869914f525263d0943f09c24b64343868b0d1a0a8cad189310f76252448384892b4208a4a9495312aa956964378c6e920f241c2e4494992921722498c9310b91568e49e85c8ab43473c4839313124550fe186943ea48f146c114810d248e483aacfc51b2751567639f81910a81566e0898115130156668828506ab2f147428c89a6ab2b1b0436d5503aa0a540c90782290ac626048d189ac8e2b154c56047118e2a1e1c38855938a46293aac8c49d2555563e11c9578ab1b0b0453b558b857a2bbaac4c19b0985561e18f95858a6a1cbaac1c19b03b549361a7924cab03030c10c557f8ae21542abecc01113d55ee08a84dcaaf314c42d65577913e227446c88d30e1e1e348ea5575894a154aa8cc5072a321402ab9c0910509425611488fd0b3207b4096889d212a28129f4c229025a23f284ac7fd188130063748c00a1031d7c7c4c803036d2036840909520fe3e24a03880d27d155c61b188e0a4fb1554a24856b142a2b0c10e810d24f955be1af9362aadb136c2528d44aa971ba4a0d85968c3f187caa5556b845235743c691eaaad304340dd55678aea4aa2ab2c78d0eb5558e54e82c114d9558653c82c11551557e4cc82c1133d557655182c114e5541ea83870eaab750f438755598376200c3b2555782165512898c7b70a3e44c2aaac51f2aa71edc2cf522589421aca17ac83105e923c654c8565031248942cc432b8f5a2abc54a8a850b121cec169812d11e10bd641d82f5054a0caaaa8c31b24b1553e29185acaa9b) (ReplayFast.packedGroup 6 0x1b043ba862d0a120f9c359509fa4aa0e8c1a3918303fe07f43db950302ba01443cd8671213e26a44c08681022a159490792291342227c0c591f1110a2694209957509b9427e08f87b72a061e840898f2d213e14dc34d8a13123218b490b94df1e6a3ca4360958587ce142292ad2552a07565c4d5851b15914956186815d24aa2b344d58ac9142a2a24340822d021615940968ab3091623f292ac30d010a1e6ca818a73134e2844542822501660e240859255025a1e2c3d6815715961fbc41887cf1aae06140c482d1152a0dc41a055038f6e540c4c08a052a3708a408755038f6e540c4cd957d241d540ea3d87b702ba546ca8192bf118d540ea818a86aa372a2ca81c12d248d537e243866b0d6551ee3d682231919207e0c48353103d035e114851b0226158c06b5245a48a166a9efc20706894c5631e866ea54f2b245688a990e7647aa931c51b045255ac0878a8aa4ab052c5088a852b2e495284fc51b2ad61a6c50b4e77a4221c42646c36b1919384e1f3913c92df25bc0ab4c8d8ace55dc2cd4c418a3a4ef426e888311112f7e9ef873b06b22506472875e9163161c6cf8739112a22c2161c2c3140524e612d830a905f1a24646457b858a29a20aec0850d22546c96c8e7702ba4f0c18d955104660e8ca9583470f76146c2bd869b8aca043432dd20f113a1ff462081ed248d15ee1628a02878b004c123415d810a1a44a8d92d91cee498c3da851d02ba4964186869b032704b43748225104d057604292630d22546c96c8e770f4254ac0ae85c10b8a1a3c1e2869b061a064c8c1853703fe08cc18386c3105d0f16348951b25b239dc11483258a3a1ed40874193828e0c3418386cd02df0f3c6a2415d810a1a44a8d92d91cee54ac11492630a3a1ed40b7815d274e561434d415d810a1a44a8d92d91cee01443d0830d23060e8c0ff815d060d05be04292630d22546c96c95972a561ed4114816f021e1a6a0b7c0850d22546c02887a1028e0c3418383a302bb0d1c93186912a3655aca3d8f8501ee1b6c0adc1131e69043e0969584810b1a0c192816f010a56841928683010a5544552822b0f42043c0288943239e044c0ae8ab9025e14440ad815682bb0c9434180852aa22a943d0810f00a2250c8e7811304561a3455880b50ce224e4543812d02ba054c06c862f0e521b443608acf0a024e741e194df109905763d0815b8fe621249cd8acf0da22f7a042c10f0d1a1a0c1928ab1016a01444a191cf0ce21e84566808513524b64a128239154a2a1c891822b0f721ba4243815b1572143c09a95a7032621249cd8ace82b708e48918487070616a42c491b7254612dc1e18ac108d221d43cb873902b902163418325159a043c3468ab1016a162428e82250cb62ae409786e7010a056c5678a870af60f141c38a13154a1ee4ad381930ff2121c0c585a5127f15ac560465b8d060c94112851d021e1a3455880b500a2250c8e782a30ce21e8427095a5150e04b432d848701b2060c89185a5154a08d42bb8e1310e7284c1b28ace8cb704b4374851d10e652bc567857b142604340ab87ef106221bc32d487391ba235443b88310cb711a4a9482fa821f1a0c1928531135214bc3418325159a142c1128523157204bc3738085159e056c1e2810e8a7b15dc3bf43c5a34e468ca5b4193870e1b9c2c4879b0ce2569c43987f9115a119c0c2853d08265404560415b919a043e55287b9104d02160978225064a1eb404293a901b2056a042c7ad0dce04bc112868d0d062ac405a8589128224fc338810f150e0e1cad392a710e61fe445680e7021a04442348467010a1ce439d83c50325043e34686831562250449f8671119a2a941c1810e82df1a0c19280510cb65684a818051064a196c3418ac7213e014434183251286473c3d0862f0e521b440b78acea13f0c943418ac70a36540c028865b045a1a349db8943239e1e8431789490e520c6c368909f262a2a92a81c051064a196c34195032b4352844d455038a160144192865b0d062b1c116868d276e250c8e79503157204bc317811302de2b3c368952d154a1efca59416f82261a0c1928ab90ac605baa81c051064a14a432d53a58aca04342cc924502a9196e3418ac7045a1a349db8ab1016a250c8e786710f422b343db85190b3e227c44d886f08d20f0c32d93a513524a8cad38ab8a74b1a343418ab1276e02d43388acd0a3208b43db859f113621bc234889f11b21e849d2959f15714e9656687b7276e0a8c27095a5150e54a4989465b8d1a1a0c5588ac7276e02d43388acd0a3208b43db859f113621bc234889f106a250c8e787a10cb626a4ad3852b1571196e1e18acd0546052c32d853709c254a49d98a8726b3051cad08d449eb33d642648f44a2431ea43d3949c864b0c94890955126b24e92a75c35f29870dac50454b59ec21a647af535982960c94890955100a21a2c34393590d061e84297862f0e521b44089866f093a4a84a615479896e350292ac12d0dd208744135121a96a0c94890850b28f24954a585479a96a51e428e9120a96b0c94890850b149d44861929121296a495ca5854b58d1a4b6446691a7134226ac4cd87b5091a02d4ac989a3026a1ba434689a10f3619c438788dd11aa223443b883109d6119c9e284a5094e104c12489a50c66154a890c2cd2241521e1139502a24352d48909479153e))))) (q (q (q (ReplayFast.packedGroup 6 0x554456393c30466284c2b2810d06360e8c1a3851b21291c563d4879b0f4e1e8418483070c0226a4509810d12861e6c3d0862f12921cac55c84c10d86172436e811f0c8a1ddc4fd871492db2a7c1608a6e82b74c5c876401f803e056c11c957912d9253e110835d0731056e042896f262625bc042815b0a32557249ec79b127924b629591b682b725bc042955d003e25b44b78a8100a224b40ad894f18921edc042879b18f60d1c64686e90e1e2374451922f0aaa4c8a646c2c114cd31ee77e889729be212430388d90e2131260429560929f25bc4b6867f0cfa007c02887a102760c4c183894f12421b0cab1494f8db2253c16d930c925b1edc3408a9d125a29f43748c018e1e23744518b4d845a122c2cf492d8cfe19f449685c90f4204ec18983070d860b6cab1930c9503007c4b6896f010a01443db879b150230045a68a051412285c374870f11ba237c451884f245e225c2aa834726452d363db8565169a483a600c67f0cfa1e6c3d0813b06264404183814305a2300448c8a090b92532436190ef06ee414a600c7b70aca045490794f7113e24b441685c927be0bb25a6d4f7113e300453e4a8182b651ec504493d8aaa24f24b7d2d9003d25b600f815d010a4b649ca415b8ac655ba00fc15b010a007caaf42f597de52ba00fc15b02ba26a400f944905e9248e2b7947885eb056c4c0801f02ba26a411d8a81234e047c08a944d23523d8c2d08f5501a64aec746415b810a056c989815b010a29dc00f91a7068e248c8d190ff15a22a6439d811305ea45c454442f5825a323c16982f51051248e0ad8a15003e0574566823b15021a045598589023e04348d39171151204b49458a9906e22b4436c8569169a45c4544812d234e0d1c59780cf24f9056e00f815b2892248a49cc62d2449248e0ae808512464e5249ac5c10b8a1a3a491c51d24b2468c56787ad02260c3411295a1150d24860428051242e0b04490415b924602146468923126a0c8410e8113023e007c028851d12721ee44b7835d12da056cad08f210aaa157c360837727a22a0a4b7c6db02b524e6042851d0226047c6248c4d043a25bc34080510f3629ac4968a9d14fa02dc90b812d0942056c0ab928b1e521b0c3f78a8d01b2034c3e78e011cfe061403b9125068924d610e8113023e248c63d801f12de021402887a90f361e9c3d089390a3a3cec3dc94c91e420e641bb88490fe6055c093812f060e0c2449a82db23f93cee3d0801f124631ec08f805112de24e428e8113125a485c250815b1e761b0c8d4830703fe16aa49cc21d022625bc04280510a3a24e43dc94c90732212442687f31002055ca9d8158a5d30ddc3c049398a3a014449692171e760ddc49c84a1255524e616d87a103fe24e279dc79b010a19f4028892d242e4f7c3408a9d0b124ba479d8a8d251604bc2918a9e98f7248c4b7867f0cfa0214028879b0702047c08986d91e823cd470a832125d253ac4a7496f82ba02149ca496d844e0d74a43839903da25b442648e1821a089c1b2856911c2212442687f3100225ba401c1b710064752491c01f1246551ca5b4923803e08eca5b89231503142c2d64923803e469c1bf86d90226047ca5b925904760214028830d1246285c50282252b49248e63d8c7f0cfa1e6c3d0821d12462a0453c8a8b016604b40ab87ef0fe220c43e788831aae06140c582d1068a2b143678285012e1544252855509b92a0610e87ad2b42553c54049238cfe19f44a789232b4b1eb4ad0c12d0dd2556aa5bc15d003e49648d3851d061a52daacbc22f0ac62064453884f27351a6e3df869aab1b07fc282493587720ed46a28934aac715f43358c58a99351541a3867d0f364ba490b835d123151561ae8349140d4f7e1a3835325d22a32986c3791c2a414a974c2db257f0cfc974834082b7047c0ad489983420a1206bc7b101ad196e3d8810b0ace196a3fcc8990ff1248e4919216a4c71e6c3d082db27be0c2a4a7c94f0b91338e671939c865708a4aaa921124c5007e042832b2626557c986955d0452057433893950d02558c05a848b2aaa227c44d88d910de11a400f92bf24c60b0453e401f810a007caaf5313ab1a2a9a34dc35d0d354c36195801f06414afe1149555113e147c3db8a672626231ead39528803f0214aae88c7191a02140ae93950d02558c2458051213e4afc1a3801ea57f02140ae93950d02147c3db82290f3619c4aaa889f1136221446c886f213e385495382c101662a74089959f23e211a454f841307863514ab384a515261372953ca69069229aa84fc2292992555200fc67d0f3606649cb8341050a0b6c00f48c7810a05749ca8681118d323650482c11405231e28f87b704523234ab0909f06ba2a7424588c6a5170d4c06352638a3e1edc986525583fa0e9a00fc01f242d427e95f928a927b19ac3bd48f189165352195c8f1234648ec87f834706564a9c4d5432b91e208cc8c1923b068e43fc8d1950302ba0214338893d158e29cc4d38acb0d020e24186832a927b24f44d6899d045a158c39d91fa927b1edc186926291e3540c0ae925523060e8c10d8347127a2b344d58ac9142a1a042b2810d1566122c2cc88f1113a0dc43fe8ad10376033ca2a493da4aa0e8c8c181ff2a06057402887a1213e2b1c49e89a71422485c0869574a10315a48405575823e3cb479a85370db2) (ReplayFast.packedGroup 6 0x2b9c1c2818903661fec43787cf08d204bc09683c3160e2b6c8a2914d0a11257e3408afd0916468c514810b061a2b6c09688fd8a36159447e493d803e246406395472a71031e8d18919003e006c06391a724b20d1c1b895472a660c3410e810b298a20dc40082bd15ca062405181b29007006c15e80c71232007c00d880312be51244b58a2b127a28624b6c10b043a56924b5c10b043a469c1a3823b0b5a128c28593cd0aaa15ac4b5812d01462cba4b5cadd05d62b524afcb1b15b224f63d68921844a2482401d171018d150e0c581fa85d71ce42b0818b10050b7641482ea821f0c3408782dc818f057406342dda3060e8c119837e82bb0af400d410f8f420c3416d918303fe0c1a063c5431232007c028810f1626257c33e86810cfe172457c8589018e2b5c09691a3144a042c00d83670f36028c9458ae306e20e9c0fe91e506860b74142808d0022046c74040c7803e043c48c8b130d02150c00d80510cfe19f43d08af90b12468c512810b06ce257c2e4830d23060e8c0ff8371060e2b8c49d80c7025e2c0c89e850b2ae9043e2a191a3003e08a43db851f02ba24f40878a18927b150c8d1801f02ba24645138681143e014433f867d0a3e1edc3cd86710f42468c5a691f1061a226c2099183074620ec0fe81ff068e0dc41838a1b05a224ec8bb8553144505760ae801a9227147c32d4543803e006c489893d0a3a25ac91d83470a862c5c56b82250f5a043a2a1c51d0f6e150a4b5ca2b143228944a4c22d29c524f60ae8b1712622b5a489c01f12260c348c183a304660d1c515956b1449244e0d4810d023e1b641868f3482bb1edc0ae47ef8c8e0a0a2a1c2292ad6043c56e415d8a3e08a42b2815d021a483c9238297113a07b43fe81b4803f006c3418543003e2464a92401f922624642a1801f0d06006ca6787ef1071248e00b80bd25d91fbe00d82c70d06089428e857725421274ac88a410b4a07f4086852316c604bc0ab87ef110e4ef425281252419244e48992a11279244e48c8543003e1a0c00d8839858e2db23ffd43d0e25150e3ff8543003e014448c923b068e43fc8d186830d1a1e6c338891313fe278c4fc8a01139a473c2c487ad0e7623344e286e927762d444fa892313d91ffe2a1801f0d06006c48c89f91326469c10f80a3068e23344e2883906e227340c48115191e1ffc0d948398d0624642a1801b1326028c0288993023e1b6408a91ab1d19150e1c9801f0d0620e448c8ba9234e08ec1a389492346150a41cc01f1232252495086830d1a2e142c48839119a2cb241cc12d107124c63d689309293246400f88cd127a4bac34186870d161a3400d80510f3625f452e8b85165a473c08583670b1204b40638b4f06e20e9c0fe91e512761b0c3bf877d023e112c901493d8d06014498a801b0226047c36c8f6b23565382413c51d104d24c610e851d021a5682490c51d021d241e01e912491e30fec22948c7918e0a641458fb4918f3eac147905082bb491c0f6810d2451007e2c986830d1a006c4838919003e533c5c59183074623341198a63014627fc598812d068e08b4a6785830216555c0638bad06e22d5200fc919120e0574341868d00361e6c33887b711e2007c4e289e3058e1ba44eb9183074607f411983471326028c4638b4d23e22fe444f841313ea222c2a984a5096e55044f648c78b26437200fc8f112321a0c00d801f118e544200fc8f11232007a483c15d0b26160c341868d00361e6c48389191242533c5c58b3113fe04b44988a6306ce042c0638a6516aa2eb41b883a703fa4794361877f0aaa146ca6c4931872654f2490c90712420c82463c7b70b261a0c34682a30ce20b1c1168c1913ae543caaa851f113e231ca6d49219232241c2c986830d1a007c4e289e321ba1ba43db8c00803f08b43db86830d1a006c28f801f0916043c593401f8d06535451691a3003e2cca48cc2cb0035241e341801b119a4194478c15d119a093c341801b0596549428f82290f6e164c341868d003619c43d082c729b630641e19555113e23649ac959f16c50bbe08982d105dd0576341801b00a205748e7890700361a0c34688f0920f0b2c4bf48f1859625ac48988f112ed057634188cd239e0b2c1638970803f08a43d8851b0ac6166c44f882d06d252e200dc01b2942007a042c44f082100861ae93788037241c0288085003e057400d862b0042557433f86810f424eb4251852f2a3e07fc2d286b30d82141422585b4920f0144042801f02ba006c31586810ce21e84aaf82290a360084483872b0da2044cab087b10ac6166c44f889b114e1fcc442886f109e137c9ce83bb14d62a7424592e10786007c0ae862b010a252424f896d081604bc0328154920f007c0428315120e04b46468a7c920f021400f81130042146c114815d0c56035cab094df0da224f447e402182ba19fc33e8051124229fa00dc62b0cfe1a0433e831b278607fc3d083a32a5a0084183872f0a1608cc10d95511292241c00d95a2920f4f0c11981fd2a5a0c6c1d186d114f60dfc12c92f52361006e48389310b924e9c245891900362d249d240218d861b742e480211f09250e169899c82bb007ca50815c8e2b21dc426415d82ba26a400f808500a208949ca93c32aa20c6c0fe81ff04662b1c1d18a130a360d1c086856512922ae409787151286034c06c927a9287)) (q (ReplayFast.packedGroup 6 0x20f6815900709a23c62410d0052052134478b462186be1ecca30939c8c3b18fc33746159092211441a883b1f0a0be2197c79b0c2a1aba15dd0471fdd09c630e8613230d079615d834b04e21ef433b81e5054e07a40f7938683cb20848c8883d108a0cbc0f292948c2b18543109186a6b32e9c0654533847214cc89152c58f7a4b141cb53378c561ac2991c31d0db5325e3dd8223192d4aee1da92ba947b15942ab8a3ca61b174490c50e78aae439a53dc7b514f54bd63a29500a5df1c0c9ac52ed8e8a559a970c70329e543f60a090fca03b1d3480e51c986e64dfa843d0872391273684389cca59f51dca4794a2a57717ec2e452b18f6e166a94bd00b09ae3c72947c50d0a36268a945c3cf1ae149f690584d709923d6a93dd1d708a9448601a9120895712ac42952799e3a136480546a18d424572938c7bb24e21a9289bd13722b945466a2853691fb088c08688fca12b42548a848d1888a1dfa350c8d10d4149be94a913791a244da930c0872839491e26584d521a139ae2668e6aa47713f42a9522fa0b2134483452299c1a397c2688e6aa44b1eec64b520d8b9a17448524971855a25c28fec4752309472e8818180a1ab42cc86f84c921a9040e3668102a2a3454451f51779f3e0a547fb50e9852243a47d34caf8f7a32bc94b515196720d5c55149d993b214748a84e658f7239941ce5171a74612fa8aec7bd0739454628c89d485ef1ba417b51378f7a1a92899d26f0d4544c63dd92789927043464950dd843a4cda865c22f0f7e167c8be928ea12b4254519834b14211a863de86a0a13f107423f509586c20d3454a4899a44222648f244e98dce13a2843c3b5076610327c4c73b03123e243b05065847214c4a5f4fbd8bf644da7dac7b70a26506461c4f8d80f209b204cc207041e02648814d579aae3e160f6832c9e7714642b191fa9cdf49848ea4e6789e60522732cbef0e21323e76280cf1c7d3236027824c8f1315a43c449f98a2e27e2419c10b025a0b4c0c4928b2a2e1e44a028832864b08941924c7b9f261722624c3cf0a1130661a9835514893006ab294ae97f302d40598af897bf0dac5a941bd821606f25d4c69f0d3a43925aec49d0b492d56a948f9a966f1ce459b4b51845e167a569c8d30eb50f6e56982cd07b5036e06d859c908314ac42041038206130a569cad316452d3e1628a1c969b535c8914ad3858a2b4a5a4c7b11a850f6e1608ad880c70f6c0314b33846a448a597cb33059a2cba599cb6d05822c4a596d44516592cbe1628aee965b275c16089bc965718d48ae4b2787a6018a583c11302b10a2604a828895cf1ee41cc4ae389de102a56dc5fb07b92a068438699210929fe53f869f0d32399a53fce650d3a39d24dbc9b716760d4c5204a7b8f6e1ee45b64a658dce1ba459542898c8e0a2251cc01d05c91a3e2db868e946b005c0078255027e018a516d0cb2b31286e1a4835d06be28e24ffc5ed1f1927e60979486939b472c2fd840c837b0d744a7933503791a3e2dc868e836708841ae894f266a06ca4dbc35d069228d24d8c35d06be28aa484c7a90f361e9c48449afa23e116a4cac6c32359022e0458089043125fe01f80aa92fb1ea43d382ad055e39ba4bbc7a90f4e1fbcab9915092e3191c142496f85a61fb24b5c40b082214ac1ee415b812a086200fc01f24ae056a4b2c52b2545056e00d82c702b5256637489498f6e1c3a0adc01b0596006c0ad801f25b2306c3d0942516e62db4a8885190dd21edc3468c0116b9242630082589037088caa248038a5646222fec5f30bfa09b20adc01f2b1e056a1c2c487279d05763738bde82b7056c24f92ee82b719f433f8683003e4b6400d80510f420e14484815b0d56200c967815d1036172416d87ef06f23ef48d58e9a82b71a0402887a11006440403c862d02b6091c295804529fd24f612c8919801e091a484c31310071a0c96c801b02ba200c1638af512922b4a40dc2c712b1200e163958a85d704544c8410f81f2046a063c01d0239007e00d82bd003e031c00d8803137e0b2c4de810f1376551c175944913050bae4e091a7068e087c25093cd022a15ac17589b8821f0144484801b059626f490b8803021e468c4c183670cd6206c95889b090371e6c1b8877d074e1b0c0fe91e4821f1a044da87b70b12242490b86711382206c4c190ff247626c41a3810f0e7626bc5a886e9136e4eec68789b8903708b434089b509160db405181151035200e15e82c71365031e00d82bd003e2464063893d100654e400d8b1d12ca469c8b8834715b604b4a2484a1145226540c180a30ad2142c5974965844a007c340805112ca485c58e8afd003619c458a848b0f6225ac51490ff24762b9c1a3810f0e762b6c5a8862d093e2c1c3598d0f0c9e44cc587496b8d022bf424582250146555a49ec01b057a24f24afc51d11c124f600d8c1b070a0b1c57a87ad127a2bbca248a1d06da028c49c864f15ea04342b49558927b006c1c282c715ea1eb460d868115d2147c5a6889f113a236446993692a6a18b424f864f0d65031e00f801b018e306c1c2815d058e24f4ac58681058e2ba4245879b22622874335857d0f020d1c84f493d8cd624e21c2c2bd058e2bca063c919003e006c33887a12346031ca9c8681127a08940ae8a2915fa2c540518367021645fc2c4848b12be460c1d181ff06e2) (q (ReplayFast.packedGroup 6 0x34ec1aa8b471bab1d446fa4d3b8eaa161c23d85830066000c5cc8113172a294c2c28b8f19fe1b7435f8df499ff000c2c38583090e17842ed85d510f62e5c66e8d5b18ee34eca1981d51b6e13346e94cdd8d3a1a5c66e4cfd8b0e160c5a38b2905c20b4c67e869719fd24e62c3858312f216145c785810e8a54f449c4b95821a06a40a585870b0625e42c28b8f0f2216040f981eb0f162e4c5cd87452a7a047c5d88939989a1c6c3d5447b806616142c3848708f6169464489390aee2e525c9c36b146d11ee2c285870a5e32245c943b986ca28da019c4871baa0804107803308f60ee42c2858317422dde37b8529234111ee24380031baa00cc23d83cf0402427c2958b7727c201e49ec509f8f2a16140f581f70f16160c41389f288f7375410084870773148c89140338066121c20e934e8067375410787a108f6141c29487a11baa083c23d85090972000c36083b9090e11e46de80bf01760824a1d8e610daa008c2f085d508ae00cc2054dd5890e37541e7909e946f15a451b87889bab37543ca858503d607dc3c585830a4614ac29489f3104e2e826eac003090e48ec6ea93530d824d9e1e78b76a6a71e841e795189bab121c9a943b7876e375261dc3b70bb630ea91dc487225a1e6c2439367040e107491d847ea6cf1e848d052df879e21043d0847ca387067c0115139884615c43328452a25b107488c4b91841211dc2a94b778a06140410787a109052cce89186f72b1924e60c185870b0a2d7c3c8878b0b4a2ccc2aa8a5106ca2ddc3fe8801108e23b47ab8761059a193c49c8b9096ef16142c3858916ee41944f481f303d61e226f0c5770b49377608687ff8a3a1ffa6eac41f0b91372e23e847f0f42083c2844dbd88fa11fc3cd936694b3152c2a6879b14b1363e0d292de8e931d243a685c89af314a45c347ff8f2a07ac0fb878b0ffd35863ca81eb03ee1e2c89c40c78022031a694c5f50df6172263fc03d015530ee32085c897e7449c43f4005805e001443283bc973f305c5dc83ef185121ee2c485870b06470c5bc45c78dee1ca2002c5890b0a001220ac1d3139d0f262c485850c6a1052001d567000635841e485c710f61f0c0018d6110fe0f946bc487f8b12161ca0445c7800635845f983c987fa3772001c00318fe0f2426b8dca879334a40018c7f00620f241de85cf04d237721e4c5890b0e160c42988550f8621f42488b9f1bba0fb420283c8800b020420b4003800a37840018d61089e559461d4005800635842e38ddd000a363c2c485850b0e18d420a8867224e0ff443f45c7800635840028d8f0b8e21ec5f9c5890b0612445cfc69f19cd171e2c4858510ba105420b8635010237842278c3a800b000c6b0843300090ece07c8022800b00146ea80031ac2010c1d985890b0e160c2e38425084610745cf8b79220a2fcc6e584c71b7a12dc63dc3b3077e31ea5f9cde1000635842c485870b060fe46ee869707f60f842488bf31af221ec697c7c327d92e7e6f08dd50006358402184870b4a0fe46ee86970a621624929810f023a03d42a781250f361ab452685691719171e6ea80031ac2010c24385c7173e372c2d38d2f021e131c6de4b9f8b8e16242c28587173e34062918b76973f00146f080031ac20fe46ee86970b8e16142c384870a46470c5c845c7800a37846ea80031ac216242c285870b06121c5c78b7f0842171c1fc8ddd0d2e1acc5cf45c78086372c2638dbd01f2171c8f7487f87c60f265f98d7900af01341e44005800610d46b040038b1216142c385830082559461d956b1bba173cab08bf319ce1a7c248887b10fa1f0c42e887f10aa0ef40018005225a105c6bc8d8f076a015c047802301f203dc6de8d010d7612d2ab5c26b2acf55845f9556581a6339aab0c0d919cd063640b808304f206343e0555f8c6a106aaaec26b0bb24c5c134817eaab314b4a305557aa0a4ce427655558ace0d948ad55478f761672942c22f25091fe607380e501d21fe2aa2d423223154f636886d3105d54ee1c786f90f5554e634193368b4f08e42d355098d06542425055118dfe141a961c337258553fe341912929fe0ad2a87c6c705c154261349258aa031b2436287aaa8af44bca2b54ff81720a1a250c4a10d6153ce35f86bd0f5553ae11594bea9c3178c36e526b8e8e0d128e3c7390aba1d6a68dc7b10ac61cec8e38596816f02dc9354d179a36345c10c5167821a14440ab916709d5537e37a86f30b91536e91b86f30da21caaa6cc675091a1a92948c22b2521535e18b92b4a99f1bdc1e791a1041e120aa64c6290e5d4a4694880e0a98b0b348ae449b89361a0435854bf8dce300aa5cc12f0a2e542293bd27722b9188e30b8622a96f1d143a087990a521ca4369951907aa461aa47c7bb291d2ffe3db8bff1871188e3119186a9470f3c9c8548f845a123c2cf547b8ef2076aa3cccbf19a6134c66b54778da21ca2a30c6f70a0d513629784970b4951162838a2d014e43d2a1ed035206e134c80554358c8210a2a0ec5ff0f5550668da81daa1a7133486954058232045c1c892330432065c97e53df892a4e4202ac0232466015415c45c38626170a9ddc13b02f14e562ed94350cdd4e1e36084bca6ff0b1c566536997de0e5a965c579278d2dce55382cb16e54a5e94b9034a4f349e481b529589b24002815c5b70b7e19ba7c2c48d2595) (ReplayFast.packedGroup 6 0x347a4efc5d9262d2776a2e8db292f325e41fb8be892f3110c61680cf19b125ce3d8934c92733c7c268904485bb0b4c39d82dd106220ec6ab487b8ace088c8fd46d5a91e45f4a6246178aba23d22c0c1ff23050ee637b850082e71e1c3c284a709d6150403dc895111100ce1c8868b0f55000e2c4807b006616140b980030b0e340203dc173000600cc3ca858903d607dc3c58587090e148c297853116fa277403d8d47148d05ce2438003030600cc3c885890b0a07cc0f5878b02e62d642c0861717060ee489146178aee000a1dcc23913be08d41dc8a488b03121c2d2800283cb15b42d24173890e548c00140398ada0492001c033000616242c3858316f2079401c817307da16044f0813d0c2e141435e86f7268d185e2c385830b1200cc5bc800310f600e41ea817307c625cc2c28b7f090e1b042e4861722721b5230bc62f02e516062c485831496052c08689790e4a047c62641738b0e160c2c4803316f2185c29486f703ca292c001879103e607ac3c581730d8251dc8db8b89172627820b9c5890b0600cc2c38b790c2e1bdc01c83d503ca292c43d89730f2216040f981eb0f1617240b989e1021a047c5d88c7312722e248cd88e90c7a2e1434b8c76927328dc1b68aae82e716242c180330b0e2de430b85290dee16145bf81e5090e46dc25c8173127210444f4c043024524e601a812282e7185c01c817307ca160c2c480330b0e2de401c83d510f625cc2e4858516fe000c24391390db905ce2c385830b1200cc5bc813d0a520794525817b02fe08dc08a817316b5185e2c385830b1200cc5bc81e5149621ec001879503d607dc3c58b870c2e081c49c86da92f316242c18b870f2a07ac0fb878b00f524e636086bd0a0a14ac03d89e08c2f16242c1803310f616145bf89730b0e2de401c83d50e92000c30b854f0fff15c436c46178b12160c019887b0b0a2dfc4b9858716f200e41ea874900061b042e49393000621ec36086d50b06162401985850ae22dfa20bc1a3238500e62c180330b120794525858716f2000c3ca81eb03ee1e2c01c86c10d7a259428089e10a52105a01cc583006616240f2887b0b0e2de400184870c2e1ffc01c813d28c21b6a01cc5890b06292c3ca81eb03ee1e2c4f08039082f2e1c03dc10d0a3a556a01cc5830b12161c5bc89e1149616145bf86f728c20504086924118ae3134392840f18e600e443f8a2d10c201ec2128869082e316a3ffc5870b06162449c8b788c2f160c019858910f6161c5bc80031272121c204807910f600cc2c485850b062dfc4b981e51496121c20386170e921024032858716f2181c00189e10ffe1bdc5c3851d1ac11ffe2c4858313c2181c525858716f2160428381ff041e084408687ff170e1c9489d91211899185e2c485830b0e2de4303922d0c2e27846ee8b8683cb00cc2c485850b062dfc2b981e491df04f4213c23102f5079600180330b1216142c18b7f0b0e2de443d81e5090e25cc4778427203a172437f83c107aa27a45169445084a25e422c49e9884e24e629486da91df40742138437007e029c97691050daa14a463d41e59272000c01985890b0a160c5bf887b12e6161c5bc8581090e11740f28b410ea20e34213901d0b921bfc4bc87ab239e46f20f2c5870b0616240198b79000616145bf842710f625cc80e85c90dfe193c0cd87910b0225e40ef820304662d6c4778b890e8a19ac3d58b85155e473c0f28af891df1e440f5878b069e1d7460688ef01a6213c1cd4979884e50ba49cccdf000521ee2f18002837306e43af447b8ebe4c0457341b3a6020e6a07ec41d079e36f2019c487006606cc43d92ad08f621ec0d98577090e00cc07e81b310f624e42d58239090e4f342c281f70f16161c6448b5f290e27a249cc5850b0e142c28e91230b4a08e42b689e890f7000c9ae80fc88f716142c38c8914a1109e35f86c11a8106ce07e870700061b642c285830b0e00cc5c78003090e15c42c285830b0e2e3c3a2841d2a2a1b0452c40fd8066000c3c885850b0207cc0f5878b0b0e160c23d8b8f12f22e6407e8a53022a21ec1a3908117361d14a9e86d10da61ddc49c95152866109c5d881b292731d14a9e86d10da61ddc09295150416109c0d9d16d0f5505ce0f9878b02e606cc0688bba90f711ec2c380330b0603f45298115127227ac5cc8585171e000c2c0887b17663144a198b2924622e5c07b816721d62f3c0688c0c965316142c18587171e2ca487c8cf105a62d1c66ec1a50ea20d025cbc6f9246204ec3618bed034a363c8b9847904312e5618e93d290f70dac1ae8b9b16c21b44369932327a503f623d80330b0e160c0018585171e2e6449c89eb04622e545cd819b01fa2e5c66e86dd10f60d7c5b0831d1db133762c385830d861afc918834116522d1c1aa82d319e12e5e019847b0b06161c49c89eb000616145c78b9904622e5407e834710f61b7435f85830b0e11ec01985851bea2e3a43dc0030b0e160c24385e10bb6175467f887b172e33746db84d11ab503f611885850b06161c5c7819b1732000c2c084870d8213048f186dd246203f42dc85db0baa21ec5cb8cfd0ea20d149cc80c12ae52e560cd86d31bbe15d4a199468927300cc23d8b990b0a160c2c38b8f00062e5452981131a762e6c6ef9433176224e269dc58708f6160c019800317322e545298585171e)))) (q (q (ReplayFast.packedGroup 6 0xdbca2855c78cea51c293ec7190f5519662d786588d571aaca79520b8f421ca27b1d20b24fa3d8aae2c4d3098e428a5d1c55f0ad215945d141ad9da6420c0d68f38ab8708ac1ca54718f7a51c293bc22724ee326aaccc7bf2b31568e37895a2ab83111c0ec55bf8c5e09b2adec79b0efd56ee37c88798a5e21e2adcc7b10b3556de1b78ed8ab6b156ca7b55b3846e0c3c1b883a0ab6300ac3ea55af8dd252baad6c4a72b5713ac0f69268ab531e643bf559f8f6e567a0aec58702b9569e11394c4ab4b088c2b2920f113a1ff440f55a3894e5502897d12f1abd56666198b50a96708a4a594bb1845a2ec2ac6c35f112d4976116925c831f063c9344ad395a62272650c675194141a682c84c920d1150e18f8542ab170dc45ca5583a116132483f540ba8160e5aac0c221031606daabcc7390f661d7aabac20d0f5555be0cc833caad717ac19155679a5e214aab2c5d111b51f563ea806a991b17c46464f639ec6134486755618e56556e3cc877ca4fb142c93e5553845a123c93847618aaa1d824a0c561128154660c49518aa9315f422d552384664f0aa8cc73b06b2521aa77c23306ea0e8292ac675226116f61b8925523c900562de8015048d3bbe7778e73019e40daa6bc7c10fa601aaa55c13d0a05521e08a908089531f0409984a909d551ee09e852b0a0551ae24e852f1bc151a611c9590a7d3121c9f4480f8182203aa25d40303c10ea618886f9060e07fc1d446138b6e17043098a5092831ce46cf87ad11262502a22c6c90979510e28e95a0a86718a429485c6a6870c5c9a1542f84624e62a04c237061e460a9f2c2312b054ede2b585a6a7571db43d553938bb649029bfc229045e275a9aed50109854d4e54a82dd15094d3e111855b244d430e7aa84d121854d362a38752a693176c39443b5876a0f54a259044a64718f431f87aaa643147c09693aaa5e3022cac0491386d6244a78fcf1f074d48ee28d923aa49f176c5f25241a39e172432182b6a477158c4b9522f822604544c951fba76e2b1a8e1c10b02b146f62b88124a3430074090517d828241128b6c6c1098544e63d0872ea2671b4436985c8a243080415b4473891e11ca88ed4ab13512dce5b982cd26fd411e1b58b3e9503411c54050e99ed6135c86f4b5f96be3bb286cc2850502192c1a050d784ce3cd2866c5ff0dee0f7213bc28f054a18dc651800b04ed42860288246a13f4c6c39850458dee14127d0c2b922523e1602893149ac3190c6b04f59841e0ae278fc201057137d611c91229bbb00c41de4dd78b9e41d26e4c5cf1f4137160178db78b9e17b49944db38d8230ea4f5c29713d536763d086b09ac319e414180910571356e24589e29ab31a0456d4d57827a1bdc29685049aa7088c2ad859c9a8f190c62e4d3b845a554a47cc3471d3623e48744d3580361aba696c7032a910c8e1918db89a4334846be4d1fa07a3afc14a8fa89a1b39640678ff89a0308dc9dd44b1809a0ec43e187c109624fb267fc24f0571150e29a8a5888cf02d411083830b125314a39884d0a86119a67ec23902760c4c9f24cf98df2535a233c84b1196213443b87eb059a1ef411594d90cea02d42e6846701be18d4051809d0cbe4474aaf4cd3825a510ca8b4cab86324f4a654c36b0ec9319e2dc85c50db9309e86b869921b12f5e50d8c19145d0dee1bd938d05cd0dee1bd8cf917ae37221bdc37b1b8a309c04d8ca918ce0e34101820b07160ddca3d837898cf32a463382e91a6932a61bd945b1b89309e1bd8dc52806309a5f2c6c10db90dee1bd8cdf1b910dee613802f17ca32a46e485d1195606a41bd8d3503564c6c633437b852a1f341c6838b06f61d5460f8cd3117a0a94a774cab852a1f349ff87dd102e34346554be584220854101820b187e309c6698d1704ce033c5f24cf38eee5382678c84d10ee123433a80b525e202d4246884d10961fac46580df29b2026c327845899b3163c9904cbf823e49e2650c2cd091a49ba194c1890651316e0a38703049e0c2a27fc4ff07b90ece8e483410e961b720f4c5db048d038e01a83b281bb03740f480e298a30e1c0968804989b080c108817a9107166c26f8883113930b605a8f84981f14bc0c14c0d8b6e170436e4b3d86d22cf25f4c48f2266467a16ec35505b9056e140809102b52f4e1888bcf8df21cba5ddc2c50cee2ece3dd948f091e51aa5d8c7bb291e123c9274b9ba45e3cd25ccc1031a892e5e11393489727186431285c897071154a1a845c96fb17442e790e496bf13247754b598df20c1a5a3d32f03b12ca62988a5980f205fa528d2170d5d291e6aa824a93d700b40d580a485cf32fc52c82c1071632fc5238d5913d630fc607829b071e29f41c68a8d07220a0c2e28281003a0b9c5284a59872232fc5238d5913d630fc607829b071e299c1c682830b8a0a0400e82e719e60b4c53449eb948e356465f8ca113d60a3c1c7839114ce0e345348bd314a30b4c6794a47997e0e341c8838b148e2fec65089eb05164a9a523cd2d146f0e34101820b0716516c1bc8377280651ea4f5c7cd054a32824eec9dd1ec2429c26890cc93bb3d6426b84cb214125e64ee8be913d6032c4bc84870f4e085c2c582050b223364358869f04ba099c15c918318364edc59744c5898a114a4eec97901b233624bccd9d13d600244bc8d5309a227746eb49eb84d2) (q (ReplayFast.packedGroup 6 0x30f22f2c4e30b96177c2f28de31ac61a6430788b910b2559252dd61f189e295e13480089493003c58f49e98bb2010412f8cf891871d54a4d43c5878a0b8a2fbccdf180d16462fb83dc89cf190c3ba866e898b186c2e4400789ce230c5248007099e131c2628a5707f20f8c1fe8213040a16342c88c6b1ada27a408f801d03020fd43928d99268e11842e284291b09295e00384cf0011131600384cd098e133c52d8d510012139c2aa85d50e461b6c2e283ff098a1172003c4e728ba001c5d18d4c800f139ca2e8bbf14ae0fd422180071849295e273945d11862efc632811f14ae05b468a4a5789ce51744618a49177e31942f080430246295c00c801d023e084c2c782050b22060462a8d6b07ba170418f86da98ab51746ca858d0b220f0c230840f1b061c9421485c5268d2efe27388c3149251745df83fb07e62f8c6ca80d1184a10dc6c1846107c235aa52dc8c31492139ca2e8a5b18aa35342278435088230946c18d9508c235ac1f1800707c22efa62ac4e728ba296c5d1c4d92636319252dc4e7099e4c6c62a4a5787f20022273ca570aaa1e742c7858d0b221dec2739435086a007425f8dc31b7d295e461858b0b1a2e8c52b85570aba298252bc58d0b162e8c52d856314ad139e4618c811b22139c524cdad0abe162c2c68591149215945bf44e788c2139c26384cd1af637341f08d6289cf36fc2738d7a9b5b162c2c685911496155c5244c81ac5a36fca2f8c811b5a1364b13562d899a36b4b13c4411ac52f762dc82469187155410682052c3e076c66f962711862f72b15c04929ad58a62dd8246ac4f587c2c7858d18aa31949c38c8098ab002426384cd18aa31aab12c213040a1c8c8f6840502f1230e2aa820d040a587c0ed858f0b1a320426784d91b7e358ca4584bd09ce10dc221844f07f6340c35a8d7b07f236446d68de317ea090c1d6804d019618d423085cd09c6230a62ac3f918a901be0378022ac4708bc28986e705e92f161348bc4958b158c2ab8ac4ac43228488396068c2b1bc416986150731587e98b85d9178958761148fb49703012c0268b80ac3714649075619871a162c3a3939aac2f15a43af55ad91da210c475888b2b5955063789540ac2b198c33485c8ac27199433694deac23147428d8b86a1f307348924cf9a6fa03dc87c8cf90241511e4598d5e8283511c0a08502ac1f06943a89451068257e48b78d8ea5f3212c46587af0cee123caaa8b6925f21a9a24cc68109324b6aa65c745299558363ee93feabff22d46b282f32bfd582e2478fb4abcb062caf256099a5a0c82b03c22d01bd58160928428a5f3195432b82c50cee08b405987bb0b060e24426884511461fac8c8948f0b3a038406f91a505521d5c013807f0bda22ac38492f8ac0715ac90956018a2e1b9ca5755ff8c224fbc035516b825a04bc8b554638baa1b72980c5d30cdd4a3e94789a70a222ada659c05f19651d763d7875d2602518aafec1a50ea24f442608340abf714d4a6455f9812e193414247158e2a569aafbc23123ea07622fcc2490c0217e49ac55f5817e008a79dc22d1e7557ce3bb86c1033a479292fc48f045a497aa23c5011ae21bec17148c3a88e0f2a440c881118557c69e8843b1b1d57be39c85591156226cadc550b8f421caaa0ec1130a2204bca858394a2d745ac6464c7d805231f29cdc5fb2839322e8878ca30f820a8c645407b80f6568a920c36923a90bd617a939a802b00549205393802a4e4a899c0152265184e00a8612a047005481140e3802a038a5c9c01517251d2600a87489a5300546944a51802a294220bc015082d2d1e00a8b4680ab005402a432f802a0cba997c015265d188e00a8622a96f0054a5b4271802a09c2a6dc01529b5537e00a94dea80b0054a02553d802a54f28e5c0152395026600a8098946b005451a482f802a20ba693c0151a4d331600a8cc4a5fb005497e5179802a45e28e7c015239d4d4600a9350a46f005491b5217802a485a752c0151d49466e00a919aa30f00548c3413f802a04fa881c0152205441600a91048047005401145c9802a1722af6c51b28c95236165948cabd7158c3af55e98a9e2e0aabac20b2ae94e9628d93a4aba708acaf455cb8f66574aa67c3652b951b5611786d493f314a4a67497d8f7227e24bbc97d12ed2d463df8b5089ff17fc27f4cfd8a6233f2abfc7452afd34061878d00a98b08aca624b338a4a2ccaa3bc6f328ed317e0018c5e9a93000c6a44da1800636826cdc0031b3532960018ca49843000c6104da78006369a6bfc0031afd364e0018d929b57000c6d54d678006359a6cbc0031b2d48ce00a9232aa6b1eb4a9a55778f5a55da7c4c3591f11489e111922681b708b406d483386a620ca9d2c21d27491e2610e8788837b089c0de49778c8e25da671c7b319c5196e1b5865aa7731ec49dc524d8f66493293ac7b724e930661a48c18964f02fc593402184420082a0ac7b92829035693680d4abd30b041ce55e78b5607fc18555e58ac24a4a698c0031a614dd69ba859cabc700bc9ff55e186360e8aaefc56b2799556609e9558abbb1464a9355dba4d60ddaaecc0b52521575e2aa8cf0abab159c9434ca184563282ae9c34f072d01ee03d88f4aba312746f055cf8ffa211c1ca55cd8e8a1dfaae5c5612af10c162c083048ecb1ebc32b875c8ec71d943c28762ab93) (ReplayFast.packedGroup 6 0xdb452b88d116da4e3452b849f15ea344e7498d131af62d9a689ce57053637ba5b6d38d06da1acc52b88d105462bd46ca48d1807a463a1b6d38d0bbe500ca2d824700222344a7e9381093e0db25b3ced711d23b4214bc28b052e3a3c7518de911d23a821b6d4fd0d22295c335836d1d8a36541528f5a91a3177c9c68a5716ce45d475282b50b821e6c00f93151b221b444684b678bbe091c00886790546500c9c68a571b863654222849d085e127c52b82a31b2a190c6c187471a2608242a882c7059629045b68b670146156c76a4d95a632365469e4daf9b5e3b4a69ece551c9a34f47274dc38bbe091c0129403271a295c14b8af5093e379c6e180d91dce23a476e4de79d2a03646f34af5858e2bd26e1cdf91be237cc2f68dc29bf70a6414b8dfb1de23a5c4748ede9edb3db41478f869d273a4c14d8f869eb73c047dd8fb91a7f17b469f4d959b5e3652762cf6d051a3a4a760c0ab003a022c27b81489d3b1a2c6a64de3a84203226e6ce1b051a37ba6e3d1250569370e34f8d2894af097c52b4dbfaa164f6a6d7c0d3019e393a6d6c2090402516c0ec4d998d064a026c1c5df1905295e6c1825b14ae36026bdc29b229d295e2ef82470022096c6c18a57270235ea52bca5704ba096c6c18d989b2b03647694a5794ae097412d8d83093e365252bc25d04b6360c52b8d999d82033c71b4a5784a6096c6c18a5695eb0b2ca7d4a57852e35346bd82ab14ae3b3a1b6c2c7057a2bd41b68a1c9b2b0a5c8e08ec49b03360414c82971d99364620584110a5203526bdcd7b05160a5c74e4d85a4b653f26c1d40304b6337c8298cdf053241da164cd83059254926c1c2cb13ad3606760829b20a135ee760828d1f5535b602891aa9ad7501ca13881280ab006402a4d69841208040ee4d638f321caa6a8c5350e090176046805d139d35363d08051003e18f498a91330e5534fe0188d289a2b023432691d72be210a2689cfa105721e6c00f868b2266234252bc391178a4e4a474c2cb1a29017604688e9038e017452b46ab8cce1aac3b38d129a7b1a7c6e44d37a2062f8a699cbc50b9134ae31694fc9a53173c9944d158b9e345268bc5cf26c9345615e91fe9a2717e42e44d0b8e5e1cc42ed94de9a0f4cbc10c4d0381ee008a3acc7591ff113a62868819267213a20dcc18b0e7206e25f2c5e117c933e631a945299ef00748114cf58d8e0b8a676c649085106860d0802299d3080497341a3803a068c89f8552867f371c19f4c33986652a218bc3170df2506a66acd2914591a6e28d869a99a347dc3218456999309f40d09307056d3306198914c997315dc2d44cb580ba016410c4cb3887e103a64fcba7191706fc10c4c819eca3d6c2668f4698d71d1c1b8877e98cb025410c4c558df254da43dc73b06b221ea627c22125c5311e119819906de076261ec6f70a521cba283c3eb0802141a003c007196530d6003939a8d57001c3554c25800e49f2609c0072a1d301e003949c97fb001c9784bf5800e4c8a5f3c00726b92f8e003942e97ab001c9d54165800e05920adc00702b500ce003803297a3001c8b84bcb800e5012045c00701152f1e0039500978b001ca794bbf800e54ea5d3c0071b01057e003815e9747001c6b44b81800e45a2363c0070d8d2c7e003938894b7001c9cc4a57800e45e24f4c007274525e600393508563001c15848e9800e44d245cc00711d12056003919a8f8b001c89d47ab800e20523d3c0070f55086600382188f4708841ae95cf00411e7618c94ee8c03275428689d28bef537c39645e5800e1d9c33286010b91163e29285c68b1b062c9a744e38c720d0e2dc91aa842710b420542058032421a078c5c10db5001e9c68205178a001c078858f0b1a340c61a9204801326a4a6a8a86800f002400389790eee084c10bc6c329c1084e07882050bee099c5e380cf196908362ed84e6801303c4004945d2916340a004c0f1001233dc106938d19e908361028bc501e2134462340cb8fba578a004c79d041a00241a1938d040a2f1490282050d86178c10b40098426179400487a3019630949c684d11825032e10282670012032c5f184d1271a2f52065d3590196138c00494991702033c6648081075e00b411f86c319a203ac3e2911526e20bcc2c547a38426081461e87a304ce2fd23d1c0cf19d117961348204842f0b8418a937c842700f410287a7042e091c2dc825b057218e2102cd2b01e233b436187a3042608149ac82490612162e17180131d3d08162c6858f01e233b461a8d150b16313c10682170426081458f458b81e227a467640f1842e084c2c5858f040a083407882e914ae002413585e51a2e060431789ee8bcb03c41748a57001209ac5e58cb907fe036468940f185a2090c3ce820d14b603a42f28d07068234fca2e82671a662f4435d802904d2032c9ac80f1099634da078c26717a2012c271800712f2517469983b10e4e47b45f893f50296171469e806b0fa603c46458c9e8bcb296c08382170426081410685e51a56517468a88b901962c7eb128b1e917334aca2e8d15042e084c102820d11722c7e2658d1691732e9ca2e8d1526ae0fec2688d0a8bcb099c00389790bca332c66f8a5b28ba4e3445c8b1f17fa2f9a58fcb1f019e304a58fc4d709a236ba45cccc109ae335242cc1131659179613480cb17ea33a42f291ab019e))) (q (ReplayFast.packedGroup 6 0x83c1c881711c3a0412019d38d067e0a2c01982a106e6475c4ee91ab2a912776145837323ae16e462e954891e30a2c1b991d7271a1b3c01e95488d9f091c2dc805119ee0a1a150c2c9271a0cfc1c8828b06f20cc413f83370d9e0a840208037007a09141368e67064223c43938d61239e1b0408989dd1cf60a6c5aacde51d0623a474548f19d2a0b22150c6cf05160de419b833506622dd4019833f048e178c1508faf048e178c9c6828b03ae25d4415488da92e23c2415cdf91e690a8612380510572083c15190230032178c2db8a4305924e34137828b068e099c747832116e6316c18587ad07ba1b845b1870f11ba235c446882b05e2041c08284a505424ef414d8b5496c7142c20642a18f5a1c3c67188dd11ae223440e93bd0542195c5b14e8f84ce091c02890230bc6290c164938d072220347478e931d2b044c73d8e0d1e8e23a47b44e938516075407c845b1a82525a747c2470bc60b2414581d712ea4b2c41c81130ac63d92367c28b06f200cc164833f04b6094415586cf008200f44f4c1130b451b3e13e938d0722091c01185e31f5e0a2c58f90f913d22e6a019d38d067e0a2c1bb8381066209fc19a83371d26003c0098037048a3a3c1368a431cce0c8401986cf1d29399ea1f8701003e3d6418546cf87220c8440694df055e473c62c86cf039e399c10c4e8f9d260914483828b06ee09fc1c88253055a34cc7474e93920e0a2c1bb8337066a0cc419f82470bc63a4c1338fae9d2f525c2b8845c9d27091c02885e31d1e0ae410790230032290c2dd85b705160e049c6833f04da047c0828e931d2a0c8462d919308193a5639490cd08193a4e1c8880d06420c2c62d92070a6e12f4a1c92f49d1f0cfc12d8fae9af735ec8d54e7b9cf60a6c77d4e1d8f4e2f1c70e4e7589a23baa72ec9e923c51fd61648b73058e1fd45914e1d89e2532c25e4e1b9c163d9c7a4956b1e89168e73f829b1e6508f67cd829b1d31073e0e785a3047938669c894969bf71464116952696eb0b1c5ba4d818462076a41bc01d026e4b0c08287a7178e1c123fad3b3106e1fd441c8d81264137e683884d920b1225e2ef938b112d0cfe19f85df0516091c00888971bd23a746f9d121230537a612d831b003e0ad244bcd8306e219e2146c53b112e38640a8828d1bd9379e782828d1d15378e741828d1e053736761828d1f59370e767828d1f6d36b67d9828d1d91237e26b84d5215d225e7d8828d1d8d14ee73f828d1dfd0cfe99e94030516516c2ef83910a763a741368253049e4e341238013112e0adc104820111be076c3bc866f06f218742e282e3067d237e1bb838119ea49aa44bce9d0516516c2ef8d8309ce295c5cd453ba8060a2ca2d85df04b618cc9c68247001e00440098897287e0c7c164853b0ede1de43ba8113190245bc46f82b3068a08049f948df8eea1dbc1c886430cf2537ca3583730e521e9c11e8529029225da44bc5df0516516c1c88347003e2dcc68982b9056a09fc19b8201041e360c1b995910f4e20e453d86e10e020c840bd850b0e1e237446f88a3109e483c44b82cb14811c0638086fd0b9136561c8827d066a440c10c4b5596aa42ea6c8c4170aa100ce38d80332265192632487a691e310044784a3d85160d1c2858efd164628f4aa54d858a3a52ba5bac2cb16e9360641c80d92a1920e616588389af716e462e4d618e361e9a69ec2ab04fa34da689cd6105692db632185c88a770b24145864f068e0e0495082cb10724dfc91d853a960f14745834b2385962c8a57ac779070129fe107820914ae0f04082923294af0e44332866d178e1722463c2cb245d21ae3b787a6901b1c843d346cd89ea1c1227fc0910185105611881d886db1ea43574299a9be1caa14bc16302d60862145c36d05163b6414b8d2b05320a2c52b8b6c852f0a641b6828b14ae0a5c2ec931703c210546c0429785320db41458a57052e360214cc28b2356500c2dc82990c72231a14cca57051646ac2ec85cb19be500c9c682a320ee0a648278f7f209a17b434c8f8e852f36b415c91291d390a2e1b68a5704d2099c9c6828b15ea177ca2d824703c2004420a9381052d10566d6857d1f410a2e9c6826704d20db452b91ab2806337c2db85cb0b7201441458c5d0c7206641518a430572080405e841503ba111c205841107ba13bc27f8a811f1634f48ff937a89ff0a647cd84ff1cea397453f8dc889ff172c16591ff21c910568d5803d04d24e3413394030516295c02885b90c720ae405e820f2046290c151836d18ba06640468cdf082a03dc97e80f921fe0d0468a879908a60c2c19087070e520f9c40685cb271a0a647cd82cb21ca17b48ff886b1a52397227cc4ff09f2103227bc40b09ee10421b6c36d0d9a2d9e13483a28d9b0db452b86cd16ce2db61368037048e177c6c04b67a71a295c18d8267003e2bd45b68297852e3b146e68b67051a3eec4748fb896db177c12380111e3e4e0257aca571bf6344a366c03d224a4e34a01828b04ce231a145ca5705163db45b68af511d23eec147909285170a2c14c8f6f1f8638744748fc086db295c1b685d904d218b430d862f003e34ac1c888d105720ad41048d81262e4e3400f86431b0635842e491e5178a1b345cd4b6d9cae0a3c70d4af59f720a3c83e436d94ae0db401b8267048e177c6c08de30c3e306a1b6c36d1b0a) (q (ReplayFast.packedGroup 6 0xe7c11d82a104d9009667b81a305161dbc1c5801f0f4e00cc96c83710cca0a0c336877900a256449c6945b048e003c0088013004a0ccc249842f018613f420681490432069c2a584f1178e1c142f382cb29ba08f46f18d291bcd052627c814889fb0f9c61a90870df61722199c7a70816104416dc4f50a6d0a86019948d003e33dc96c838b0492504c2fc8d990b92121c66c84fc851f537411ec10b2a65068e67b938d047a496424e830d034508f6145837f19ee08f414783a918aa0b6ca70428f847a0a3c67b830d00a21fd2147ccf7061a01447c285df1b0619bc30e8bbf17b6370a11ed38d00a233dc0d18487051e0ccc11e8707285a231c14dc11f1c360a6c150423d80a208f43fa44f7857a2b6211ec033291a007c0288cf707160c646cc824904790cce0198cf720560ccc18d8b12866709b42ef893c851f4e340d184870066014467b838b282609b418d8319003e52346cc828f047b08f45e291ac86070104603811b149235b2147d38d00a2516c6c186d9118e379c6f188e91c19068e205803300a233dc1c5828b282609b49c6831b0822068c22e8ccb0479068e2ef902b0cde17143668bf480a333dc27b830d00a633dc27b828b0066337c62a801f007a4524186826d04aa095c1c5912518fe014400e8449088e46ac2dd81a306fe0b9490385812389068e1c5918303fe0ccc3d383030689014667b84f7051631fc8d580512806023c6d48453011200f48928cdf061a49641c581a30ee24b645aa88c70e063bfc7918537051e43a20d1ccf709ee31fc044808f2356014488c8da9061a09b412a925904ae102c20883dd228a13bc0d1857e89fb14dc20744f79b5233dc58d91a318fe005c00e803325b20e2c14591ab0b6e0964136839f0116052466f8975007a13dc2238dad1d8213f258dc03319ee46ac2db8b1b0636548cadf940d18fd2c6e145803319ee13dc24e8b13859600cca46828b068e0af4589858b163536b620684f3118e320227ec4fd1ec5366616582bd16262b64a8689bc89ef00f48a4838b08161044a09826d06360e7c18c9403000e3b040eb92a108a6366427b85369b33001c10c847717f935b600e80c29a7b2f1436d85b70e0933de0198c1a8ee31dc43d34ce3aa2a12f2621c7010f4d0cce3cc8333060d015600b805496eb14ac4774b6b881610442948ada96c7060c2228c6096bf03649904141a2de0502591c4d9190123463cc93490c7e1d2c2e44055801e015241cccd90dfe172241bc5c5050d20c61ea86048c03180428d851116c100ce6cc80328b1708b479d878d1ab90cfe2ae8b64855b155c2b18b6a80670cfc01988370b160ab46f4952323461a1c3fac6d91f5d1a1e66f82c79f6e0a3c83b42ad806620dc2c5833f05160ab48c5826d0492094c16387f5056e1e6c028950b239e1a1c3618dd08feb1fd44188ce913d20b22418d38d0516010498d81d5246603e46e690f11b591fd605c8201051600f466f91ab03a2310c164811320ee0a3c77f42c78516007c15b8209040202e41638faf263646a40ed42c7851600f48d581d118860b1c3fa92fb16e90ab69c68033106e0cfc12d82b500a2007c6b69317063e0b2408980bd855a0a6c05e42c785922dcc1638b230dd204b417d883111aa361241bc03704ba428415a458b80660a2c2c58de904da094c41b93c303fa080415b80512a16473c34391b106fd20de00f8df28b1700cc19f828b06ee0e043a38837231609b41298687056e082405c834518fe3ebc8d8858a8d0f007c34391332a1520de145838106ee1d1c9c6803324da0cfc1a3825b056a0acc4688051003e1a2c34391cf24c602e418f913328ee0b243bd850b1c2e15c42aa8839199a4d8c648845727d22c8a367c74f0b910cde96483450ea212f2019c28b00660cdc1b78837006e0974367483780660cdca91828b06de468c5af8d7b067e20dc7d74b5f8bc62f6c6da8246906f00cc145833706de35ec9c6952323460cfc12d86cf00220a1c5ed823d847a2d7c14d883721c92d7e7708ef311d237f219bc033066e0cfc4838b6326364b645af4b63920e0cdc19f8fae96bf231c2d14b55823e08dc5d34a3da3ae116a19bc03304b60c64133833f066e0a6c483938d023e231c05e48f1872230d48c940bd9cf602f470588e91e8920de7cd90b311d239e219bc33f0066099c12d8319023e241c9c688c7055b2d5473d42a19d163794742956b1d0502f6745829b1ecd00ce19f828b271a0a84019837323ae35ecaa44033817a00cc14583791f1a09f414580bd054200cc19f8251055634f497e8be3007a34442a191a91f5d02f601982a104620cfc145834704ce096c189831f0c6623c400f8b7316ea0ae410780bd179605ec28582ad03b615548c095771bf620e2156c23117960de419b827d06620e4401e91ab004616dc08287a709e220da150c033067e241c15082ad04da0cd601b8334855b0cfc01982a105160ddc13f89070722094c1568a3d048a17245e28fae947b0cfc01982a1120e0cd6963824685430a2c1bb8337120e0e049c6839104ce096c189831f1486007c5b982b90402083c150804102f60cd43bd8bc517e10cd62bb8571107229eca4b8457090e28f2150c25b063e007c15c820f04020a2c1338377066e0cd4198890707024e3412390230bc60a840bd80f921aa0a6c4eecb5f1dc10a8618f801f0572) (ReplayFast.packedGroup 6 0x5182244c48924a93b5633b8675143d00ce01981d89d2f3a5c22b4adb8d1a2b6a1dbc3d1076d36b61038dac9da7120491a4c8199023f8a6adc48f1ab53b4634b8f1a838b07340e2821897570ba47e24b8d973214da55dcbab09162e3207dc0fb1575320634b8fe495a748245698c809d93176c5fa87670cdd3b1614d876700361e9a761c699214d3b063d581209d471da43a28ced08b53a8678584cd1e25168e87b86c301fe03ec2d182e09cf3176c73c4e9d89ae13247894e9b90b64c3274cc77507453a563ba924e9d27178c3984e8f8dba192649a8bc48c8b19143244e8b897e4802742c545097d37366e68031005e39f2741c225297505660ac822924892f5600d8bd49cf74b3c1bd4e7998ce19ba733c773272938763c7930298870e3c6214e1ba1063b940d58f4e963716fc2dc8b1a9c2f3f947ed86971fc5382e4d48511157137f63cc87289bf33fcc14e8eb69be7123c54242c9859211726f4c4cd219d379e7ea8f0709a23f726f2c5bb0cdd30ee61d8454949b29342458a5c9bc7473c15c4dcd9d5a00b478548b18dce22c26e1c21d021a36fe2b48f889b6b44745664dad83fe076202ed40f00b9179633685e49b5315a4abd4d998a1e53aa6a6c36b2c2d34d62ae95ac9a430b3497c4d1f8f6257aa68dc2292bd92f2e1188bca97ff089c5ff4bdd843a2f72463c35b28a908f611e88c699ef009469a4cd98c4652da669c025261531d60128c749933009464c429f804a0a7a27ec7b509f9332605c8cc899a31edcb0d4ca9891a4b3251cc3310b7616e451c8286983701dc03880228bf309242fc4c19843e502a1dac3b528c1119e2468466948f08fc5234c0786d6521a2d9c38719a50ece0cc83b2896316cc258418d8482063215fc227057d2ffe28794be8ff30e1c3fc4bdd825e459a5edc2951a412e6e3d68ca896ab0d5468d422f845e2ffa591c2312831006e012801a89ef134c27b48dfa152237c7a34b1b8b8a3342082c6c302092c4e0c4929295b304fc1834ad3899e2c8c851447b8f5a11ea55dc0ff043129fe99a81ba9173306482346ab8f622b4c2ce4181aab204f429683f10301184e3339237230e33621b6c62b11720db43558a4886db0db430948b98d6229fc3594613a7ae184c6df88b922651aae12487cd0cce1984355829894ff19fca6d4a49a67a09b241cc8390f4d29163038710918f231ca618aa8820b1b0408242dba9be0b6c3b387a68067066c01949e98f6e39dcb0d4995978a4d1a49ec7450f4d23e6acc8ac891d31e6c3c0420ba74e055a019c20b2aea066401948c786be0d7450b48979356043450a483190622b242878ab6906314642868aba8feb576c1c04771845225ca2fcc7cd0bf11d4e113941c8e97157455f472d9f3e3fbc7b98feb010e3fb237fcf79203e3e9480a8087201d1b3e3d892648beb1bfc30245b18dfe20c22d1c38d043114ee7ce8fdb1ee23f640438fd689cf44cc3be405f80be04f41ee44218b6e490a043c63b010e1184a1485b086073aa47f2829d1fa50b1e47c802522ee3a6a145c5f50e0908f61ad836706d229120d3c5cf0b9a40220a4c0251a3d02f60128f9d1fca0a54754405187fe0fe422a4025804a09ac0128269004a18bc01280bd00a2007c16340bd860653f496c805186060144012826904be516c145862f003e0ad4695948d084214ec0d3823d017a0522145c0510516516c012825f04d20c0c2e98bfb0c86320c27388970ede306c5d185c90c5e007c52b82b90d8e29fc5cd43058c824462167c701060d025604a82ce80a300943178050859315ac95c42c78bb209ac12f931719d20ae2146d31702fd01460128269003e0144012825f057208048c1802504d6176498b8051003e097c15c8ce906060b244f4802504d61b3a11ed4fd051a0a2a028c02504d608f418194fd00a250b401286250636548c98b85a2847b01440128625235501460128269060653f496c83030e5a5234a7e80250516176412f93170b46468c1b78051034608f416e82c70292265418245a3834e168a396c02504d21cb2146d1a306de0a34028472d804a1b3e12f86cd9a9646aa343c4fb0f4d179e2e982ca8b031ed438944fd8f6e1eb45d544f9822604544c14345868a1d2c36744f791be3d92278c7a10e59108699f8024866b1d2c3a78b928667316440a43038c5a009216dd4df0e510b2e5fa866e857b1d44a5e403397ea1d4a012c2cb24b6009403b82cb0066306c15e833505161a1c892808d06de0a02165d33d00490af61338024853719b43328700804b009414d925a85432f1c8f1429b8bbe091c007938d004a127c14d801f0d610a6e99b868116d50a3e2109118851b0b7411ec2cb057a2b920d1c281050600445ee4149859613da05ec30d24b2548c14591a306de177ca2d8d830cde091c68085c500260524172828d228a14da028c2cb29cd009667b80252346548c9508b12804b00cc0288cf70716068c96c81a7004a0c341368257017a047c2d141498596537205ec28b0cda19943b78d4d1885009667b8051006600949c692d9034e02f492c826d0492504c20584871b320a6a05eccf70516068c0288033004a4e3496c81a707160e7c18d825b2b22007c05e814909260c0a0d3c2cb051d0526205841108ba0b6c3b8402599ee068c14587750cda1994012831b053100960d1828b0ede19943368cf7004a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44a45c549d99c3e276433a961113ca14644f043d38ba61312147c68d07a60a3a6f9cdf3135944860ec8445089644ec1d19120a27709a41338410a2430764222844b08724cf4208826904be3f9c012801b29fa120415c82b520ce08046c195911fdd428655482cd159d410e1308ed287a70f4c8a54fef90e247ea7d7c02514f20b145674f65ab7a4c52148c02505212936526848f2141216615c8d13041247921e8d02b1bca00520ecc1d9234e4e340ec8523093a21646d18f650aee4aac332866d2b7a56a48ba92ad03fe310c3a38741230e095c9e582e5003a3fac1e84f9f8c824db27b2c1d90a462164950902b093a08f499e82691b06102c06a94fd1ff1216624e88590aee4aacade9175255a080c7cf8eb1823e2b4a42cd45b1b063d9442c918b1d613d96a01912083b3516c0ec43d18c362e0c1e8840b04c21812517c367118e0d445174df395a22a2ca6a8aca967f0d6c1a88369167d16c6320930083b34e347d781d91be619b4ade877f230e186c29b825b0b61386e1e7840a9be707646f984870bbe46aca2c4df39eca3ebc6f281d9061a386c200844903c249e4012825b1b0644ec8218b430aca15a45654b43804a280c1628a1283b314dc2228f651f5e0e2c0ec86650cda420c5ea91a083b30c340ec8451088a379470d933d04d2102c1e78abb23363fbc0a241d988a2111421c838b0afa07641198c471bca4a647cd8bdf15762e2c8cd91fb1be60b745a18a94a33700941b48ff89c372f7c2ef83c4835b06b470d4faf87463d967d7850b28063d060f09279004a463c08a8f651e8215948784fafa3360c8429b8703071e46b400d94fd18b6093c15a8faf1a2546b68cd84450a6e468699e8269081613bc900519ba33620aa758c5df048e004c6f28d831d6219ba8cdc44508a24cf464750f1a1e20d9c1ae8aa2a1e328441ad8a3e9bef03640698df6a0b343c482c51939d5238840688fdaa31f282450886d5142522663218899260945f64cf9599134d45e6521957308fd45de00d82b529f9459ea988ac681ff0b8c17080ff23b53ac619082e320a63ac44639166a2eb15b4ae642af855e55ca5f6c31327751b7e5f686df02762f8a8b8c24f25c1216642c8fe680df01d4037516987d21212735ce6b1ce52e9e0208ba6a2cf324479a485990b23cd28aec0fb05bd453e3c792c4a27f44fc23f42fd871e0bf45fa4b4f859a2d3a0d7c47d08fe016448441ad835e06b2716ce2d01a23ae28a5cb9d09053b861c682de851f008c5ce828e93b3387c77089d8a28f0804891514388ea11520efc1df03c144fe10085aaa2774cc41594fef86d636be6d78feea26b07fc28451298a32147486851258a6e4bbc1904e8780b6030a0d8c4c9205d06be0d781b11d0d3b861159136971b0c845c690e49cbf397c0678ee0a1131e3c9384b43891e122c5a147d58b9e1f52821c6d91ddd407e91982b297bf410c8444a3394660d4c5ef4ee58446167a704ce091e2d3a26b1085969cc7407c77280cf1cc535b68a38ba71ada048a2a3cbc70a8d382670480cf1d1139d691480cf1ce944862bc81e09da73b4c2055115904243e6267929483bf048407a81de8c93192436d50eb89de48d2821d04305d23d52874c313062a4396b0485369977507c9ff4a1b943632ea0ecc2090402076286ac4c720012f5e3648121027e03dc1854a1b87160e3445ccbd7143622e2869c48d16b54346a4889e0a19b11d42054c0389fa1ec43dd8bac973b02ecafa4b3180b2120a532c6e9180517d65328b310de22e721ecc3d90be942ee8418504a14f058410c4f138396070c10c46c980224682343c76d0d924d322a3d1ef0a8e1a1c85346cba6d61b7c36593968677086419d8f12a1531d14a2250a7978e479a779d0d3216137a66f490a69cd739ac72f4de9ab8a37a48544b539de60d7c1a48b52a15f04f48518504a14f436c85784c921a10cfe19f8b7098271d1c60950a38f321e8441c4a6188aa11d45c14a3394c20d5451950a1949a123452550838f321e843d28838a0fb30d42e4506fa5fa47a27d6cfad0cb9154e3a48552a0d3075490350518056012c3ea4e759d1a39d477050478c5a09b280ac089052d343e80e8d0f0b9132ee5e68cbb019e302a807d1870ef937be00382190122008a6d7cdaf01a603646f74fef9d563fbc0688e229fdb1c0495a4c65812231927f5c01328e93f1605480a722053f0e0b189cf8116273a7e0c6f729e13db627a8f6c9f77450c7634fb9ab8207727dbd4f920ed0516508848b1415018e0a280629f6708b4adc4fb19dda033c73842919d523e741488fd280c702fc0314faf86721e9a7d6d14b07793eae3a383769f4b4c740f04659877a196469448d591aa1c2a7d0d06920dd3e7e5e384bc9f3703ec1714303804a0c0a7c7c49d08213e2e11b91ca9f1310bc21a84089f0f273c00e90ea9f0b08049334c8fa382323c7ed4f7f974617227bcd3dd10253dbe2ef82ca9edb1e9c61a87049ecf00948048fe9053a3ab27adc6650b913d66113915c9e9300947f34f45853621aa40ac717102a2f14a314c758d7e1da4a31476586d231d43c787649e7719dc8984f1381f60b92782c2e322de45f2781c82f08f93bee7da8a9e89ef13dc46f4de58b8a3792779cb3906aa2dc2778cbf925213b9e24695d895772aec247848d171101ee5908b6516c201ec59c4edf8a52) (ReplayFast.packedGroup 6 0x2dae0e090a695031e6c3be428984120a24aa242bb95020aea2c0d2110b012d8e80290ab0d3242b2569c0812abd25064a08ac0951f2e648a24a8d93be33a2161c2c31425246648c85650ac6285a50dc2df05c2004cb1449d980c2008a48ccacb0ad228420d0cd3d0f4d056e0b187ab052e06840ad48518ef63eac3c147d5953a282c1a68a8e81e316dc07847218e8a54522e0c565244d1426841850881f703ec2e0471b96fa42c42e690b28d7b3b0c852463fab3228222e0cf9b126a33d22d5ca8d06a6282224cc7991d910f4e9e891d7050e1d342a5437ba75e448217fc225045608b44ea42fd8f62167a150cac7159a26a4543911d0f6e4bca0a0cd7102810856012931282eb099c019c17506f600cc317840b08221c84294831b0932177ca2d91ab048e003c00982150ef228dc435914316d50856393902f15a61c9c3b68851240105d6019837b0c5e104439085290816126481585df048e19bc98a82cb001e190410a93fa80670dec89d80330932399c2ed837b02ea4f3436d937d1b461af412d90e882eb00cc24c93950ece176c0ba852b0db64df42e286bd0d820a8419082ff18b63ef462142a1893200cc2ed81750db61b0435e85c526fa4e543ba838b178a0e9c70f85bd04023ef412d952f048d05d617e853702ea0fb40ba849900664e543b385db0db61af47a286c10b82399c1bd91ab048e1154007896b08ea2f141738cd7099a333a0bac37b0c7d00ce1bd913b02ea0dec24c85230a623ec41508da300664ab43b7877906ee16ac0ff83d308160e3c61a85df2356091c22a800f0cca0f7423a8c4287a7098c332829b295a0f4a27ac01b19fe53f2150d3cd0ef21c6a0bac37b227624640b8852b02ea1f543bc84f509320a8493c49198faa13d40ba8321071e14dc381886b12320fb413191251989246624c81750faa1dbc27a83210a6e1c0c7a2837b081613bc478d45b24011f5627a850b09322d8c295817104d205d424c87d50cda46ac1238f41002615c474547d586f6102c24c801b054253f43b68439208623c227ac17506f6468c17e867b09ea18fe134840a89eb0e2c27a84ef17a90bf618c853682eb0dec89d80338faa00cc1bc838d09320dec0ba83130c7d05d63ea85df05f900ce24c902b1bca0dec5b183130a5605d40b887051bca177c8d5863f262a00cc50d47d589320dec1c5830d0c7f37942ef82690cde4c5431f840a8e3740ac6f2838b061a1c147b742fd89324e54641866f0c3a0bf21bdc49d09320dec2ed8dd10faa1c6c36d84930d821dcc3278919071e0c341898ec513b2400c81884cd204d1c6e3b987670bb61264317831b0e361b442068f4528f241f248cc7d51ba20dec71683211232516c62649198faa0dec2ed86db0d7a1b046e88e2d064246dc5e2826912322732716c5db0db61b042e2937d0eea0e2c18c91a3074e2f1408f81ff003642ec4f78e2c907b199441c47d59ba20dec3b987670eea176c24c83ff07ce1c9c36d86bd0d82112424e8e1f05fe052c0b88f451b9a208441e90f91bfe3c2c786804d0fa93d1600d94fd07221e9a17fd1250a6e0c8417f85089c3f0c641d391350a6d0dee6e8837b0c5e3d6c6e8837b0932111470f8ee1a8b649e270fc31b003653f4428874704b6344a428c01b29fa0e44406437ba8b61264222837b0632214495b9279003651b4a7e4851893211141bd83190a5605c4150844524f10a8600d94fd15a60e442ef824700260a821bdcf451ba211141bd811f2346387ca1e437b888a0dec70f927886f7374424c844507160dec5b1876f0bbe3b821bdc49d1e8a27bc1bd849916c637443b785df04d2091c206800f186a21427a2c49d0a6e374424c8b630ede11142ef945b146e3b863328839003649e270fc49929fa0e4400d8dd11c3e3d1419049439286266a5a2c025168a2b326e8c4991bca32742228ee121c10bf624c8e1f06420bf46e850e1893237942ef825b1b06516c75290d3a9fa49e284cd35315913b8618c849906363ec41c58445085e177ca2d82470c3a4c5400992d117ce2b4a693c3cf1e051f263e4848f21a5187e3d688268933349c24c862d093e187c358891916d5349e33586d90c5a127c20584110c3e46aca2d8d27213213bc7705099a8b613047704d278c5a127c20584110c3e091c0078d270d613b8673a920099eb3b8467a507d97ea41f27add4770e521bd43368f5aa05f42a425f85710efd2f569008bd515a53db6266902e9ab346041c048f191e20ae2693cd2709de356231fc63f1eda2fd2774c3ab075a4262734c22b13112de62c185870b122de2731ce691dd2033c8124e2d9fe63c541748fca97573f4c5d58f068eb71eb43ad455389461692210c42127e2154a6fbce631bee38b227fc2ab09fd3bce77990e0a34314bc39750e9abce43a2407c62f0e6113de28584f6835f203c0d7433789820cda59fcb3f1c2902fe05f9344a337029c95243d98d120f62343c63f0d0d300e2c98c02927b0e2c49e514b86e235d2157c647055d1c2e3d6870a8ac31614af741b98ac206e264fc03b193d18561a486148ebb0d7c3ae43b58a520ed24f4c51913d10cde0808336a25300ac694512195962afc2b08a109f634e345b1d12103b2387c5b1943d004a540c1d1826728063ec26b9cd7304d9387e0ec91210bbe500c98b84f710563d0424e913a93cb4f8c6f449d993b2)) (q (ReplayFast.packedGroup 6 0x1ebc39984831416089450483cb298a188424e95d689530e7450982c9142a02dc2418a0b091a19d405a8589044a1bdc48b8a0316860e242548a090f7a21e418a95d323325764a399137140a213403380690b9a18dc096887703f631bc0c6944689531494527439d8592285405b85250dee532431484a3275a50cc2a986ad166607fc1018d610d0e3e4c46842c98c76284c2518523044a02dc24184a90306448c2d28a0903fe080c2aa87b9073a212442388d911a637842b5863f142e283c370924d0a0a1e9c50391c7178e2f9c3a7864f003a3fac63d82c88907148c24b83cf228e120a31dc63b140a1ba4254959314123d6442488d90a46127431fcde11b0a285a31dc4a92b2628247ac884d10ee148ca8e928b078631bc50544a98a4602dc0a28a4f0797284c1668a08828b18b42504131970253fa05bc01b0f4202dc31d8131142619f433f958f142205142548a150a6a57eca08831d22660f2c47b8a08895302dc31d81311426563c0a28a110952282a098c0b70262495c50841318d2204c405b863b14161234254c0b5003608b431f84a901bd0f2e2aa91f312310b562988df483e31b9c39c84a7277a22244458895115a07c493440b78d06284c4c080b705aa282c33880b5091a1f7c1e58a0d0a462d3452783c314121c5423443cb93021a0434183cb14251f7e4c0849d016d1a0e4c080b709461f7c2b58a0f0aee260405b84a30fbe1554340868314060e2416a8a0b0b1219c450b87ad0e721fe4504823b2a9e283437384a71bb51fe650b8225072608f423d47df8d02260405b801b279a1694504852317fe2832340c981016e1e8450a81310a5e19f433f84a30aa6504460785552266282450b86210e7215ac5074131942a18bc098463b8f4221043ef41319426285400d879b0ce21e8409885350e5e1ca418e8a090456495c508918f091e23dc28691370aaa155c48c8a0d0c9e1e0450794770da625949168377239e47f494d4131942628544c080b70a5e547c16a8a0b091a04c45068511093a16942b59387141e129c860413189c228544c080b705aa282c05a8a13091a08943d091a1003619c4098831b14121ef4a629137252221342e6887708d244bc9f64131930202dc16a8a0b0a5e284ca39813085ab16cc3ef4131949e2822065c13116d102de50880b70196285205bca110036147c16a8a130d021a0c31d8a0b016e280a16ac51f0036523c24788a105aa441c25493328fbf283422f868114261fe4508848f05aa285450987df294226023efc5150fbd1fe683289810d02284c50687f9142a0f2e11283ca8ff328348328981003614bca26856b141e129c2889027270e18bca8f45b3892e0f3c5a643cb8f6a52ea16ac3cb044a282c3468a0301661a04509801b0ce2245c48a85830a3e52a48988bbb113622843049191220e4694471960701c201fc31b8027009602945ed87dd221e1f040c6824d05aa16ca1e5ca0b0d1a280c059801b0f4226048328a110796581c4209107141a22842898d3a87972604505868d140602cc3408a13003619c43d0822d108228342898d3b1776227c44d88a10c12222c8c8910711c60384124804b004e01ac88087d3140a1f0c1e592d28953146400d822d0c7e465401380b50f6e160c3388917122a34ec8f8889b0102464443784690786013425489811866282405287dd221e1f040948c8d0ff252ca646c01b0ce2281464688cd11c6280a254cd3b113e222c04080270f42245c48a8965141a1b9c05284a90fb918fe05a86710f421f9c883886f114211a469d94a90786144c4c089651419032e065851b0e0e164c31d87df142518ee34081448197146c11485930b06006c33889171c5a284c34086830c7e282c5018a17123202d41c487b11f662d247448d8923e2226c02680272322238c98f916b0c761f3c089818d0196220a716c51b0e0e1f7e11487bb003619c448b8915091e523c898889b1142229c8c8886f220e232c35385cd0262280c3468a0b1b1247c4637933300d202046af87df014904c62e6848f0452160c1c480b311c64694b0380e1009617b431b802700fe1844459910f0f8206349b88131100918fe508851b00361a0433e86830cfe05145058a03016e2854899801b0c5654b431f40b78f6e30cc69d8d891412226c0329191016e18b467a932c969b1e842918b4c9c3f28446e8c48f19fe284a69ec079082133fe24381450d024b6a67ac319061a2604a6a8a04906f1edc3d88ad085c353b408f42df85be0b8400e883684f318dc13c4ced9cda38aa66bce772a4d2f8e12f826b208d0176155805c82b7440c5f1401782c6046408b823117c6005c0488bcb02b52f8e143828524662f8a598d38d02e927fe2be81e08be3112c7b24259a8262cc412c439f8be227fc85b41cf873e073a667c44102e93136ac28536982715f43c14b998f6e2e62140c2850502192c9df4bd58c960a125ccc7bb159904fe09f8320966b2a04609877c8b8f142ca8185c7251d28c6b0c88f98a460f7241ec76f107921ce2fd91fc857f1ef415f47d591f22a9a1abc87315490d2e3ea835714620d2c51d435786ae0d8459a42c3804a0b0c50445ab918e28bc2d54ae395c614da279c4f31cb91d663ac903c96fb0d043cc8dfd291117c62f585f11f291c16013802d1bfd1b162e6903a8bff532c676877a89f713ec2ff86c50e09) (q (ReplayFast.packedGroup 6 0x45c7f54713a07e4e340ba8715209609a482482671c6a00ac3894715a71a4102389c7011fa11c362e88fac8e031a642e68025225216bc7d640a580fe44343f088c11afa02941ac8c1e8ddf1e9c612930e8d8f01049f146ad8102446c46293108d0f4a248d246838c3218948074681a2d24462333d4a90a3e39da06fc2ff01bd120e3b484828cc31ee4386463f84d22f8a31dc0f10bc634ca30fcc5d0c3d18ae51a83208c3f02540ed4615a89253f2309d00b1eda40da2d9cd630ef5149e0408d2289db4ffc4628c1e895301b497e4483978a3dfa1e5c6971f590b6e8b793d126dd0b263c192c30ef505162d984828263062c93940cb80364f6ca7e40b7816e284406592571301039e11c8527197102de2c98dd101962604116859301ce142c28c850d142a283437b9559027a2ddc1e18a0b016a02dc50b89190f622d242ce878f0cea227450988d329920c7411e875e816f032c4c08d570dee02dc66c8bbf0f4e45bc502838b071a282450388c706ee0b4c67740e7826228140658981045a039c504942d29a62852098c1311412039e11680e7142e0bf4453884f2b1904c606594091301039e065898125b22824acc80cb1302039c50992d914122d44453884f113e236441a87bf045a02dc1608a0305b6285409886070d5e19843338ae7068e05148418701141a28143f693c505a2092442c414587221e9c5c0918704a653fa098c0cb13024b645049415140a5094370871281cf1a442c9918f01ce28540658981046e33d48c140e78d22164c8c780cb130208b4a82889b1076224c453884f01ce281444f8835016e2e541a3813106e2281c94e8a0f127a1bdc4b78a0c826308b4a82889b1126229c42780e7140a2274469889f1116285c0a286f7141a55042528131019626045ca834710de347c39c8a0f1b1e104c20e8ca91415051650b80cb13022e541a3838b045a541444e88d3016e1e9c3998d1e8263032c4c0837f1729039e3dd80cb1302039ca168a09059a08f41cb40e78196260491880b7177e1d1c3a28a07141e040c2ab88f51aae2832065c0b70592285409883150df2039c9b080ca81cf039c28d8a108263039c50881451426123c0988a0507962824166891911ed0f2e1648a150c5e039c50881451426123c11480b7063630f450685152a0a227c41a80cb2786080415c82492789032e0738a1104520514509848f2a0a228446591071136464445382c90262285c3d88917122a280c5a1867701962eea164c0e714220514509848f2952229c42795a7141233d4164832b14090b260738a11028a284c24794a9114e213cad38a091142441c44d91910a3e08a417988cd14062d0c1648677234a238c0598bbb00d2359465d80de828b02dc0a28a1506db18a4940414581ce33fc50881452c3a28320a2c14501ce33fc50480e7142204c411e93fc828b039c67f80b70716039c5088cf5065628148a292e10d8e095cb0a862d0d5d04c60738a110a360f2c8c7814501ce284428d83cb14122d44453884f0f7e02dc0988a1505b6574c50142db8c560e449ed836d0cc2199c16d880d1dfa1d1c4634131828a039c508851b079628245a888a7109e227c46c87bf016e45ecacf95d3141a280c1c884a90cc2199c30990a304a604c2254ca4519ed0f2e05b83cb0c5a4a021e5c14501ce284428d87550452284c3dd948f113622848c8910711960f2c50288cd14062d0c164867716d2238c5dd91a50b9a359431b8c8710210f2e0738a110a36523c44f87f3073b04b468d42c994062d0c90e41459c3e039e1e58a09059228340a2861517fe28541ce8a03016e14bc07394c52ba6284c3d985530c52128c3568773142d039e1648a0d0c2a28245ff8a150a5e12a40738227025e21243f9888b255e13b403283c30c5e127420740e7873a280c1648a0d0c2a02cc1138389025e161c48b89150f0e1e4c37786f12ba6212442688450fe607ec8c888e3054e020c2888227025e326c95780e700ce01a46aa93708c2b0e7450183cb058228221e5c23b234e460c18d814507160b2405b830d0db21dac0d04145873a02dc1e5814516850f2e1648a0d0796285411286e7025e185431d93bd094a129c507863f0c3e285a31fc56d0e8a1dec217854a8c770b2450682250a2204bc31d4615859228341e58a15044a14440978615141e129c9de863b911e1fdca324615859228341e58a1517fe577c50443cb8c2a18ec30a839d07960b2450680b7063628243a98347047a231c6ba86610cce537c5c0463b873a0f2c1648a0d0a2204bc509831b1412044c93b46158a5e203a1e5ca0305825544504439d8592283405b839d141218540a283cb17fd18561ce8a090592283450a852f0c5e18ec18a8a050c7e1a0450983cb1eb2212441a87ed05a218544b78dfd0e52281c3418687068e1d4a343c8f30efa537c2ee80328d070b245068a15073a1a041e58a09047a1d4a30ac39d142a1a041e58a0914263d6442287bd0592283431d8315140a1bc411383830722161c05b8d610e66185450388ab0e8e19d450b8a0b0c421554a264681894654e231fca09016e019413084a11486284c1e58a0b0f7a3b9a31dca150a5e0b24506814b0226047c2888f2c89530b242888a0c873b54245099551142a1ed41648e8314190b261648a150a4a293c1ce8a130592285405b86f709520e443d38cd9142e) (ReplayFast.packedGroup 6 0x217c46182030c7e245c1c68d39071622e4173834d0c7e245c6568bfb1bb217441c8838d2846361c61f8c2f010200940d48d22869b080c45f8203069a34e41348d04869b1f34101863f054a00943cf838d07220e2c98d8a69069e29ac3bf857d069918fe4798cda869f080c3e6838d07220e2c1528a6b14d229e41a7863e917f22fc1348d3918e22f241748cfa917f080c5e48d0518960ba4675463f922e34e2101c8bf11a2245431f82690422080c1c8838b04d605e459681131895245e1c8838b1a55245645f88f384d232da468c9df117f336c446c79f0f521e941c58a370d5e3d1243ec6c127cd11e6277944e88b3124c23c845890f301040b8872705c2223c44a47c78a264ac2306c09d00ce0032016c02d005200c46f844cf8c1a491c26790ce8f2f124c9c8476f91be13dc26c90da878f17341e3428f89260a3a3a7d1d72bf2337470c467983da22743fe90dc855319dc15446599c423f547eb8fe32ace36e22bad2070e5115862e4918717ea1e021a6c34d016d157e2ba810289ff18b468543b190f2327a180c3b10601131643c874e875f17448ab41318abe04c20d6c56303590d2e1b89324867f016427f42e3875e3ba20e3c03b0156071c43c8c8a85ab173432c42ad8ece3a8a141c7b10ac10836156833e83b321e44e741ad8452146cadc40c7870e1eb43748796812f3194142408da3be31f2028c627098900ce3e38bfb0a5e127416a80330f323b243b781d8806715dc24e93cd05aa4bec0198051041a19e497d80c723ae190c14184811a8e4f346d789b7069612340d68a2f016d01461bb877e80671274028866d17f6023421a8033081630d45b680971b6621645e340978cda2fec24e8051011a10d42058c3516da10f404b959103fa15dc16a92fb007229845e28eb0811b15dc24e87c700a202349c68454811b4bec9c2808d12fe27dc2408a31081501462bb92fb0f8e0fe40ba82e3120e0142171cbfb093a15dc1fc82e30e8e2e8cac881fd07da57e404b843d27be57a46d98a5710b3006c7f347c7aba2360a171cd4724f5095e87785c904ae0b8a1d2d53f07491d6604f87c0884f01e421347158a5e1692367ca430c064e42315c5db0cdd183692390da89231b3c38a8f6b1e3a18347b4862b09211c76025802b0ba236e42f688531b6e56c4191910f0d2a0894ad08d648e2b18ac79a90d700650f1e34b846122b20f1c45f462b8c561b3e86b8e0c8c573c740678e8d01b2110c7aa460d84d23cd2248c7011e8d0f1e2f59127116a21f41e3860d0a26124230ac04d282e4fb2284c7a90d6112a639c85590d9d046e01d8feb10f21d3c08d4363a20a142219dc79b1a823332180c243288106fe3ac903682b71f2455d83631fdd017682c9070802f4c6c43c89df262e16e418089070c72017419d826702b6005c07bc7c728064e34180890703a64c5c2dc863900ba0cec52188792636277c133815b002e00ec9f18d1508a602341e982a303a206fc62e85cb01ee0d0487f8799112a1c1c24e87830c2600943a58e6b1de63e648ff85ed06462d8a0adc1c703a206fc62e808d10f200ec0ad80f701e61c5487f8b7c82b748cc0ad802320464f04003920b0c550cee18093170b72241c0e9938d26360cec46893170b720c04483833b0c7201740e381d3011a500c43c803b27c60f4c25487ab018222346a544a98602241c04693170b7218e402e81c7037e277c43c897904d90cee0e381bf011a21e401d8715002e1c72180cf8703a20c040e383a6860312a498d94031f0e074c9c6803b0602096c0b893e3067603dc309801b056a032c30a90e4867712a418081710f8d0c0642c84a91f0e071c0df931710f2352c65a8301202a4bf2180d31b271a500c4ef93170b763e1c0e981d110b2352c180878300764f8c30980251c2a41347358ef30e02425a180c879037e071c65a81d1007655bc36593971a060c04044833a90b3500c4ef84a908023e1c13381d103a64c6c359878310b23f9c0129063159d12a6254931711e6099c8b148f39f0e029c0e381bf13be4e3443c88f325fa001c20648f39f0e4c6c0e988f2895300ec2548feb024512a6254931b03a6142c479d38d11a300ec4f244a9814e071c28589df271a21e497e8fc50952327c02d840c918b231486a9002914b3dcc711804b1149231e429885b10aa443c3ed95fe918b13342699026915b3fc47f984c91fd122967118ff71fd21744ad8481583a61e0a2c8d26d00f2200c91a859104d91c060158700867b205419e48958642096c5eb488f8f321e84377487990f24c6c1c8838b29fa3392444c55123dd21e63d4862d1909217e4528dd890b33edc829474b958a1d2c565473d90be359216cc73d05b24d7a40ac38d03fa08240cc8ba69023095c7f64265808252542f1948117b209949be47f9899a3f72392c4d91fa918a62e691e08b47168c26c84d72061168e78a84d31e2d01be1188415032a01bc8da43b38a6a55743fc42658ff21fdc11885350e4a05f40bf934304ca083c2ea8199071a168c8e48c67181a0ecc36e8345102a0fc41078629080601d48818d95012e45e449a47f98a6a1fdc18f8731176a05fa3fbc31f0a6a557484f471d92f2472a365c1990d960cf2157c47d055e11fa2f3c71d0bcd1fb6b0889e08fc30e1c1c18a7c8fbf146cad24787a14614023a9c5af19311d3e0b58fc28e2b)))) (q (q (ReplayFast.packedGroup 6 0x160c3568005093e2e140b383e70b0e0f540d58b250b0a2dfc211810700062cdc4f0852122662e241dc81f706362d6a0fbc79103ee18841af84d3057d0ee668c84d31a39059e2c183c90b1206ac592858516fe1ab421184250b0e041c00183bb166e140c1dc86c101f215240b389e10a421bdc5c98a2d006a10320b3d2a3210617542068167122914862c18589170e07ac3c596112b41140e2c481eb0f16160c285852b0a522784ad08b8683570f242c381ab0a4235c20d5c0050b0e0f240d58d2d0a0203e42c285830b122dfc212804113b114067098d44877316140f5878b0b0614041dc850329561e64103854f1742510c4f94795893a00122c3c5850b0e160c5bc841d171d1ab621680048c9b0d6484045218f2a16240f581f70f16160c294852b0a462e1c41389e08793124c00241f9a8c631d449191328357099459b4005800a0f2462f4005800614840018867000a369c0d58da109da359c59b81f91b26000c36083bb09de50e422b44ed80ae000c0178b4283572cdc0fc8d9300ae000c0028da70ba21b0401785d509ae365c39193f10eaa1da43bb89231a6217240d5829d09da1ab4652864d1afd001659b81f91b261b0400180051b422184a1d872310cf135c6cb48618a42000a002c003000a148626c8d9a800b000c2e78057087200146bf41f989a2000a070c499262a26049ca400390c2124c43483c910c24e34433852118a6000c3ca85890b0a07ac0fc878b0b062dfc0cd8573093e07849f281db170a0d1c4f0823316b60b341cb884d0fd603840a88d4f1a1235e2434c49d10c11486629849d0b12160c249852090cf218424e849316f121962c48583093a124c5254861a71a3522290c11514950f2698d8b3680af308402b8c11088230dc21583df07ea307460b8c3110ce0f2202bc52100ae21845fb8b3709a613246158c2327c215cc08f452180ae14842698c2a8a43015c290889110ba21942648c2290cb21845fb8c21166e1b046928c1d0792111461b4521966e21845fb814b00ae161c2c1852109921c1c61187ff27c1015e6148865186e174461083ff1862301434c805728ae21fa02bcb9f185230841ff8c311b72214c3e1805707ce305a432c86128b62fda430cc21169a2d244328c2b16a2305c43084d918212186610858907ee2ee4220842b1b1630dc60e886110d20f225a8cb4d07ce30825a6c8651856135461448659842219421f8c1090cb308401884d7185221945a4c3ff1861219661085cf088a10b461b88651839219e5f98866968746748b0887e966f36ac2c4858319ce009424e8b3589262aba02bc5890b0e015a432c3bd10ca0f2258fc73b166d2c4e69787d2958b06641b781dc94ff1054037c19700dd01b6039806d0e79298697d86d88373087c0dc4a45889605d22f4c5e905f528f61ae835b016d28de1a98b12946b540c4b288308c0b4c9c3028560865b06241964a31843e02da267c4cf092128be08f8000942f042c0004879a5d61b62101c20310f115861018560911f080c44745e78406179a50ac2031d81284e1018c648c77080c31d46ef84061bba241c20309051e1e1018786907b080c41e4a1184062cd2324c2030c91283e1018b6a8343080c0d040fb840603ea279c20309e50cce1018332941b080c8ae4a0b840641f22a3c2030a8d28261018f12940f080c8574a05840635b24cac2031329280e1018dee8597080c1654499840612620e2c20303891916101864490d7080c4354839840620e214bc203052d27961018d60901b080c40640078406001a4e7c203186926061018c2492ff080c5fe497984062fd24b7c20317cd05961018164927b080c5e8408b8406022a49ac2031789057e101815e9247080c5d1491784062c7a48ac20312f123ce10191c48f8b080c3e247ab84061eaa3d3c2030f4d0866101821891a30b3424790ca91870134ad848bf89b21242446cc5d1479217e1a980008f9b0d9c08a800081ff03fc91045e5840617923d4c2e909211e9628b95288f3f18bc61e473d840608c468343a985a20ea238bc2031d1d17e61018ba30bf209b2142d341050918fe249845c8a13296c49145078d822fc21c8c17127c50abe10185d30e2e18645fa9133059509de9c895f9055d0006000938d1e6d00062838e0304ba3c241c88f3f0a123cf434c8ef90ba2000478090791166205c88782768003142479e8f091df217b41c88f3f0d32174483c8d171b6e22cc45b8e810002443c4608ca319320a8c318c6310c711426283826b1c05141e1c88f3f1e12141c3808f3c8a0f09a4790439187223c242838f39089e034c740450788820e460ba8f20812f080c04b417980da05e21c7c10b14fe570a1c6c2cd1ead0e2e2b591f2869f3314a85434d8bda1cf2191c2c50166581a173cb971935084610f82251cd1080e9c68211196e099c10887cd040617b417385cf071e0e2c5e1804b06464fbcad842118422080c303879f0f521e941c58f450d5e11242844211872208445fd87a90406181c357838b29f90846108838b0f4a1e7c7a24211869a0d3c01282030c0e08443d2850900f2128c28384010e5e39ea1a7c2030c0e4cb43e6434d84060b9c133834d17821c040ba8cb0869b1f34152834d0406181c4468c0b04ce033c5e6434d804a0e341c8838b254d080e173834d0c7e245c6568c3f185e00bc0128bfb1bb2) (q (ReplayFast.packedGroup 6 0x215445a91551e0d0f1e2908e011e523cc41f283fb1e4a3cb41e38f33089e152a1e3c025078e3c9c21b854b81a639fa2a4cf070e024cfc798452181b23ca2281c233158913de08f849089db146466b44d5934a568c4d144d3825e5482267c78f054d0cd619a91ba898b144ca4742d185a233720c0c237063a060461e4459975e4562217c23702763052212c04129c2011c09141258a9e0494606874888472b1c8658aa487af08ac68443d58b463c2c26a90028793220432e41c784a22f2a02cc16302d6022c26281c700b24bf212ac03b04aa051c8a2808b1a050ee608195f2876b042c1ae8000876346ac16343738db61be418a83330e5d0d0eacd8f148677107c78143338c5e4d1a197ca9f15462a9cb058aa486174424a4740cb9fc22a4c7e94047808e032c3b987752636512a063c1611795000e00180c683e3000c0f842e580064742164c00318a107ee00181fa857f000c3e74205800620120e6c003115d06de00188aa832f1dac3d340cb8afa032c0238cdf0bc64e349c782471f4a003c3b5893501321bbc3d386db0dea1bdc843413f8f3e4a3a065c1970be6011c2ea801b0f42032c0db857d027e07341fa845b0c8a1724360833b0d9207aa0e6c13f0afa4e3422e41b78afa011c0cb85d5105e1b0498d938d0399065e0658197027e06dc364857d11d208146ef89af2906116448b4205808e1b04417868d040a47243f785e123364bdc4d742058abe53a48a641b7808e065c0db86c30bc620ba0dbc047027e08140cb86892a7a1a343d080cb2346178c9c78247001e06dc4799488840b36b43bb8d10836f04fc0cb868d0d121e8402381b704da1ddc6d688f2839b006c0f54197808e337c0cb857d036f011c2f1931b00361e6c3d094e91a222ed474f938d0bf209b40078013292623cc8e786c11bcd065e0238e9f0afa04fca7480470026524c00887a10196468c98d938d04b6344422d830b0c8a0cec1909133289e141c2fd9510827f337c02340cb808e337c2be8231008e4c6c9c6824503b64f9418f8197268226bc31d40998f8a2652023c099008e468c06594fd1fcd032e316956328fd026609f80cb0afa011c04c8c59036e073415a41b7808e032c2be813f01321e0c8eb81b7048a08c41a1861e836f07440afd38d08b504fe2be813e813306dc10281b7019608c42be80470f421e6cade82bf03a2070408b8119203e48cc12882b102be0a5c2c88f8901310afe2be80cb008e500c122c23103b63444104806d23e9081606580471a26073615b8251041e02e403c906e836f032c118857d0c86351c9d0809528b6076a065c04710b215f406581b7065e1dea0dbc66b019504fe3a38be0819704fc0658373036e07442be938d08b618fc8eb82b701724c5c12285b927c6377c21441b7808e15f49c6882a827f032c1b9857d25f6344c129813f28b619b441e8a570a6e133a09fc0cb2c2621aa065c0470afa1e0cad48fb10c5e1caa023c04704d22cc4ab186ae808f4e3412d91a30eaa2cc42be8c1318b20dcc023845323ae0ad4a7e826904ce409481e8e332076402c34b802b05a9011e5988c1306e615f462c938d04b606dc8d1804708b6475c15a90d2808f2cc460983730afa31649038269271a1c6c12d8267019606dc8d192fb007a35ec21891ab22920ad497685b70b7653f409f81c5008e4adc190830b02060b9489e8204827f029c7e2813e808f0734133849312fe011c00c84c3189a38cc805814b2b61072602585ed118d032e598938d036e468c12d857d0392032c93c41c998b20ad415c80b9059106de0f98333076206dc15f8728836f12b41da81f318260724507816d076207042be81b708b6024c97e800704d210321dac1f30666468c0208894876307cc2be8171036e12b422d863f0d9217fa199d0692ab50afe34186250c321c7c0ea833283ef046439e41f3895a05d20f5d1151d4220820dbc1d1102906ae27b88df0ede22fc7ae419d80364b6a0b3c16102d20ec2001c00319be2cda002c239046a043a001c795000a124c00140578bb619944e785c88007059c00180570b12160c0518a4a82cf00142c485831669000e1e485830b1216145bf8167033a0014216842f16f2000c59b81ab036e31b426684d318c631a425c847918ae13b41ff8c72836f160c2c4858516fe2de40028003166e136426b84d11b62370425c84791ade0ffc2768dce8357059c0018c7709b2374a0cec5850b0616245bf819b00060eec59b92ed0ae61534927845a82cf001424981f7166e06dc36091e703561e540b3810700060eec2c48583171206740f9929b08b615445a0864f0bb63a549b9874d03d6292c87a83b483d707ac3c58dbe83e7160c3ca858903561e440f981eb0f1615cc6038a4a833b160c2c48b370d821e440f981eb0f16066c0ce8a4b0c9a2d020fbcb37036e1b048f381ab0f2a059c0838003077616242c187452afe15c4103819d08b652542ed86650bca420c2e4830b1072282ca88882f0a062c920dbc1670356000c1dd8b37036e36ec2a5845b0d7e32720dbc1ab02ce363c002857310ca06ac2b885550f2a041c02b879103e607ac3c5858303ee06dc40088ed0ebe028c56541f7835615cc2b887950b0628ca0d5c5850b061e542c483c916fd059e3ca81670b060f242c4858516fe10942c3805707ae06ac97e8a4b01462aba0d5c5890792) (ReplayFast.packedGroup 6 0x244012860704c618bc5218fef0325082e01294b11351064e012820b15962b1c1d38ac90f5e0c3418c8a85134e540c0c9420b804a20dc105830d063237cca8185630b2e227c11687f309da26ac1ce8a88841710d45b9822d09d9024600d8025008e02dc143825b056a0ae45218589074e0244303862f13d22dca048c025008e02dc1d38565022a02444838b31271a3a5c10585910cf61004704420b804a011c05b83a70aca3fbc08a820f146215c42c8850b07ce166444f87f3111623642ca8b8d062a3b7c10584d50909165601283b306262dcc5cc93b5090916461338025008e02dc08a83a70b220ecc95b8b73263627a428c8e711cbe3e5c38e90de8b23011c00d8025023e16442e39503055a27922c8cf611e86381c3808f5e8b1318b491f8ccf25b90e9e0129166854332cc206428784b60c3400d83a716620c6418d82b50572290c048826922960a1c2dc801b004a011c3578fef271a241c58d94cb2a06566c08f858900ca1004a5a82a08b13006c73a8247002625ba1d3c01b126a16243ba85db074e3c7c10082530029162600d858904b63c7a2c4c77700360dc449a831b0b1220949a0888c8b13006c12d82b48b0f540c0424585808e152a2c1c7b90f6a2a9227dc269263600fa242ca7d059a2a1a0d9c7b3036655e221ac025214108d611a857903b910963d695070ebd0e460c49250859f469c55242b193fe35a4a5342918f4213ec24240199fb60a44134801884cb01041c8420381f21b042124019a0424e3400c401d8bc6080a00cc6070816104421a8f11204a01042f18265059e223c101801d003203d40798ad904da504c2c18047192a047c0b582b08b071b7436c86bf187a2b6c4c044358c0e10447ff84d1204a406c2838fda859f048c09082af808e519a148c2671fb5078e3b982af2729032e598877507461dd433280cb0cda06be332882f0b92078c2a840cb8f2e53f43b9849304ee19b436191b3019644fc23f8dbd041e0b3c0d7872d15261bfa065c49304ee46cc3cb94fd0ee610d421e841d0522495c0654291808e05d4148854a8abf24d42f245518ece1e9a230c74b1bed117e2058ed328250a6633584610ef21dcc332866d0896111414c8fb11a7a1de43b984610cca19b414c866b1f624f4c2be84450896114421c85770a56117c2a8855f29fa01e4769826c8abf3f4c1b08fda8aa3120423e94fd07de464a22fc7790ee61184332866d053219ac7d893d30afa11142258451087215dc00d8fd51fb23f4c7ed8ea91bae4864429885d06c2117c24080bf105e49847ce8899260a01e4877826c86c329347f783610f91118633584608a8f047c648803e88c31184202844508a2323a230c76d124618bc22285d30ef21dcc2aa864f010a00142a387a10ce218f42be8fb1003611849e9844b0aa23e8449d8341136e414a2a8c6070aa22fa45b78fdb243621043e44553845a087c51f455184561a822a3c62f088a1de43b98fb100f2296422584090a8e3e822a7c11f007d152e08f854a8a9b23dc4cf454bab3600fa2a4c6d9092114863f4948e810b02147219163271d02162908085280641b2042c54920ae00ac2e883bd10ae23047ef80250a420214835825f1f02036483083e90862416c82f8cf91ad515267ef852108860364830452180ca3eea042c08520da14847ef854907be1c0482b45498c0e019420680cf2281148683080d91fbd02162909061010a034476340858c0e0194042852180ca11247dd44f19ab64342215c41d25bd103e207842b0819131e3178bce8947044c51744a18a6a203a24dc9a913322eec4d344379a2247a21fbc7b90f662eb21e3c1fd0fe904060809588875f248c4e7840c800b12742d28a4507ee10dc1d785ad0942006c2a981ff0cfe19f4251849b0cd2112c7c785b5217601dc0029296875f574424e92cb07ee10dc3989259078e0ebc20843c780f24b2c1fb84370e6249641e343af8896169c1d7443787ee10dc4c7826c886f574424e83f704ba103c2088061086e112c38a9394886f176c1fb8d9d094216b49248979242e24240ff86c3059d0fde31795d10c5a293c24e83f7259610dc891446180f246ba21bd39504722bd47d843f7aba24b2c527849d23e61c543168de50702492c7d843c7a72a0ebe1c08fb086730d94aea42a586720a1a01fcf07054a39fc1e3803f1e520fdc1d743c7854a39fc1e3933d075d0f1e7918f330ba20a9473f802f077a215442b88b511820f1c79886990ea6183a1e3c03f1e52100c1d7c0cf1c010a961528f23078e3ccc1d785491c010ebe01f8f2904d60eba1e3c03f08923ca2152c03f08863ca2082d4291b1500fe1528f230a4239fc01f84371e4d00fe1528f23078e175c2908e7f007e121c209854b1e5e0ff41fc817f1e5a0f8c2ca8f2508c2041431787ed1bc212449f884c71e55041624380bf1aee11f489f847f004620bc104820f21fa041427889ee8a970a947918521089a39fa1e3cf07054a3c8c24383c6854b1534700854b1e660eec135825d054a3cc22a6c0d91e0d152e29094031cfd14860698f06854b3c8c34b8ef70bda0a9468b8e7e854b3bdc2f68f230d2e3c1c8aa8dc9116e0a8c15288c11dfe18c464c444f8a5635421f2c5b70b7e20421d7cf3107d63c942f583f71e463ccc1f28e7f1e0e009434c9155116e23041d784311e4d0f9679885eb261a))) (q (ReplayFast.packedGroup 6 0x79c0fb81e107464f0ca169523027e0d1c10d89a9016e18bc61e8ab9025e055406780d92a9a55a20aac10d274a055406987f10ffa55a20f0c1e1154907de18d81f3838e2a920f3c1dd159a2e6428c81e7038e2a9418c830d1352546c54341e783c22a9496c8acd03ba26a41148819113e1fcc0f981e7150d07ce56681dd135208a440c889f11b21fcc0f08aa50a322e6468d811329762c1c2a58949024e00fc55c80651db208cc27286e10612095487d41e796be0caa0f0c1c703bb15942b181db83a202da0e3c1c703b6143455c41db838e079c0e385930dee146c4d488411fde076c47b41c7a6c6071c9d841db8b260e4ca7e82a5250a28f40ecc35f03a3011c56741c7a6c6011c51e41c5947a2a920e1cf9f017711f43d081c308fa07149c68175008e11fc3bc913f041249fc05d8c7f0b1107160e285dd0be107160ba81c5069e33147d8849300f2102a0e2c5bb1bca0a647b241c38bbe0b2a0e0d4df0e5d06fe003823103b906566c784a51b51061647192d5054d05b6249801882bf123c9d281f524bd02a6098878d0645029e0fe820703b247d2037c16902c2076202cc07923022a8c023918100b209bc118800717da01ec5b7806f013602a45b78b71164256bc46b881d014d02a628593d92435029e1b4829e80b3460403d8b6f0462001c5f68b210dd201bc02c92b70a16029c9958b71295e235c4698aa30152514416d82bc81532dc45b2820d0e724902053d181000e08c45f68b2100f62dbc59c82dd02d901668c08231000e2fb4590806f014e02a47e28aa31a6e071402c802516720d44809407b800e150a037c3b302be001c122918116de01ec44988e500de0d1c2aa857d16e2475439c819480f746040b683b3030a15cc8c08b6f00de06142aa834716ca1ce48ea88eb11b201ec90d8b610dce34d203dd18115461d5436c8b6f02be001c118813d02fa142cad78b21228a040c03d4185a3021d540af80070462076c9f2818503322d941068b1f0a822ce447a84a516c2355c36c9070832b15cc5b2415f808e057c18f86d882bf46040a58aa3004a096c7be8267271a38cc805815f20a101ee012938d240101be0238007082a066c0f085550462065491e806f23022d4c5b28b39000e142c0df852d00f62d8425f9231094e524c84541bf96e21cfc5b786d905ba475459088ed108623d4ace8b61094a35141f0920282db011c5b8416783a2469a0afd00b0b9e0466134903a822f144c9d492110f8d031e52382fa81271ea47fc405994b62832003d38d00b20c7c02386d9022e04640b0809303864fdc003831902da0c4c0b889df0462103450186cb167e343476d4093800e016418c831f0462024c02380c729fa005c36c91d9167e3fe2049c49f00b207cc04989df0d65024e049800700b20c640b0816d063e045c08c91810462011c36c80c729fa06fc00c8abb173a08640b38a5b03360a241638460818f01640b08117023208c491980c7038e1422049c1f300b1001e02c8665038205b40b889df0462057c04992fd000e103a0afc1d503a2516c0af40598fee011c02c86d928b641da02dd38d0819016602d8079008e1b644ef8059010a052c82e8e4b20ea17340fb8027002e3b3a0fbc04d23c201ac2878b1280b319fc03c80470db201647258ecf019e3f9a02dc0790462200c03c828f02c61a241f281f70cfa485495a83dd0dfa016c36f41f7822e046403081f724691a2614781630cfe071ca09467f80f2170e4ef826c851f01e44ef85c304da045c08c9235051e504a0fbcb9d03ed19f608b8119173a2c9c39e4251804609448114679a8064bfa0e7d2eb10a105960b281ce80130c3400445c780f2171a1c8c3530721134e1b595e48857124c21543238a22134a0bcc48f064504e609c81788cd700ac6db43f78f7a0fda279c20f09e50f9618983e48c2b0094051821f243d15761d6861483e315740f843cb8b9e0f2a052c2930149120e2ea84828ccb05a450744f383fe13ca01ac035267519366f2902b18751916298817e8c7b387493741ed913e22743f987fd02ae07b40da46318aca23f433c85988c4b127400c461f9eae0d9499a878885b7075c16d46198a5e00122ffc523000917ee3cc80992ab517ce1bc804706ed179604284d7007d178646290292062132480245c78a6a16b22dfc3c318de279a2dbc7e9233d16d633b88b08b5b18bc20845a78c6a3efa05cc0b929f9165e023811e8b2b2d1401280092a56009416289990b235354533421982c205a410c458988aa115c14c857e89ef08ac16681b289ab04bc93b432f865e02f40128fe10bbe4c5c01f84410e490cbe22280bc850f00ac2e8935483273de46b240c1ab3613da004cac700122b32048c0b9050e024400d831b0632424418680250db2540c0c984871fde0a9424086cf14860304896853704c21d2c895843321b5064e01295031be6064c1978ac7090b2b2454289a70f5e2482197c025106e158c2cb889f113a1fcc46c88d30ac60094197839d2b5e26aa197c025150e2a2434c8c00817302e45b9831f04160c5415a812d074e024406b8434817302e40488434856b009424240b98e0e0e9c19780b92b2e1352152c48729463fba05cc01b064213d41278c5b0e0602e415a87a70c960a9226ac3a7004a08b418994e314f90cbe38383a7004a0cbcb1182cd15710cbe116832e850f) (q (ReplayFast.packedGroup 6 0x2b1c286810906de0dd454b8b55159d04260048ab900aa02dc8c08ac70a1a2e5456686e71a76227c44d888b1126039c2b98ac101ea15f456740f5894e14342b195aa81cf2e545669181158e001c0048ab90a0606fc54b819b21ce2b0202ac055159e51a410f800915722b1c2b2850d0b32227c44e88d90ffa039c40f8a972b66562c2fa89491599039e0048ab9158e14340d48039038a108a02ac055158e3b8c44e88d3113e22143d88009157214342b481151a9a4ee440d84df0e6e0284386405580122ae401c8eb3154a3d5c42688431b3e0e2c560400980aa2b1c07380091d6626a2073caa5001226a48c080b7043e00e40738acf06ae15a47ab8849036620b456080f50702045416882ec81cf002407389a880ab015405b856503e600244d48109285a2b32084c00913520454084856519a2146444f888509ba129449641098dc21bdc5668cd10a32227c46c894880ab011c5678563159e015405b87b1045a13840878acd19a2146444f889d11b21ff4469836b1a9a04540848b9b03761e3439b88830e1602841e5410f959e01542c98009135204f401c818116ee2a941ab8fef250d04263d8822d0b3e227446987fd113e22141b58d4d022a36a408489730b1a1cd439b8883096a17441e44055801226a41168055038e2a9418e830f159a538c5434055801226a41188007027a14ac0be4009827e2b340878ac7045200242438fef079e01540d2811100ca0564205860709da07420d2c5630aae2b3c97b8ac082b3043c00483c10776121c7f783cf158e01540a581c7154a08cc0ac8acf0afa0dd4158801703bd056609f8acd021e2b1c11480091fde0f3c40c889f110a052c6da94e52ada2a1a088c05503a2043c0048fef079e2b1c0a5813f1b6a2e64566822929ca35742b195dd09da2a1c3728159113e35140888885094a34a426d40e3928a4e7a004c10f158e04fc566803918662a940a58009021e2b1c09f8acd2952226c8c8803918662a94114805529de2b3ca728d5d150e1b843c98147061245c412480e2827f18bc294810f158e01540238acf0ac606b40e3889f154a1fcc5e9839d150d0476552835f0845043e087805481b315ac5ae405580aa03641ab814b0239036602a814b01b204fc18881558db2030209fc0d9150e04fc18d8acc827f01545678931016d036692c80d881c7238c53a40d9958e02dc02a8acf035a146c44f87f3110a244c1ce8da9159a2a1c25285292279015605b8055158e1a6c552814b0a960c6c0a5854b016e0154563869b154a146c085821d159a2e64ad0830d150d015605b821d029600e402a854b01b2128c9758aa506420ddc1ca87a30a4a1bdc3a3884d158207943d38877034a4bd4243846f0ce2104c9418ab081b30d1c51e82ce80ab015451e92eb15490156975814b09461c0c05b821d00722a941bb83950e8e1e8c42687a7158221dc33881a525ea104c6448ab1016a11ac1e1951c8073006c01c80e306260c344d48aa500aa2ae438180d9147a04fc3d3874706ee128a09fc03901c60c3455280d9147a0c4c4d4811d8702128a06cc05515720364563810f8a464b2a02ac03901c60c3455283131352089c02a8acd0dce145c08740e381b22b1c92c80e329f9043e4be82f503b5038e02a8acd0072036456391711572038c28b8cfd1351038e01c801b01b22b1c92c8aa504564d843708055159a0bd456792fb147a0f5a02ac0d9158e00e418a95ba80730364563803900aa4bec08791a7154a038c18f89a9147a128a071c055023a1d1c06c8ac7021e469c5528acd0f724bec05b8221147a253c071884d0ada20049bc8ac0823b2b3406c8ac700aa4bec05b810f234e2a941108a87136e2a5c5738849108a0b4c41a883b05ee0ca4124826f22ed043e06c8ac700aa4bec05b8a87021e2a9496c955106e226a45668833152d043e1a380d9158e015497d80b700360e4c11083770e8e1e9c07185550ada2b0408a95810ff61ff4449884707322b9c3c28acd02621bdc55c40e38036036456380550f4e1b8497d80b704420e4c01c80e3159a0c84972850b1a11038e00d87a713ca203437a86f30ef616a42ef8201002a53f202ac0e300aa00e406c8ac7021e127438a410f959e2a941af8a87159a0c84374823907ae142c2d440e380aa2b3c54380d9158e318496c9551234e142c4d48acd12da0b74a524055959e2a1c06c8ac701c601545529551234e2b341b782dd152d015656780d9158e038c2b78ac10e7200e402a89a90aaa1882071c03900aa26a456780b701c62a1c06c8ac72aa224c456640e3816e2a1c01c8055135204b42aa8acf154a1ecca4f88490fe606f40678c4e80ab155456780d9158e460418f831914620d5c5668aa508f61ce449f403981b22b1c92c94fd027e043c02a857701b22b1c01c91f31351015608380b701b22b1c92c8aa500362b3c1ab8569293e213440080f52b0206ec56080cf0ad61d4472293d1174a0154071410f807226a406c8b29158d03d605b8acf154a1ecc1109519152d00e606c8ac724b22a940a5813f016e043401f8041021e047407980f502aa142c297852311c22ae42fa8acf17ba00e44bd41558296021428e8e0b208a2b3209fc0d9158e2a1c8c08155159a18bc09f415581b22b1c92c8aa5008e2b3c8c089a9273a212446c86e91b0904fe7e0852f1c16021206cc59303ba) (ReplayFast.packedGroup 6 0x1d3c8bb432d804a566ca91811304150cae00d86b0865314d4203412b825204ac3e5431d888e4a6a18bd4a9113a234c44f88d90a3e0d54a9a86990ccd0c465af950c84e3480c3d4893904e10c3e84486aa85f726cc0858a1c85ef047c106803e85eb08f40cc8b3e85db2b2c28f8ad085d71d741af914e85c30c3487b42dba96a3c52169c6750cee2bfa168c7bd0b062a9a167c36f0d950b2e2878a9e831f18d42f583ad0b9a202c02683ad10ba1f04258818f2abd0b069c682bd85820af484e8b3120a90b061358e5b0bb246ac00c80cf1db90af6327801921361acc05f42b186360c3418c8df2854b32a494f919e853f418c70b428f81660b1492f411182222b7c1628111167509160038244851b044c248428998ce13fc73c41818636060213bc0092a562d1424782c513320cac5334271a0fe09563d487128453171435f86c3257d08862898bb084331a14340420d82260baa104c6bf068107de3308bef17d507d677d8aa683e7024431c41e78b8a107c69341e58c7e0ab207ac5d507da0ffc07a81e50d8617141fc81350e4609a466f931708ba1b648d48483003e2eaa0f2c33b00a103d60f381e507fe0fe409a862d0e46175443c899500364b6417080191fde0ec48d480f483d32934278810b007d079e39181e714c207941ff862d0e46142c30381e917161f247f78a7b0e2200941ad936883cf079409a862d0e46175430381f303ce0ffc0f281e883e71b6c36c86bf0d8615dcac883c70f0107a6316825f22ee00620f3c50b17161f245268fef0442009473241e5826a0ffc1fc81e519be115a0f2c1e50e461ffca4b41e587fe331c1fc83ed026a114c22e82771a29078e09a8e4903c6021427d931b02fe097c7088e21004a18b401c869d1c7e18bc1fa83e9093a38e471d92cf0ba2377427084aa83c718b409a8e4907fe38fc71080250d3a00e20f0c11f02d61eaa0efc2710f890776a9e819683b70d3447141d9845a4dd20e8c62f063630f20e3c00723d102ee1e780ba838b0d1c0de877e837f190c04b41bd8b561d1c11e41bb8eaa15220d5c36b142d04e63a187411726358a039c007046204e4afb8073168d06963419560833b12348ca419b800e2c8a0cac00716e90606012809100720c34a958175891e16520accb31267a4e340ba8181032a104409a862d0b62066c7d8815908aa25d40d54159a71a05620cac181271a05d4222849f0329066e2ef828c832b177c98b9395035506069c6804705323a6496c811f035505d60ba880f078207a20bac5df02ea25e437b85ad0c5e124c6b94175838204d42fb4173998a44e20acc17502b205cc0ea8ed882e74b6408f415982b21de42228183087205d40b9866309fe19a4029819d0afe460c94b81fd084105ce0ba8159088a060c0b985ad176a203a0b9c779068e10e422285550c9e4e5494b802500122964a8190c510e21a7c240849b1f5e1dc4a95415982ea0e8a09fc5a307aa401209ac62d03c64e3498d8135198a006c36081ea826b18bc4ca41318e760d548f5412f8b7217143208f02823b19d43dd91f082230b341608ae4821f01045ec8007290104260038a7e81eb4fe40f540d7ab06423205fc6990153009401c40a78e721ba4212407593de0212004c0551352002455c8075158e08a405387b72975029e0048ab900aa26a403a8ac70a2a04bc56680a7017e02dc06b8acf01ea2a5c1b881090aaa15c4560818b02e6483c44f889b1116224c05441098e8e02dc02a89a900122ae43bf86d10226047cafe84bd13f62b0207ac0bf016e002455c8055135201d45638515045204bc08592c1159a02fc05b835301ea1e14053883f07220cb41d48a8681eb02fc05b8055135201d43ef8ac681cf08a42cd918d146d035e05f80b700ea2b1c0048ab900aa26a428a865a817f01d456380bf159e01544d48009157204bc06b40bfa346029e05f80a703b22a9205fcaa500122ae402a89a900ea2b1c28a803923f2029c0238563159d029e03a8ac7016e15945528009157201544d48515007207148fc4075893a029c56780bf159a4a846078715016e0d5c552856b00ea2b0205fc49d00aa26a40048ab9017e2a949e692530aaa15ac05b8ac1021a129c62040bf80122ae402a89a900722ffa053c0551352002455c803928d64bac5668bff154901d63d9803900aa26a410e839b109a210c424888b001202a455c4055814e2b3c02a848700ea2b1c2998acd230202dc0048ab91d6647cc1ab856b1281029e03a8ac7070a015203ac009157200e4116850d00ea2b3ca93889b113a229c44988d3109e029c05b80bf152e185c39d95cb15822a942b980e7068e347a05fc0a7016e08b40048ab90a1a01d456795271136224c44f888b00aa164c7f783b3159a1b9c07a8dd51581029e11680091572143403a8acf2a4e227c44280550b263fbc0848ac1083a029c0ca8a96814f1ec4116951880eb01542c98fef090e002402380b702122b042b8841d1cc21c846dd80bf082e1b0403a83c1299611540ba80a68213159402a85931fde122c0048ab90a1a08b40c58109159a0c5c54381352b4605cc443889b241d04260c580091572129c2b2850d0072334437390e709d2227c44d83c311164644449879709d614fc0988a7503ea239c267405580aa02dc0e88055016e460456380091572143401c811d00122ae402a80b72302))))) (q (q (q (ReplayFast.packedGroup 6 0x3fac08d927903d611e41964071806a005405380190892028c5988ea8806b02ec02380150652193c52e8071147e00d400c8493149643c465040358176011c0388a3f0cda2cc414c80150076142c1948487149a00d419680cb079e297ca758a5281770054023803b065202ec03880c1149a123c243866d16620a640238329148200d419680cb079e298c1178a54806b4e345989279023600d48e040c1817601c400a80a7008e00ec2858329018229041ad90ca8183005400c84930076011c05d8071045a142c32784890daa28ea038cb31053200549c6807081772cc41ce8015014e2cc414c856501463ae2038d1dd00e1029e02380b7002a2cc405382990aca3f82053c329001200ec053853515921ed400a864f017600642498aaf29b2232446c8329001200ec29a8ac90f6a14ac55b850b275102ee5988299002a4e3401d852b06520024023848710e202ec74c8775154628f47e940bb8c2649e48cb811b2695029e598858480e3011c5988e99197d00e624989a0802b2cc401280150b0a0ca40128039058a005401d850b0c9e01c42ef80bb0e96030429b93951f620d1c053952b14e229e411684a8814f0ca46f2902b16da009401c8b310c9e45c4752824902022b2c5648abf014e2a12080c025291e08b444f87f3020205641888a8309522a2a0accac309522b42080c9ad09522692060c3291bca40ac59885df16da009401c82cd0a1614a4adf80c107a2093c936820127860e9c17f8435153e2a7415a8aa10fc219d4378828281830ca40128039058a2cc432794fd2a5629c453c83a3045a0d1c25440bb865240ac6f28b3100e2177c2e48641003600ec3a480bb0bce14a4adf89812a2a112c2228ed308be3154a7e40bb865240ac6f285df0b9240740128015272a0302038c329004a00e416280150076101420083ef07f601c429b939509c2070c7f790b52a5209747c8401580f200ec194802500722cc496c94fd074e123c05d8047016e159400a861b04a609b200acb310036005449a82991dde11248634015865253f4598801481772cc42ef8329205637943378c8312f2462c22740158bbe0054a2d8ce880772cc401d945b14b100ee01d8b310176203c01295031662021205dd38d0076516c09a8329267a10442228e791662015c0128329008e3a6405b83a71926082a01dc03b088a1104a1e931b027d015e98d8a5880770ca400c938d0176056401d80471bca056c02b857302024a5c8f781d51159040619480471bca330a02bc329008e379481585e1287a04fc08084991b66222201dc329271a015c21e84511fd61784a1e813f22da126401d835480af006419480bb02b2293410f83610f923fbc598864f00ae05cc9c681352879015e00c832902b2293410f83610f923fbc9c68407035e1784a1e84990d82015c32641af86522cc432781738aaa0a6455d9571108e234c3b140bba71a05cc0df80bb287a0ca42ed93950d8206ba05dc1bf02e64e341948b31053210e46f293950176479c94b41bf82e605649c68329166206fc14c8439272a070c94b81e7082201e419493951f6207541c041e786524e5459885d3260208641f8861d17223e142bf81d51f6106fe9c685e082e74e340b985e11662203c5988299051105ce0ac83291662079c14c84391bca12040b989f92232479c25e91e30402083c2b981bf066e0df445c838483cf2cc440783290bb61264065862b0d8219040f38ce2860b0ca433793150609032e19486d10ece015c065441f865239e2209cf5108263c6220dd1ab08b617f48c241318262289220bc041140908161c480b30409105609e852b256e1aa211bc237063201e48c444139da20062207c8e90c090fa65d490c880eb14dc03a43cb8586044408a885e870b4e340008ff309ae3fa21a7c5db26e620bc2a84203869e080c72683cb0882395a101ce370406394c1c28001003a39621c2ce37070a3962101c4c909ae394400082031cb10f760409401035218d4429885710ba230420d911b0a7227f21e5c3cb01a60d3c711849f017d0f2e1a783ff13be0d3c0008e5307ea135c726434f869e0f2c71180250c5a00e21a7c0d31c6e2cc472b834f017e388a1ebc44d1b5d0f2e7278e230d3a395c5988e3687930eac915930c8687540c1a143c78c5a0da2071d4a91142441c07143a99cde4c220ebc51124450596afc87f4811715a4ab4408999be00f400b938d235616ec1ce81f3229249e494b920103ae13cc055808902ca022a0f9c39d235616e400b8679007a337c1d494d1120e07cc8c0828d04150ea633c802500720e7412d933f2806005c66f917706320c34060836f14361c4ca608942873b4cfca01867919be0e541cdd077017e41d21caccdf1fcd0e4602985f285f304b437681b70d720be20c7c18f0fb90e1626884d71ca2141c72940d3a09e099c72a83851dae034c1c8844320f50e4606984470722005c00040d3872a424c06994031dad034e7fa80d321090e567fa8025069e193c15d8038872313648474385819e3fd21b4c49f069d0d5e51c824686ab364495489f686a34d0431d434f86521aca1a6c3290cdd0d06050865523c10cb69c68135271e102a195c007086d0ca699e8b31093e19e4647407780625212038c40b04ba099c524832908160cac012803904ba01c403b832d1ea2005c3648d03023e115c22e952309ca) (ReplayFast.packedGroup 6 0x1e4c2c040ad815a00ea07fc79328e102ee022877b0c4616ca049c047008a03fc598877d06360c54aad86830e52368c3a38a1115020c7c33d836d04b604dc5ef80bb14860f2c0498ff91f9a26da09bc0ff008a2cc418a8a112ab61a0c394877d19b219ec85483f304e103fe02281a5027214f400a40458c5e011205dc4f1149a0ed43e440458da6091c0be800f008a02ec37a86f70e32421a05dc0ff0082011405d8197026e006c09f41378da21b4c07f8197239e07743ba8045049e05f405d8727083503fe01e804500221b4436980ff0e3204dc2a8882f006504de05d80450082004c36887810e8a130c008803d01fe1c9c02387470da61c642b0824f08ba116c156846d081e0e8c0f58253079503fe05d800503ca1e0205dc6d10da6077c07f87690eee1b4436980470176142c4c085350a5e473c08f8001245e13e41068bb12b3502ee05d8207026e100c1339138826f1b4436982070ed21dcc3bb821f026e139c95d8cb3075d087e36882070c8e087c13486d30f4203fc3b98777008e561c08f80010762566a10fc3332271081e05d87690f4e27943e286f702fa124c21f8d7282fb1b4c9c740bb81fe1dcc3bb80470c5e02ec08f8001057648ba07fc0ff294205f20d7c367022a3c6c78592bd1e1d03fe0d7811301fe011c08f817d003600fc3938f14835f15dc07f86d10da605f490b91cf105e19c42aa80470e0e13c40d789911326260c4c5822d0f760a3c63c8bbb01660b1410341af81fe1b44369817d242e473c417877706a6087c4f0890f122226d44e581af13c5087e1b386d10da605f490b800906ce1b44369817d239e26642aa86d10da605f41b39217105e13c407f86710e0e269c16280b5043e1eeca37828f18f2081e8988d430b9a12ca07fc57704c60d4c1b3835d008e081c10886d10da605f490b91cf105e1ddc2aa87c901fe0a0c4eb40ff84c60d7410386010a16011c36886d302fa1ddc28d909506e603fc78286472be64aec3c3428393aa26cc485890d13921eec13e4263840e011c36886d302fa485c8e7882f0ed21ddc2aa82c30aee29341448283131223fc480899113060d6c2db82628507142c28d8a3f212a28941b9828323310a264c9851b14b90a0e13780fe840f142c0be87a10eee2d9c18d872e82fb1ddc3b489e50746011c51e86d30ed226044f28bbf0eee1b4402385ab078a47942a3820703fa4c6c0be427d8fd21672127c6d10da6077e90b81df049d098e02383930b260054acc851b04c64a1c2aa92e884c70d241ae8986822f1edc08b42578f4217ea0adc51b02b5093e1948a5084730d3c01942378d220b4207ec49301f9087618a84c68433001c213407180e2452a107c52b046d03de03780f683c709a40f1406f800e01ba105c055041504062dc810083f30ca431541f18652320a0f6c329260107a6598829883cf0ca46f241c38c3200520dfc5ff002906be5d8852082f701a43064173843a07b20adc2230c6105662aa83d4826f07e49a3412f821e0cf208dc7ad03e104062e2833a81af066c1188573000e4adc477893d00af4e347b1405580ae2cc497f805706322cc401280550172460411c80d704c6040465c823d0702127415d410180ae0c6405c83131b45035e02b831901720c4c6d1805706320c7ca7e801b0572083c05c8079230208e40bd8cb90082048c07c823d07021b6425680d680af0ecc02b40cb800e05fa02bc10123ba2dcc09783a70a32009402a812f002a032c02b91dd0236011c05b8f8d049e41cc15a83a705a22dccabe8ee4825f015c023807924722ca409b916480af04bc9e98159230208f4298805720a50566065801502b104be09792591ab1056636c839a825f04bc08d801b00f229647c28041000e0adc1c0837f04fa3e2a097c0150196519c1cd411ba3ba53f4080c36901974b6406540e1804a15ea065c0cb00f22a32065c62d29fa006c12f82b881830b2c65340bba71a171a051c48f0616581a043c22b0aa500ce01980a3000a0ca46f28087193a02ec30c853509e2047c14640bb800a02ec2988014817700cc1948de5193a021c0518b31023e3ec40f492590701021e04391810029021e01983291bca3274051848724a613c4a2d828c8067028c2438015255607fc0fe866d16620a6405d83a525f64e34194940326764e3c0078011002600cc5c19175237a0ddc3fa916f0536021a05dc0150ece00142ed80a3090e2cc499d938f0bf2003c47c80ca814f0ca405340a3818202ec0518b3120cd028e00280a30abe006c31280148197176c19640bba67a02ec060c49d002902ee1948b31002a006492c9177014f00cc6c14087966225e4a158257061101c6598829918d5001600280148077123c92e948e806b11bc86640158076005401a938d014601c400c84451dc101c601d80350146005419480710ba60fb42d88c83202240647d4808704be3df2038c5df090e00ec01a801506522cc43378c8300e2190413683ef0a7501c6243938d00e2029c12e840a814f00ec01a80a3002a4e3487588f080e30ca401a9315190600ec0518015271a40ac5988071079e0c1493683ef0402083c12c80a70a6e2d6426093172401029e598945b2775028e19485db01c101c60e1812f0c5500d600a803b1662029c9c682990cda00d40388487014602ec75c8ead09b2133473e8ebf1d6a21f419640bb808e)) (q (ReplayFast.packedGroup 6 0x49601280412636049201bc0250d8a193c01581491d7e40d4805829d1ff204d40098041006e12449008e331982236c3898853048603a4719920124f23afc0c98457081613bc7424193a4f2402c1d5802f05aa10b48088da5203104d60128ebf053a3fe417a812589ca4f8c309402b824a009401582671fcd03c6012807d053a3afa015c02b0bb2049407893170921027e6f5829d040500ae9c68025024a38cc0928025201603c409280250922010481d8125004a142c002807d0d8a236c42981491d7e0a747fc83570e2600ac3358fe704b63df2015c24300560eac012850b000a01f436286531e92096c7be85ed0326012c1e4809f05ae1f02092c0f10a1600b4012931b0bc639f4002807d176a4e3474f87051bfe3c2c00985d1077a04d478c840d0822065c0928493055a09b46b986031a1e45b474e42ad84b6072477a4197a6360a740008bb5024a0e0209ac269007d049620884930db20c6c0e88d7281e303c4083850b271a009494b40f1805a132c26b85e3004a4e3436e86c12001029e002807c805b065c0168025020e081a016cbb5271a337c2f18247002200b43bb876b0eea116c22e80a704b6011407887750eee117422d80450db61dd43bb89350d82447c23782ad0c660492053c5f9065e47dc49a86c107a6447a016cbb5008a0094016801527ea00cc09a8005092a029a016c197176a4e3466f802500fa0cf412d8f67075617440168349077a214c1748fc704063aac7b9824301d20d36025875885d30094174829d1d4d0d262f1804526f90cf666f8302832f011c08f803f0b2e065c17ac025040d0b561f39296832f0094598807d0b2e1d5413481971e320bd473e829504ce4e341788dff0e0a3c2c12d882905aa3bd48c891a50fa10bd62cb8b31032e02240004197804a01f414e8cdf1cf904ae0cb82a8814b123c3dd8d531142232c883889b10764644453818b0ab608b41c486770166081415491a502f20a3c5b4946f009217b403f80a10b9a04ac05241598aaa056498d943c8577044c28884d484b3044c10f41bf8012123c539403d81aa0cec00d803d04b2096c0df8dc703e606048d382de84b3418c05441bf802e02a401281f301220aec8d382f5046903565989403191d029e199938d0bbe09b419d8015081606fca89860308aa029c3208035076e03541a682590e82310a19dc33307290cde70b833386660cdc9c68e24866f0ccc19b938d19be402a19bc019271a0344756433380320cdc1998cdf20750cde00c8b3100fa1a5c12d833719be005c19d8e0f1a7e37fa19dc66b1ef90cde00c8697066e19ac0688e90866f383c6e28dea866738bc0688eba8623302410342579dc6228446591070ace1ebc33a80b526ee31146a1819d29b2028431442138afa10ec2198571085a1da43bb8773008a03c410980f504d2095c9a380990d8209ac20484750622525c06a82c7125a152a109c213008a4d042b887770bc60794123847528f9084e5da843304250cc61e3839a84ef0f1c13b4111878e044205cc3c7017102fe1e380be81530f1c0544009878e0022105c3c704150cb61e383f686530f1c38b4323878e192207dc3c701f50c761e384f486230f1c439430b878e13c2184c3c718050c161e384fc85ff0f1c7f742df878e53f216cc3c716e50b461e383da85970f1c34742c9878e2cb2161c3c7165d0af61e389b6856b0f1c9c142ad878e461214dc3c715e10a661e389bc85130f1c57d4283878e2c1213cc3c713d909c61e389c484c70f1c4c94253878e2c62127c3c7144d08fe1e389f484730f1c4eb421f878e2802106c3c7161905d634b807c81230f1c02a8009012202e4a959523061a05d20c0c3c700aa060405c42079fce4e3480581fb2076173c24882671c66096c7be804b022656c20fdc2691fcd02362f6804b011a18420a7c2bd15c6430a075c2530b91020e03e8697207501f603e931b207901f67f2807d04d240e203ed38d034e081c8048f1b1bba216c3ed8853221e0eac718802919c208347bd823f009652143358d6516f601f463e806b0f6a0bcc37482a301663af40a6814f01d61c3c27187c111ba3e9c04181fa841b096c7f240eb81d603a4816916f1f9d081e1338fe480fb17b406280cd01a2009c025823f19c2069c80483ab2566236c6db95b10f6a214c8878d65049604b45b488c9119e20d40fd951701de01f20fcd19723de1bec4b241e9808a15d20f2c93506a2024ca7041e3816a02cc8bf8bf9186626d209cc31f0271077e218831c83bb0e0411e82028017002c9c68e388017392c0058e490bb60014447897903f207a40228e45047213343608e408017392c98d83bb007e077400541a386620b7c0d188cd0be50776366825f0cf2391c05f8e208017041c6f68e39005e174426884d90bca392c7208e4503c61b0472383bd10a6216c3e1885d0fca077427084ef1c7617ac1e6800b19e6080c4f58e2083bb12f4a1c853915a638f20d2c0450e61046e3d686e70646046c69a91c7110e1a4c46a418d8c5e016a034c67701660e24116950500762ec479d8bbb0146226c453806700d246448d288e30c6e01fc0958185831a0614b06412b85920afc6b2812b102506160598184832f012c05241858312061c0c240a58c6e01fc013806b29ae1f4c3eb88171016029416c827882fb4e342d64139808a128209bcbb32a0a) (q (ReplayFast.packedGroup 6 0x5ae36a89da82c71c1c092815f0a32164c29b86d90922047c0a4822d1032227c44284dd094a1edc44183bb1bd20754846801521be074c776829d114e213c08e958d0472123c0b5415f829214642c9822d1032227c44288d909ba2564252816304e2057c185816f02e9057e28c8149045a206444f88d912b2058c1388125110a137425287070db2124408f859302be074c0ba913d0a020254731417582c608b40a4811704f1058e28c8149045a206444f88d912b2058c59e899b0292058c59e848f0a3208b440c889f110a137425287b711061c1c09286d909221b2408f811d0b26057c0e9816b0a6e1c0c0a38d45141231244668e8682d70eec00a90df13ba4314017842d217e3a6c3f2940082c714640a4822d1032227c44284dd094a23644ac889b10de04944e38161022e27c20b0c703028e351462485be82bf431c86d85010a6d052609285190ac6087ca47889f11b225644e386d513b626b45d888cd1381049608e8519008e098ca47889f11b225644c281250daa2622092c263016e2ec44668982823b14643db85930e0e06a408a82230aca334408f84911106227436c83bb0ffa0474092830b02923d7429b809501ea386a0a4c2130446164c00a857108ae026c0da818b091e08fa092c6d9022a06a408f81bb002a3d347a78f53012a1ddc1098e050f9a169c7a5411d8aca088c668889d0ffa207c28c889f11b225644509107022a121c092811d0c2a2672092c615133504762438cd11142441c44e87fd022a159408e8615001104762438cd11142441c44e87fd0aca1edc1118519022a220c1d587070352047c24886d929ee04741b887cd120609f44668998823b18544cf41198dce143ca5740f9816a19d43de82cd04560e0c426884510961fac43b88cb033a11a4a6c80670bd6195432888a90c221cd445981b70f861bac1e640f1858a19dc41188cf11c61a9c124860701d3013c13640af8ca203a43dd8809100e1f6c88980f126ee0764057841881e3467c4509107113621bc11680a1176e31bca1b819c81d7024c1ba80b681d318243398c9681b70f3ca3d40c9883a3984a6585711b76067c07e944e808b0114a65409780f2032a03fc8e3009601fc0138184811f013c0054013893a004a01ac2b905bd004e6f08523271a15dc06d845d08a6023c00992ab040207f46f092fb25d6073c7f580c9008a03d43b5944f012e00d40d0831d0675036e9e792fb166202f2009c093279e37842bb92eb25f6047c06d8001002623a43c19325132a104c15e4013812619b40e285ab037a004c11486da81b74f3c97d800f2b3502fe068838e817b003c2a540a7822a170204bd3412c0a1b62027cbb5012a0014133826b012e41dc03c825d001e3f9c004869d017e419c1f5804f05be082c151808520ba1e947c1404f84ce09ac3988fe70746496483b800f001202fc12e938d2a060e7c35e90b71f2a013c0538ecf261a214c887824b049a0a8c1798276814f07cc7f34097812a099c1358731012e496416c8fe6812f025c04a826704d61cc4002806500f2003c0048ac91356540c05b88970aca057c16d82d9184e13941d14097812a099c1358731271a001438d8065035201e412e800f008e002415a8ad1159226aca8187af035a158c11688a1051e441c53b8a43156602d40ce811d01b6149c35e4095880a1004133800f00124cf414f4089801e002201bc69f02e900ce0038d80805b044c8be402b885a23a2009c5db00661a3437740118a8a50e474285c51779003e0088017001e00ac016803702e2058c0b58303017a4c5c2dc8f8d012a004c14b40378022005c015802500fa064c008938d024900b64ef80108057516c008c025002200ac08c802500223f9a015c011271a00b40158607004a3f9c01b8b3100f900b6044802500224e34805839d04b6099c8d585d90b720094a01807d00220094719903b1efa3fe4025828719460a4c15186391f510046015802d083e00ac0168cdf00221b62015d38d05ea029c66f8bb50bc6009403e814b01d2096c01580971ece1744ad8804b1ee60a74748402b85ea029c2f18cdf01d2003c0088025199600aa074c011004a0c0c8d4802a814f01e459886450029027e7dc8018812f009404f402bab2a07aa008c00f00561c9c07a8045014e460c02983a303fa2ed474f8011012e0dfa053c02b001e029c16385e301ea1c9c5da824704da00444b88981126a192c0758bd4814f011407a8727176a3a7c1bc80110702066404bc26d0bc6085c60694e1068a25c449a402b804a01f4007938d0a6a18bc01b40138556025a007c00f13be003c1358269004a05fc0158fde801f029c01581970626065c9c68b3101d2029c015825b01e24c6c2f191b5256e091c18f8319001e004400990f701f217cc0a491b124d61b5a0a4d2b7050a378c15c827f0d82281c4e640f9858e43646c682091bc503c6012938d252e00940748197271a2cc4053802b0082096c0b08169262e16e4078900b029200945098977012e094407c81b081e32cc4015814b004a03c4452419781d2029c015802502fe04d698d8fe681d3029c03c802a814f029c1338084814f02140128eb71c56009c053800500fa0a547d1938d2006068c1d5930d1f96214c121903526363c5412d80e9069a3dda053c025026a029a0c9c02526363afc012931b053a3fe209ac0251bf1) (ReplayFast.packedGroup 6 0xb02031c0571355018600783f907fa032c317804d0b0d01761b28569036501361fc92cb00ba0fd40268019001e002424683f907c60ff406080630b4a448c299844d03fe329c76f806113421444555406187f20fd41f1806080c7018c55940c1801e02dc004848d0026018c55a83650ad2257c27b89a1276e2ab2031c5a500c310cc8a3847e80bb0fd40268019001e002424683f903060ff454e862f0b4a0514553844d0181013602683f907ea060c1f1800f0012334c9c883bb153a1234160404d801e0b340044041860a0cb41848b6e806f26741ac89ac803b2bbc58a8d991605005e004917d274e018c93b87bb1545003698d800d001e005c00e8b3104d2002424e83e8803b005c92c800d00220b7a00bc017003a013c2e1401d801a003c0b88091023d005e12d938d001a005c02a811e802f4c6c020800727c6048407980171412017200bc04f04be007420580152636005c01b845b03aa0e8c24981d5008e0cfc0978b3f20a500de02080070d924f8c00b8471085a43cc98b85b908524f441c8401d84be005498d8017009e010400783e707c20184301845d08ae007400381cb20ce285423b82fe803b0f841f3811f024625ac23b81e0801b4e340068041003a001c885401d8d8e003600e800d1fc21fe47ea401d84ca4c6c006804f13be0ccc1f98612801b025400685a113be0ccc00b8c8e801b277c007801500fa013c00b800d0666006400e80370b9a01340af885510ae22d4460865d0b5e183a026cea9009e005403e800f01a238941f084331c4e1164714401d801a013c4ef83331fc5003621f8017009e005403e89df001e00348038ebb0ba2057c07f842d202d003621f83e7085a00540d38017009e01f4171800d003a057c429814f0f8638a46c5900c803b3ff47128ead1ff618d40408104801b0b8c00a81a7021e005c027807d001e007465e8ffd1c4a3ab47fd8fc90c6a009c04085eb009a118c232824302c21f7445e940122ae197c06681a90d2a1d542bf853915a621b4889800d100e03bc07686b90d6e0b920b0c243009a17ac3e1880b06024fb435a900109c2479a00ec017009e005403e815f029e406400e8fd882bf4c3446d8dea829f005403e8635021e005c027800f10a6215c3e188c122361d5407f8deb1d4e3abc12185eb27da202c27086b50d7653848f38eea81ff216c3f2802f07b903e607f81f681ab0b7c03e403d81f251ca01bc48701aa00da008c0110026003c004849d0a5e025401e80d50db20fa201ec49d007a14bc2988013001e0fe40a7845d02ab15e40aa414f8c4e14bc2918013166207b40f381f123160a2c4bc4011893a00f429180950026003c0a780f507f20fb44ef939124f24804008856b097a079c22b414f8012035419b403d893a004c99f8095007905361e18607054105261c386f10399029e3dd80a681cb063ca0040c5818a0afc0a680e52c55049606386a50b9a2dec2f48610818f1e4c33980c682071a1ca47406385ce52cc5514023879e124c6bb810100c60f6420583bf078217241b184bb00450126a6b8049009a555a064c1290ab9027e0388c468107123c9ea4071873a01c41b7837106360c64007815480e301c40cc80c9002e2cc4119826919be003c8d380090122020c04f40c99db201c61d18071199231fa038d1a7061a583c18c8feb26b60c6c0078071013602dc064837b03560bb40814071808e0dc40388feb0b7a0b841d141038012042c0d58173233e2b2a064c393013600244cc8103134e032400987b5135a049405b8149068e06e44d2856b03be4f320a4c9990206469c4d3412583320dbc0b38234820702cc00482c50cee164c247822d02f231e400a87e7220e15541a59191114226b415393c91dc609bc4d295c9016d014620e83cf020235dc6e5847d096e12e44178051183653d2064c9a7133e55444d540758026005406440578e0e164c28c8103024a01d402b82790daa0c344e94057829e015c252822d0dce49d46ae848f008e087a092c519024a058a02bc14f0e0e164c08185370292041c02386d900ad053e081811d045a098cb05898c8207047428c814f0206098ca47889f113623644378959130a1c0c0a38d45078631bc624898a8207011c081414f8206011c0818149023a1464131948f0daa227c64888d912b226140a7914d061a45120a7c593002a0d2c8a585710771040e08e8161113a228446988cb0206265c131848f0eca02da081c14f02ea040c8a68149020e057c2b9850282bf05bc383851902921b640a78161113e23644ac815f02ea040c44284a5030a136c2b1816b04b106162c9830b020e005428c88bf0ae6438c86385d1030a0f9c86d4185917e35c404a90b9118639ca0b7c3cf02de06120bac51902c2227c46c895902be229c427822d0e0e1b640a481070f6e09540ba9144830b14640b0889f11b225640af88a7109e08b40a787070db2052408387b702062a3c12a81758b160e6418689da82df15cc07e414f8e0e1b640a481070a32164c0a7816382be256446e88a302c31464116948f2bba087a0afc271138e158c59e899a829f351489e8501012a0f3c1f083ed0616053a0a4c519024a05240af822d1032227c44d88a7110a2364437884f09ba2564252816302c256344e182390e06051c6a283c318de31244e84161843e05844e3416382be049428c8163043e)))) (q (q (ReplayFast.packedGroup 6 0x948c0801f00cf011c032c091162d007e8c080010726007c1618079032a007202dc06d01210006044800100b6158c1af915a80b7016c03280930002270428d806680b701940498001011201ec4d8915b0ac61594515400180e60224166822b00ca024c31787bd000201e42a1807b00b605f408383c3090e127458b8a2506ca0e342b48c1901a618f442681ef09261a4c43b846915f1000600089bb00ca024c4e0807301120b3411592cb01b2260c02e89b88003003c5398089298a212441682cd0576044c032809300022c241af82f0800301cc10e8089298a212c465884d10ee212441a884502260b3403280930c5e1ef400783831f8205142c783290b960b2c4f28733000225a44b38add15fe0b4ca6c8c6f19520be40db85ef165500061af8621000215549e3811e80e70224166850b0a5e14d4294806713760aec58140678daa0222032c0a700ca003c9508a7280cb029c0558083068e02243de82cd072e211c46980670a5e46e4115821d00e603645119257093a14bc06c80a70156020c04487bd068e0b341cb88490fe608ac317805d13720434096815303ae01945808f8f0b1e2f9459940739432036402e8ad480cf029c04487bd068e0b341cb884d10ee019c56b831505ee1be418a81430c5e01e429a83e5027606340be83df210e2ddc1e18c6f15f1019e05380ab01060d1c317870705e6019c18f807900e5019e512856912b6257404487bd059a0e5c42588cb109a200442488350fe608ac4dd810d0116187c0968153013a02840c380bf00ce05ec06387cb117632bc4098124814f0d1c31781c30112456c46885550ac61594285851b03d2270403d8a2a80e714d402d941301d1015e02b800f133250b40568057001e266403980911d6629ca039c99900261e7465580b7068e29cc00481bf0312029a02bc057010601cc055c013019901ce044814b00e601c403680aa80e71eec2c98015015a0c6c3178073017606942aa850b001e039c07540738106015e007805700e629cc11993c3003d01ce0568057044a04c405680890f5e546202bc0892aa2015c03986572b261474537811b2c0629c2039c7af015a370c9508072815b003c53440ab803e2c72054c25301522bcc0238a290aca0d748ad40a9a5b201b603680a9045a015c3db8071053625544ab89b30a3e52a444f87f3008e287417d92d7238604a44f4856502b6182c441817b10b6236a036c06d008e28a434d89be80db011c054806d0f7e147ca5486d5114e011c427894f049d02a624780cb04a60a64038851f00ea0a6c10680472b6a093a04bc10b00c101c60388091803e020e0078a7880e3164c038851f008e01cc0858061061a003c0df859080e7003c05b4071a5b20092036c11d1305007e00f8057801e29da00fc01f00ae01b40388299053608bc28f8c33095e0a0c06585550ab203f4106407180da015c00f822d0eaa123c038895712aa26cc28f94a9113e226c46c886f2c02038c09b94cd15d6182c30487930dc644c4328880710c64fac6378ae909260f3c36c90b480e3007c039406d80ae007c03680708103003c535406d80da123c1168fb500e62bac03c819480e7123c11687b107062fac36a88f705d603e442287570e12020a036c29b2c4601e40ca828280af007c038805701120c64048814b045a1ec4247806d0102523c8988489113e2274450878f1116234c88388cb0d4601cc04d960701ba02c4032827b00d6071c3e9813d001e1f0c5338a6f1b164b4a039c073048a0d1c3b040918a16025a040c06d000e027c32b8a6905ba299a036c00702763404217806500da142c0564057845a022424780570a3e52a4b0e94d5299a227c44e88a10dc220b446988cb0eca29bc5338147061a0bbc1834025801e266200fc0a900e208b424782cd1bf6227c44e88d911a6020434c8519004a0244164801f062e034488881110ab21b848b98aec812308c4003807917da534c168402580aa01c424780250b2602444cc8ed9062e0dbc07040818a321c42038c0711452020411680ab015e13b42b18519113a234c44f88d9049e1a64068c75b0f1a4442040c0ab049e123c48d822d015e226c450886f1126441c46580d10ac60c3c32b80190926287c0ce933318de32a4013808101c9034624787b10d4e05b476a40af849e123ca5484c51306083c51040ab943a093c5a7848f0a325662041c693036d01c6068807101060a6c19c80ab0195020e03880d12aaa2bcc24789570ace2554116875506d6244caa183a90106195439a80af054a2ba4249841d0db242f2038c0d101da457c53b822d0ace123c1b583a90e6a550c32a891308e601c44a88953015e0064152849315c101c68af822d0ace123c1b583a90e6a550c32a93d51226164c00a8071123e247453880af054a29b4249841d271a115a076c567045a094c4898299041e045c14140d18152159c247919f113a234c1b585670f624ee43af86990f1a009447d8a7681070a6c0418aec8197123c06540cd801e29ca065c48b0511030628c86d481573d5c42688a30ace0d948fc822b035a01742868299041a10ac1414061810a003401f404d8cea445a021c26907f2018452c804300aa18bc02683e307ea175c007801905fe35dc0808cd510620212030c06107f20ff4317804d07c60fd4060800f05fe35dc1e080ab2a06329a060c3f50776) (q (ReplayFast.packedGroup 6 0x3c00481c30a5e32040164071893a15344d3406d808e02f2035c0f503f5019e03e8fd51ee2174482840659c4a02347ba405d9bfe3c2c4618f0c80b737340278dff1e3239f478582ad2619007e1f98332800f0a8c00340118546007a000c0110001016615182de80af290c0004051919a0002026c2b9000101261598000808b09fc00040418d16000201dc2b7000100b60168060803b007401f4035821201ec0cd91a901ad009600d80348043044c030401f804a04e4012801f0042003c00988310a1601e400a8047008243b48da92b700760f3c06d884102821e84148816503ca556a01dc04105be003c009850b106200ec00c8079002a011451a87990f421bec02492072aba0a82024c82501321032022c2df07be4a5c2f1832280830b7c00780130a1620c40238041082e4c6c0b48fe68083004c0b6803b80f2121c17f805126ce10541e781f88043007c044800f004a004c00a80d5008e02dc043800105be00841898237010a14ac0138aa3159253ac55b4021816600dc24786d501461f5449589290aca008201bc03b1545009600f808905be003c00080370049009e2478027291d00f611586d500772b245328a84806f01e40ca807b230200dc5548acb15a22af428986d4806f4604020819500660d7c01b403380b2123c0194037832a46041cb88491a4223645648119156d00ce02c822d03e9009600f80790112003c00080b71462077411e8381006600dc4958929004a495c55140378002007c044867705be3d5c4229191006e005406a865511c6012cad8938d1fd100de33b853111c60014124938d114900ce00f8381047a003c03c8001011219dc16f8aa90f7a0e5c422919111c609240198531000a229424e83d723e500ce00f8089001e2aa4565891922b5009e45180f0803f4b64003801f0002003c04482c5002a269c4818905004e26ac0758045014a2692013c089134e24144818027008e159405b4007803e000400380890066003c4d389ad120624144d58563004f19dc1629553004231e2012c2c50ace00941ac802680670004003801f06360744019800f068e1c1c04489a3134e26b44818905045a009405b836f133a1cec2b1848f0f7619dc1629553051e467c91286551136228c8c8814903b5009624787bb058a02cc1c485671dc6009c147802503b100ce0448001058a02cc00f838907423b6410d800f016e269c4d68903120a1eec24785670b6e551c013828f03b200dc012c89b0312028404e80c5244d001ea168089003e00940078007006602da003c007013d00ce10783191062045403040278cee02ccaa9828f18f2467c32880271136464415482a7009647343ec806a804b000433b820f00aa007c1c480250f7600cc01e800f157a252c568894d0dce144c059822d091e131405181030076226c1398027036e01241938133057d00f65ab8a9b04422d2a019c001003e00943dd8677041e01541c48033001e249454889271532144c26280b3045a123c05186e711363cec0db8757004100ce000800f00f2083c18c803d016e001c0e391f5009a15547e28032809b20c411681c7024e19dc02a95b91136229c8c880b30146040c14782050136090413a807f03220cac2b98936807b1eec18c856706b2062401e8a59020e123c913403d8a1621ea012c67700f2083c18c80250276071c00780b712322b2c5648a95156e1ebc0ae4025804a003c84c4025801e2b2a010c0b30cee467ca37828f113617343049191107604ac8d2401f801e0004aa88013149e580c75992a10a460e2400489ad134a26ac05b89a30f6a16d2000c0010042007c0078eb31331007e0a580010042015c11d955100261b64146800d023e1b24a18818306de56dc24b830d01860b3c07d8280803b02140a8808e80030004040801f00ae0dc4041801d285a009400f805706de0d1c066899913064a3414c402580ae007c1b7801d0636052c089854e803f007c010c0010101007eaf0801d819a01c4039400181120e4c669800f003a02dc0108013003e000496586d9001a0a32010c01d0002007c0448f590296016c51280211092531c00f402186be019a00ec0210002007c0a5805b01123d644268801004a0004010803d00ca007c0a5805b00e625f44ad80891eb2213443b87eb044e1ef41c98075003a078c57c8ef12b8e037c233804d18dd00f6000801f12be01ca010c001003e02247ac884d1002004c010896112c62c742698b0f19122bf4246803c8043004c00f835d01123d6442688770fd6089c4be802112ce2c240a28aff091a30b42338c6f232a51cc026c09d01420322010c95f003f000404487bd0726007c010821113060b244df805b17d626ec423801311a62704a6789b9093a32242b58cf11369008604482cd003e01b401080131362022451591f30aaa15ac27b8a22804302243de801f00da004c4d88397109a2004026838b00422c42026c01f00da004c4d8805d01121ef41cb884711a6533c045884b1196213443b838b15ee1234637804d00f214c40a691f2811732246cc814516010176009800101120e4c5148215163a08ac0458afd19120174587408b8f7a0e5c42588cb109a21dc3f5822b091a32846168c6f232a0d04026406d800201b4039cb1501520242036c0cd0182022200ec393058600040448487091a2be4028801c804b0084585401f8002) (ReplayFast.packedGroup 5 0x702008c001001e005ca9180b72786086c383800b009e0044044800f091e006412b8038802f0004a9182f68023007c8df400b8eaa003400581810621002e044800d0a160054027938d002208b424782fd113e23640058017019e0e746478ecd07fe3b2a00bc089001a00fc00580290022005403e806b00323f5432a8fe3077a21541f388b50cb23f5c61c8d5e8023000400789a7007e042c02980b680130004565809729de02da002c009291e226c437889f1116040c120848f00d20eb44a38c6f297224bc011893280030004008918100260e0411e8055271a013c0a58017000a3fe498d817f04b6229200bc0010a620046000801d2aba000400e8079002208647e280348023000402a801700f2096c9c6801100de00ba008c0250eaa003c05b938d003a000402a8015002e01e4208825b0296004495b8049009a241c6e68021114a00ac0d74021802e096c000814b0022015c9c6801d00aa005403e8079081a4adc026804100be1e840248021063e003c2f981a31062141494b95f3027d00969c6800100aa005400b807904b6052c1c0823d1149008600780091eee33b490690512005005e000801d002e05fc02a8134803f18bc84f401d803a09a4000800f003a0c7c29583130a16002402a801f007a00ca00fc01d000201540bb83330296003c18f800d003e0f9c28584870faa0c4c0048015010e02dc01b8137022a069c02e401d8a16003c000805500c2045405b82af1fcd005e03c8001803a09a4000801d002e082c31782d90a3a021200ec017003a00049c680b9004209847c74021817200941009152803b000400b80050416007498d83308003005c02c8021000202e2010c50b002e00841054017805a09a4016804f04b64e3400b80f7005f4c6c81d8f7d1d7e2cc403e86c51c66402c01781c92619005e9c6801700620192021c1131e2900c60168b3100fa1734021832105e64e3400b804f04b600c41038cdf00b6135c7ba8e25009635943f18c7c80632cc403e85cd001e00248018f771e2a33b401881c91bb9010e9c6804f005a096c598804301ee4c6c81d807d0d8a402c383807d02be215445a91d30bda3df2021d38d002e010c032d0071e32135c81940438e0e4e34027802d04b62cc403e85cd0086081c66f805b09ae0192021c02d271a096c00b90031eee01dc78a4017805a010c00b80131811005e021802d012a0ccc1f38487002e0c8428391508087003410340178a1600b400783150a5214bc8be8113002d00b6016804300d60014047825f13be0074033402d801e00240168005053e32049c68fd51fce4c6c01f801d09b201c2016c06d005a1b647f3402d8a16))) (q (ReplayFast.packedGroup 3 0x1400180070f76123c01380510b0a37ca003c00f0012269a002c00f00020c6ca91854a800700040078089002a1ebc005801103020c6c186807d002e08b42478005009e4e34134825b00ae10341e180071356266c4d08675016a31bc6a188750eae000a003c00f0302001c98d95032069001e04487af000e147c0214007801e0224247822d156619d405a81591a850016000800f00220c6c0c080170eaa013c134825b000e146c00240178002003c0448011061a0c6c2424011801e002c2c380010112003c00587af0eaa548c1d193c3016e0dfc1008335002e123c77188a301e2004400d803b0f4e01143798b931d26) (q (ReplayFast.packedGroup 2 0x14001800703020ac402385970685001e00780052a06001a004c00f000a540c004400b801e0014285800900c60224000800f0a16001c0018009091e0ac402380b7291e227c3f98181003208b4006810b02ae0f9c12d8f0d22d63bd2004c0010112003c003830d000a269c56483251509001e0448001001e) (ReplayFast.packedGroup 1 0x300023acc00180012426000c0028007001e0552003c0032aa20002002c0130007000496c80890002003c004848f0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37035 : (runProg 6 (evenMask 217) (s37035,get4 s37035 0) p37035).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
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
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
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
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4283 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4295 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4323 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4367 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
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
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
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
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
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
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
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
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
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
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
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
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h8 h26 h28 h42 h58 h82 h84 h86 h88 h90 h100 h102 h106 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s37035 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3456,(R Z7525 u88 88),(R u1 Z3 1)⟩,⟨(R u79 Z744 79),Z5055,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u100 Z1862 100),Z6044,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u113 Z2635 113),(R Z6736 u28 28),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3704,(R Z7704 u58 58),(R u1 Z201 1)⟩,⟨(R (R Z1070 u81 81) u86 86),(R Z5346 u86 86),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2027,(R Z6168 u58 58),Z2027,Z2027⟩,⟨(R u127 Z2840 127),Z6890,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4051,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1381,Z5494,Z1381,Z1381⟩,⟨Z2236,(R Z6447 u58 58),Z2236,Z2236⟩,⟨(R u127 Z3062 127),Z7071,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z616,(R Z4905 u86 86),Z616,Z616⟩,⟨(R (R Z1552 u86 86) u90 90),Z5829,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨Z2401,Z6604,Z2401,Z2401⟩,⟨(R Z3227 u128 128),(R Z7338 u28 28),(R Z3227 u128 128),(R Z3227 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3538,(R Z7549 u88 88),(R u65 Z32 65)⟩,⟨(R u15 Z761 15),Z5096,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1901 102),Z6075,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u84 Z2686 84),(R (R Z6794 u28 28) u88 88),(R u84 Z2686 84),(R u84 Z2686 84)⟩⟩,⟨⟨(R u8 Z258 8),Z3761,Z7757,(R u8 Z258 8)⟩,⟨(R Z1101 u18 18),(R Z5368 u86 86),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨(R u102 Z2070 102),Z6310,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z2881,Z6936,Z2881,Z2881⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R Z4256 u86 86),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨(R Z1443 u90 90),Z5604,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R Z2267 u36 36),(R Z6482 u28 28),(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3107,(R Z7107 u28 28),Z3107,Z3107⟩⟩,⟨⟨(R u79 Z658 79),(R Z4944 u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1653 u88 88),Z5864,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2491,Z6643,Z2491,Z2491⟩,⟨(R u127 Z3257 127),(R Z7401 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3595,(R Z7596 u58 58),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5145,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1962 102),Z6108,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u113 Z2732 113),(R Z6823 u28 28),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3813,Z7818,(R u79 Z346 79)⟩,⟨(R u8 Z1190 8),(R Z5409 u86 86),(R u8 Z1190 8),(R u8 Z1190 8)⟩,⟨(R Z2133 u106 106),(R Z6364 u88 88),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2946 113),(R Z6971 u28 28),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4303 u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1496,Z5683,Z1496,Z1496⟩,⟨Z2318,Z6534,Z2318,Z2318⟩,⟨(R u127 Z3151 127),(R Z7127 u58 58),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z703,Z4965,Z703,Z703⟩,⟨(R u102 (R u100 Z1751 100) 102),Z5970,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u113 Z2531 113),Z6675,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3317,Z7451,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3645,(R Z7668 u28 28),(R u65 Z130 65)⟩,⟨(R u84 Z1004 84),Z5189,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1978,Z6144,Z1978,Z1978⟩,⟨Z2781,Z6864,Z2781,Z2781⟩⟩,⟨⟨(R u8 Z378 8),Z3866,(R Z7850 u58 58),(R u8 Z378 8)⟩,⟨(R (R Z1283 u81 81) u90 90),Z5446,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2189,(R Z6393 u88 88),Z2189,Z2189⟩,⟨Z3018,(R Z7000 u58 58),Z3018,Z3018⟩⟩,⟨⟨Z594,Z4361,Z594,Z594⟩,⟨Z1514,Z5739,Z1514,Z1514⟩,⟨Z2358,(R Z6567 u58 58),Z2358,Z2358⟩,⟨Z3201,Z7165,Z3201,Z3201⟩⟩,⟨⟨Z722,Z5032,Z722,Z722⟩,⟨(R u100 Z1846 100),Z6004,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u113 Z2575 113),(R Z6711 u58 58),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3375,(R (R Z7508 u28 28) u88 88),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3465,(R Z7529 u88 88),(R u1 Z7 1)⟩,⟨(R u79 Z748 79),(R Z5077 u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u100 Z1866 100),(R Z6054 u28 28),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2652,Z6744,Z2652,Z2652⟩⟩,⟨⟨(R u65 Z221 65),Z3718,(R Z7717 u58 58),(R u65 Z221 65)⟩,⟨(R Z1075 u81 81),(R Z5350 u86 86),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2038,(R Z6248 u28 28),Z2038,Z2038⟩,⟨(R u127 Z2849 127),Z6897,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u26 Z465 26),Z4064,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1392,Z5498,Z1392,Z1392⟩,⟨Z2241,(R Z6454 u28 28),Z2241,Z2241⟩,⟨Z3079,(R Z7084 u88 88),Z3079,Z3079⟩⟩,⟨⟨(R u15 Z621 15),Z4910,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5834,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6620,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3234 63),(R Z7352 u58 58),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3563,(R Z7553 u88 88),(R u1 Z37 1)⟩,⟨(R u15 Z765 15),Z5100,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1923,Z6083,Z1923,Z1923⟩,⟨(R u100 Z2690 100),(R Z6798 u88 88),(R u100 Z2690 100),(R u100 Z2690 100)⟩⟩,⟨⟨(R u102 Z291 102),Z3765,(R Z7762 u58 58),(R u102 Z291 102)⟩,⟨Z1154,(R Z5372 u86 86),Z1154,Z1154⟩,⟨(R u42 Z2087 42),Z6330,(R u42 Z2087 42),(R u42 Z2087 42)⟩,⟨Z2885,(R (R Z6947 u28 28) u88 88),Z2885,Z2885⟩⟩,⟨⟨(R u15 Z513 15),(R Z4269 u86 86),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1468,Z5639,Z1468,Z1468⟩,⟨(R u100 Z2276 100),(R (R Z6491 u28 28) u58 58),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R Z3118 u128 128),(R Z7111 u28 28),(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨Z671,(R Z4949 u86 86),Z671,Z671⟩,⟨(R (R Z1657 u88 88) u128 128),Z5869,(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,⟨(R Z2503 u128 128),Z6648,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨(R u127 Z3261 127),(R (R Z7410 u58 58) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3616,(R Z7631 u58 58),(R u1 Z90 1)⟩,⟨Z917,Z5167,Z917,Z917⟩,⟨(R u102 Z1966 102),(R Z6121 u28 28),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u113 Z2743 113),(R Z6827 u28 28),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u8 Z359 8),Z3828,(R Z7831 u58 58),(R u8 Z359 8)⟩,⟨Z1197,(R Z5413 u86 86),Z1197,Z1197⟩,⟨(R u42 Z2138 42),(R Z6372 u88 88),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u113 Z2955 113),(R Z6978 u28 28),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z562,(R Z4308 u86 86),Z562,Z562⟩,⟨(R u26 Z1501 26),Z5696,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨Z2339,Z6543,Z2339,Z2339⟩,⟨(R u127 Z3162 127),Z7143,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z709,Z4991,Z709,Z709⟩,⟨(R Z1787 u36 36),(R Z5982 u28 28),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z6686 u58 58),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3321,(R Z7491 u88 88),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3665,(R (R Z7677 u28 28) u58 58),(R u8 Z152 8)⟩,⟨(R u84 (R u82 Z1011 82) 84),(R Z5315 u86 86),(R u84 (R u82 Z1011 82) 84),(R u84 (R u82 Z1011 82) 84)⟩,⟨Z2002,Z6151,Z2002,Z2002⟩,⟨(R u102 Z2791 102),(R Z6868 u58 58),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u1 Z414 1),Z3875,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u26 Z1294 26),Z5456,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2210,(R (R Z6400 u58 58) u88 88),Z2210,Z2210⟩,⟨(R u63 Z3025 63),(R Z7021 u58 58),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z603,Z4367,Z603,Z603⟩,⟨(R u26 Z1518 26),Z5745,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u42 Z2367 42),Z6576,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨Z3209,(R Z7171 u58 58),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z728 15),Z5042,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u100 Z1850 100),Z6016,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u49 Z2596 49),Z6716,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3395,(R Z7512 u88 88),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3501,(R (R Z7538 u58 58) u88 88),(R u65 Z20 65)⟩,⟨(R u79 Z752 79),(R Z5084 u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u100 Z1870 100),Z6063,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z6767 u28 28),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩⟩,⟨⟨(R u65 Z232 65),Z3725,(R Z7729 u58 58),(R u65 Z232 65)⟩,⟨Z1084,(R Z5357 u86 86),Z1084,Z1084⟩,⟨(R (R Z2051 u36 36) u38 38),Z6272,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z2859,(R Z6918 u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u42 Z474 42),Z4091,(R u42 Z474 42),(R u42 Z474 42)⟩,⟨Z1427,Z5502,Z1427,Z1427⟩,⟨(R u42 Z2246 42),(R Z6464 u28 28),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R (R Z3095 u28 28) u58 58),(R Z7088 u88 88),(R (R Z3095 u28 28) u58 58),(R (R Z3095 u28 28) u58 58)⟩⟩,⟨⟨(R u15 Z634 15),Z4917,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5854,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6628 u58 58),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3239 63),(R Z7382 u58 58),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3572,(R Z7557 u88 88),(R u1 Z44 1)⟩,⟨(R u79 Z785 79),Z5130,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u102 Z1954 102),Z6091,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2700,(R Z6804 u88 88),Z2700,Z2700⟩⟩,⟨⟨(R u15 (R u8 Z305 8) 15),Z3774,(R Z7767 u58 58),(R u15 (R u8 Z305 8) 15)⟩,⟨Z1174,(R Z5394 u86 86),Z1174,Z1174⟩,⟨Z2099,Z6342,Z2099,Z2099⟩,⟨(R (R Z2910 u88 88) u128 128),(R Z6951 u88 88),(R (R Z2910 u88 88) u128 128),(R (R Z2910 u88 88) u128 128)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4284 u86 86),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1478,Z5650,Z1478,Z1478⟩,⟨(R u100 Z2286 100),Z6507,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R Z3123 u128 128),(R Z7115 u28 28),(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨Z691,Z4954,Z691,Z691⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5883,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2517 49),Z6659,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u63 Z3267 63),(R Z7429 u28 28),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3620,(R Z7641 u28 28),(R u65 Z115 65)⟩,⟨(R u84 Z949 84),Z5178,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u102 Z1970 102),Z6127,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2755,Z6833,Z2755,Z2755⟩⟩,⟨⟨(R u8 Z366 8),Z3832,(R Z7839 u58 58),(R u8 Z366 8)⟩,⟨Z1235,(R Z5417 u86 86),Z1235,Z1235⟩,⟨(R u42 Z2145 42),(R Z6380 u88 88),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z2992,Z6982,Z2992,Z2992⟩⟩,⟨⟨Z580,Z4321,Z580,Z580⟩,⟨(R u26 Z1505 26),Z5703,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨Z2345,Z6552,Z2345,Z2345⟩,⟨(R u127 Z3166 127),Z7155,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z714,Z5004,Z714,Z714⟩,⟨(R u100 Z1797 100),Z5988,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u49 Z2547 49),Z6692,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3328,(R (R Z7500 u58 58) u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z177 84) 100),Z3682,(R (R Z7684 u28 28) u58 58),(R u100 (R u84 Z177 84) 100)⟩,⟨Z1025,(R Z5322 u86 86),Z1025,Z1025⟩,⟨Z2007,Z6158,Z2007,Z2007⟩,⟨Z2806,(R Z6877 u58 58),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z426 1),Z3880,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R (R u26 (R Z1314 u18 18) 26) u28 28) u58 58),Z5461,(R (R (R u26 (R Z1314 u18 18) 26) u28 28) u58 58),(R (R (R u26 (R Z1314 u18 18) 26) u28 28) u58 58)⟩,⟨Z2218,Z6407,Z2218,Z2218⟩,⟨(R u63 Z3037 63),Z7034,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z607,Z4544,Z607,Z607⟩,⟨Z1530,Z5749,Z1530,Z1530⟩,⟨(R u102 Z2382 102),Z6588,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3213,(R (R Z7308 u28 28) u88 88),Z3213,Z3213⟩⟩,⟨⟨(R u15 Z733 15),Z5046,(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R u100 Z1854 100),Z6024,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u49 Z2610 49),Z6721,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3433,(R Z7516 u88 88),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3521,(R (R Z7545 u58 58) u88 88),(R u65 Z25 65)⟩,⟨(R u79 Z757 79),Z5089,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1894 u38 38),Z6068,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u84 Z2682 84),(R Z6781 u28 28),(R u84 Z2682 84),(R u84 Z2682 84)⟩⟩,⟨⟨Z244,Z3756,Z7733,Z244⟩,⟨Z1091,(R Z5361 u86 86),Z1091,Z1091⟩,⟨(R u100 Z2062 100),(R Z6290 u58 58),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z2872,(R Z6931 u58 58),Z2872,Z2872⟩⟩,⟨⟨Z496,(R Z4128 u86 86),Z496,Z496⟩,⟨(R u84 Z1437 84),Z5506,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u42 Z2254 42),(R Z6475 u28 28),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨Z3100,(R Z7092 u88 88),Z3100,Z3100⟩⟩,⟨⟨(R u79 Z647 79),(R Z4937 u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1629 u28 28),Z5858,(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨Z2476,Z6636,Z2476,Z2476⟩,⟨(R u127 Z3253 127),(R Z7394 u58 58),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3579,(R Z7564 u88 88),(R u65 Z65 65)⟩,⟨(R u79 Z791 79),Z5137,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u102 Z1958 102),Z6096,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u49 Z2717 49),(R Z6819 u28 28),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3799,(R Z7793 u58 58),(R u79 Z340 79)⟩,⟨(R Z1180 u88 88),(R Z5405 u86 86),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2122,(R (R Z6356 u28 28) u88 88),Z2122,Z2122⟩,⟨(R u49 Z2930 49),(R Z6955 u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4297 u86 86),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1491,Z5659,Z1491,Z1491⟩,⟨Z2295,Z6522,Z2295,Z2295⟩,⟨(R u63 Z3127 63),Z7121,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z695,Z4961,Z695,Z695⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5955,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2526 113),Z6668,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3271 63),Z7434,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3639,(R (R Z7651 u28 28) u58 58),(R u65 Z126 65)⟩,⟨(R Z969 u81 81),Z5185,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u102 Z1974 102),Z6136,(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R Z2774 u38 38),(R Z6838 u58 58),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u8 Z372 8),Z3860,Z7844,(R u8 Z372 8)⟩,⟨Z1254,Z5440,Z1254,Z1254⟩,⟨(R u42 Z2154 42),(R Z6388 u88 88),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R (R Z3014 u90 90) u106 106),Z6990,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R Z589 u28 28),Z4328,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1510,Z5727,Z1510,Z1510⟩,⟨Z2351,Z6562,Z2351,Z2351⟩,⟨Z3197,Z7161,Z3197,Z3197⟩⟩,⟨⟨Z718,Z5010,Z718,Z718⟩,⟨Z1808,Z5996,Z1808,Z1808⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6702,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3357,(R (R Z7504 u28 28) u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z3688,Z7689,(R u100 (R u84 Z187 84) 100)⟩,⟨Z1048,(R Z5326 u86 86),Z1048,Z1048⟩,⟨Z2019,Z6164,Z2019,Z2019⟩,⟨(R u63 Z2821 63),(R Z6883 u58 58),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u65 Z441 65),Z3884,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1364 u28 28),Z5484,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2225,Z6430,Z2225,Z2225⟩,⟨(R u127 Z3051 127),Z7057,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z612,Z4680,Z612,Z612⟩,⟨(R (R Z1548 u86 86) u90 90),Z5824,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u102 Z2389 102),(R Z6599 u58 58),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3223,(R Z7316 u88 88),Z3223,Z3223⟩⟩,⟨⟨(R u15 Z739 15),Z5051,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u100 Z1858 100),Z6032,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u113 Z2624 113),Z6728,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3445,(R (R Z7521 u58 58) u88 88),Z3445,Z3445⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3458,(R Z7526 u88 88),(R u1 Z4 1)⟩,⟨(R u79 Z745 79),(R Z5073 u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u100 Z1863 100),(R Z6046 u88 88),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u113 Z2636 113),Z6737,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3708,Z7714,(R u1 Z211 1)⟩,⟨(R (R Z1071 u81 81) u86 86),(R Z5347 u86 86),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2028,(R Z6238 u88 88),Z2028,Z2028⟩,⟨(R u127 Z2841 127),Z6891,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4057 u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1382,Z5495,Z1382,Z1382⟩,⟨Z2237,(R Z6448 u58 58),Z2237,Z2237⟩,⟨(R u127 Z3063 127),Z7072,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z617,Z4906,Z617,Z617⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5831,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6608,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3229 u128 128),(R Z7340 u28 28),(R Z3229 u128 128),(R Z3229 u128 128)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3542,(R Z7550 u88 88),(R (R u65 Z34 65) u81 81)⟩,⟨(R u15 Z762 15),Z5097,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1905 102),Z6079,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u100 Z2687 100),(R Z6795 u88 88),(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨(R u8 Z261 8),Z3762,(R Z7758 u58 58),(R u8 Z261 8)⟩,⟨Z1129,(R Z5369 u86 86),Z1129,Z1129⟩,⟨(R u100 Z2073 100),Z6312,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2882,Z6943,Z2882,Z2882⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4264 u86 86),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1447,Z5605,Z1447,Z1447⟩,⟨(R u100 Z2273 100),(R Z6484 u28 28),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3111,(R Z7108 u28 28),Z3111,Z3111⟩⟩,⟨⟨(R u79 Z659 79),(R Z4946 u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1654 u88 88) u128 128),Z5865,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨Z2493,Z6644,Z2493,Z2493⟩,⟨(R u127 Z3258 127),(R Z7406 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3613,(R Z7617 u58 58),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5146,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1963 102),Z6112,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u113 Z2733 113),(R Z6824 u28 28),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R Z349 u72 72),Z3816,(R Z7822 u58 58),(R Z349 u72 72)⟩,⟨Z1191,(R Z5410 u86 86),Z1191,Z1191⟩,⟨(R Z2134 u106 106),(R Z6366 u88 88),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2947 113),(R Z6972 u28 28),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4304 u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1497,Z5684,Z1497,Z1497⟩,⟨Z2319,Z6536,Z2319,Z2319⟩,⟨(R u127 Z3152 127),Z7132,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z704,Z4980,Z704,Z704⟩,⟨Z1765,(R Z5974 u88 88),Z1765,Z1765⟩,⟨(R u113 Z2532 113),Z6680,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3318,Z7486,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z139,Z3649,(R Z7670 u28 28),Z139⟩,⟨(R u84 Z1005 84),Z5190,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1989,Z6147,Z1989,Z1989⟩,⟨(R u102 Z2782 102),Z6865,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u8 Z379 8),Z3868,(R Z7851 u58 58),(R u8 Z379 8)⟩,⟨(R (R Z1285 u81 81) u90 90),Z5450,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2191,(R Z6394 u88 88),Z2191,Z2191⟩,⟨(R u63 Z3019 63),Z7017,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z595,Z4363,Z595,Z595⟩,⟨Z1515,Z5740,Z1515,Z1515⟩,⟨(R u42 Z2360 42),(R Z6568 u58 58),(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R Z3202 u58 58),(R Z7166 u58 58),(R Z3202 u58 58),(R Z3202 u58 58)⟩⟩,⟨⟨Z723,Z5033,Z723,Z723⟩,⟨(R u100 Z1847 100),Z6008,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z6712 u58 58),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3378,(R (R Z7509 u28 28) u88 88),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3467,(R (R Z7530 u58 58) u88 88),(R u1 Z8 1)⟩,⟨(R u79 Z749 79),(R Z5080 u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u100 Z1867 100),Z6058,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2658,Z6746,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z225 65),Z3719,(R Z7722 u58 58),(R u65 Z225 65)⟩,⟨Z1078,(R Z5351 u86 86),Z1078,Z1078⟩,⟨(R u8 Z2039 8),Z6250,(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨(R u127 Z2850 127),Z6898,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u26 Z471 26),Z4077,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1393,Z5499,Z1393,Z1393⟩,⟨Z2242,(R Z6456 u28 28),Z2242,Z2242⟩,⟨(R Z3092 u58 58),(R Z7085 u88 88),(R Z3092 u58 58),(R Z3092 u58 58)⟩⟩,⟨⟨(R u15 Z622 15),Z4913,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5835,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6622,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3235 63),(R Z7361 u58 58),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3564,(R Z7554 u88 88),(R u1 Z39 1)⟩,⟨(R u15 (R u8 Z766 8) 15),Z5101,(R u15 (R u8 Z766 8) 15),(R u15 (R u8 Z766 8) 15)⟩,⟨(R u102 Z1951 102),Z6087,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u84 Z2691 84),(R Z6801 u88 88),(R u84 Z2691 84),(R u84 Z2691 84)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z3767,Z7763,(R (R Z294 u72 72) u86 86)⟩,⟨Z1167,(R Z5391 u86 86),Z1167,Z1167⟩,⟨(R u42 Z2089 42),Z6336,(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨Z2888,(R Z6948 u88 88),Z2888,Z2888⟩⟩,⟨⟨(R u15 Z517 15),(R Z4271 u86 86),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1469,Z5640,Z1469,Z1469⟩,⟨(R u100 Z2277 100),(R (R Z6492 u28 28) u58 58),(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R Z3119 u128 128),(R Z7112 u28 28),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z688,(R Z4950 u86 86),Z688,Z688⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5870,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2504 u128 128),(R Z6651 u58 58),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨(R (R u127 Z3263 127) u128 128),(R Z7423 u28 28),(R (R u127 Z3263 127) u128 128),(R (R u127 Z3263 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3617,(R Z7632 u58 58),(R u1 Z91 1)⟩,⟨(R Z940 u20 20),Z5168,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u102 Z1967 102),(R Z6122 u28 28),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u113 Z2744 113),(R (R Z6828 u28 28) u58 58),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u8 Z360 8),Z3829,(R Z7832 u58 58),(R u8 Z360 8)⟩,⟨(R u8 Z1198 8),(R Z5414 u86 86),(R u8 Z1198 8),(R u8 Z1198 8)⟩,⟨(R u42 Z2140 42),(R Z6374 u88 88),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u113 Z2956 113),(R Z6979 u28 28),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z565,(R Z4309 u86 86),Z565,Z565⟩,⟨Z1502,Z5697,Z1502,Z1502⟩,⟨Z2342,Z6544,Z2342,Z2342⟩,⟨(R u127 Z3163 127),Z7145,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z710,Z4994,Z710,Z710⟩,⟨(R Z1788 u36 36),(R Z5984 u28 28),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2541,(R Z6687 u58 58),Z2541,Z2541⟩,⟨Z3325,(R Z7496 u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3668,(R Z7679 u28 28),(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 (R u82 Z1012 82) 84),(R Z5316 u86 86),(R u84 (R u82 Z1012 82) 84),(R u84 (R u82 Z1012 82) 84)⟩,⟨Z2003,Z6152,Z2003,Z2003⟩,⟨(R u102 Z2793 102),(R Z6873 u58 58),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u1 Z415 1),Z3876,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R (R u26 (R Z1310 u18 18) 26) u28 28) u58 58),Z5458,(R (R (R u26 (R Z1310 u18 18) 26) u28 28) u58 58),(R (R (R u26 (R Z1310 u18 18) 26) u28 28) u58 58)⟩,⟨Z2212,(R Z6402 u28 28),Z2212,Z2212⟩,⟨(R u63 Z3030 63),(R Z7026 u58 58),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z604,Z4460,Z604,Z604⟩,⟨(R u26 Z1519 26),Z5746,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u102 Z2376 102),Z6580,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3210,(R Z7172 u58 58),Z3210,Z3210⟩⟩,⟨⟨(R u15 Z730 15),Z5043,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u100 Z1851 100),Z6018,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u49 Z2597 49),(R Z6717 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3397,(R Z7513 u88 88),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3505,(R Z7539 u88 88),(R u65 Z21 65)⟩,⟨(R u79 Z753 79),(R Z5085 u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1871,Z6064,Z1871,Z1871⟩,⟨Z2678,Z6768,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z233 65),Z3733,Z7730,(R u65 Z233 65)⟩,⟨Z1085,(R Z5358 u86 86),Z1085,Z1085⟩,⟨(R u102 (R u100 Z2057 100) 102),Z6276,(R u102 (R u100 Z2057 100) 102),(R u102 (R u100 Z2057 100) 102)⟩,⟨Z2860,Z6921,Z2860,Z2860⟩⟩,⟨⟨(R u42 (R u26 Z475 26) 42),Z4112,(R u42 (R u26 Z475 26) 42),(R u42 (R u26 Z475 26) 42)⟩,⟨(R u84 Z1428 84),Z5503,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2248,(R Z6468 u28 28),Z2248,Z2248⟩,⟨(R Z3096 u28 28),(R Z7089 u88 88),(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩,⟨⟨Z643,Z4918,Z643,Z643⟩,⟨Z1606,Z5855,Z1606,Z1606⟩,⟨Z2454,Z6631,Z2454,Z2454⟩,⟨(R u63 Z3241 63),(R Z7387 u58 58),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3574,(R Z7558 u88 88),(R u65 Z62 65)⟩,⟨(R u79 Z787 79),Z5134,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1955 102),Z6092,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u49 Z2705 49),(R (R Z6805 u58 58) u88 88),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u15 (R u8 Z308 8) 15),Z3793,(R Z7768 u58 58),(R u15 (R u8 Z308 8) 15)⟩,⟨(R Z1176 u88 88),(R Z5395 u86 86),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2102,(R Z6348 u58 58),Z2102,Z2102⟩,⟨(R (R Z2911 u88 88) u128 128),(R Z6952 u88 88),(R (R Z2911 u88 88) u128 128),(R (R Z2911 u88 88) u128 128)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4291 u86 86),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1480,Z5651,Z1480,Z1480⟩,⟨Z2287,Z6512,Z2287,Z2287⟩,⟨Z3124,(R Z7116 u28 28),Z3124,Z3124⟩⟩,⟨⟨Z692,Z4955,Z692,Z692⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5911,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2522 49),Z6660,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u63 Z3268 63),(R Z7430 u28 28),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3632,(R (R Z7642 u28 28) u58 58),(R u65 Z116 65)⟩,⟨(R u84 Z950 84),Z5179,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u102 Z1971 102),Z6131,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨Z2757,Z6834,Z2757,Z2757⟩⟩,⟨⟨(R u8 Z369 8),Z3854,(R Z7841 u58 58),(R u8 Z369 8)⟩,⟨(R u26 Z1236 26),Z5432,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u42 Z2147 42),(R Z6382 u88 88),(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨Z3002,Z6985,Z3002,Z3002⟩⟩,⟨⟨(R Z586 u28 28),Z4323,(R Z586 u28 28),(R Z586 u28 28)⟩,⟨(R u26 Z1506 26),Z5704,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2347,Z6556,Z2347,Z2347⟩,⟨Z3175,Z7156,Z3175,Z3175⟩⟩,⟨⟨Z715,Z5006,Z715,Z715⟩,⟨(R u100 Z1798 100),Z5990,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2568 113),Z6695,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3351,(R (R Z7501 u28 28) u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3683,(R Z7685 u28 28),(R u84 Z181 84)⟩,⟨Z1037,(R Z5323 u86 86),Z1037,Z1037⟩,⟨Z2009,Z6159,Z2009,Z2009⟩,⟨(R u63 Z2811 63),(R Z6880 u58 58),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z434 65),Z3881,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1341,Z5462,Z1341,Z1341⟩,⟨Z2219,Z6410,Z2219,Z2219⟩,⟨(R u127 Z3045 127),(R Z7035 u58 58),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z608,Z4636,Z608,Z608⟩,⟨Z1536,Z5750,Z1536,Z1536⟩,⟨(R u102 Z2383 102),Z6592,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3220,(R Z7309 u88 88),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z734 15),Z5047,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u100 Z1855 100),(R Z6027 u58 58),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u113 Z2621 113),Z6724,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3434,(R Z7517 u88 88),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3524,(R Z7546 u88 88),(R u65 Z27 65)⟩,⟨Z758,Z5090,Z758,Z758⟩,⟨(R Z1896 u38 38),Z6070,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u100 (R u84 Z2683 84) 100),Z6782,(R u100 (R u84 Z2683 84) 100),(R u100 (R u84 Z2683 84) 100)⟩⟩,⟨⟨Z247,Z3758,Z7751,Z247⟩,⟨Z1092,(R Z5362 u86 86),Z1092,Z1092⟩,⟨Z2064,(R Z6292 u58 58),Z2064,Z2064⟩,⟨Z2874,(R Z6932 u88 88),Z2874,Z2874⟩⟩,⟨⟨(R Z506 u90 90),Z4129,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R u84 Z1438 84),Z5507,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u42 Z2255 42),(R Z6476 u28 28),(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨Z3101,(R Z7093 u88 88),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z648 79),(R Z4939 u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1630,Z5859,Z1630,Z1630⟩,⟨Z2477,Z6639,Z2477,Z2477⟩,⟨(R u127 Z3254 127),(R Z7397 u58 58),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3589,(R (R Z7565 u58 58) u88 88),(R u65 Z66 65)⟩,⟨(R u79 Z794 79),Z5140,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u102 Z1959 102),(R Z6099 u58 58),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u49 Z2719 49),(R Z6820 u28 28),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3800,(R Z7796 u58 58),(R u79 Z341 79)⟩,⟨Z1184,(R Z5406 u86 86),Z1184,Z1184⟩,⟨Z2125,(R Z6358 u88 88),Z2125,Z2125⟩,⟨(R u49 Z2932 49),(R Z6956 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4299 u86 86),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1492,Z5660,Z1492,Z1492⟩,⟨Z2300,Z6527,Z2300,Z2300⟩,⟨(R u63 Z3128 63),Z7123,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z696,Z4962,Z696,Z696⟩,⟨Z1712,Z5959,Z1712,Z1712⟩,⟨(R u113 Z2527 113),(R Z6670 u58 58),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3272 63),Z7441,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3641,(R Z7655 u28 28),(R u65 Z127 65)⟩,⟨(R u84 (R u82 Z998 82) 84),Z5186,(R u84 (R u82 Z998 82) 84),(R u84 (R u82 Z998 82) 84)⟩,⟨(R u102 Z1975 102),Z6139,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2775,Z6841,Z2775,Z2775⟩⟩,⟨⟨(R u8 Z375 8),Z3861,(R Z7845 u58 58),(R u8 Z375 8)⟩,⟨Z1274,Z5441,Z1274,Z1274⟩,⟨(R (R u42 Z2157 42) u58 58),(R Z6390 u88 88),(R (R u42 Z2157 42) u58 58),(R (R u42 Z2157 42) u58 58)⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z6991 u58 58),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R Z590 u28 28),Z4353,(R Z590 u28 28),(R Z590 u28 28)⟩,⟨(R u26 Z1511 26),Z5728,(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨Z2352,Z6563,Z2352,Z2352⟩,⟨(R Z3198 u58 58),(R Z7162 u58 58),(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨Z719,Z5011,Z719,Z719⟩,⟨Z1809,Z5998,Z1809,Z1809⟩,⟨(R u113 Z2572 113),Z6704,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3359,(R (R Z7505 u28 28) u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z194,Z3689,Z7694,Z194⟩,⟨Z1049,(R Z5340 u86 86),Z1049,Z1049⟩,⟨Z2022,(R Z6165 u58 58),Z2022,Z2022⟩,⟨(R u63 Z2826 63),Z6885,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z446 65),Z3885,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1366 u28 28),Z5485,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2229,Z6438,Z2229,Z2229⟩,⟨(R u127 Z3056 127),Z7066,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z613,Z4681,Z613,Z613⟩,⟨(R Z1549 u90 90),Z5825,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨Z2390,(R Z6600 u58 58),Z2390,Z2390⟩,⟨(R Z3224 u128 128),(R Z7318 u88 88),(R Z3224 u128 128),(R Z3224 u128 128)⟩⟩,⟨⟨(R u15 Z741 15),Z5052,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u100 Z1859 100),Z6038,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u113 Z2632 113),Z6729,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3451,(R Z7522 u88 88),Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3460,(R Z7527 u88 88),(R u1 Z5 1)⟩,⟨(R u79 Z746 79),(R Z5075 u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u100 Z1864 100),(R Z6047 u88 88),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2645,Z6741,Z2645,Z2645⟩⟩,⟨⟨(R u1 Z212 1),Z3710,Z7715,(R u1 Z212 1)⟩,⟨(R (R Z1072 u81 81) u86 86),(R Z5348 u86 86),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2029,Z6242,Z2029,Z2029⟩,⟨(R u127 Z2846 127),Z6892,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z455,(R Z4059 u86 86),Z455,Z455⟩,⟨Z1388,Z5496,Z1388,Z1388⟩,⟨Z2238,(R Z6450 u28 28),Z2238,Z2238⟩,⟨Z3068,Z7079,Z3068,Z3068⟩⟩,⟨⟨Z618,Z4908,Z618,Z618⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5832,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6612,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3232 63),(R (R Z7342 u28 28) u58 58),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨Z35,Z3543,(R (R Z7551 u58 58) u88 88),Z35⟩,⟨(R u15 (R u8 Z763 8) 15),Z5098,(R u15 (R u8 Z763 8) 15),(R u15 (R u8 Z763 8) 15)⟩,⟨(R u102 Z1906 102),Z6080,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u84 Z2688 84),(R Z6796 u88 88),(R u84 Z2688 84),(R u84 Z2688 84)⟩⟩,⟨⟨(R Z272 u38 38),Z3763,Z7760,(R Z272 u38 38)⟩,⟨Z1130,(R Z5370 u86 86),Z1130,Z1130⟩,⟨Z2083,Z6323,Z2083,Z2083⟩,⟨Z2883,Z6944,Z2883,Z2883⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R Z4265 u86 86),(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨Z1466,Z5628,Z1466,Z1466⟩,⟨Z2274,(R Z6486 u28 28),Z2274,Z2274⟩,⟨Z3112,(R Z7109 u28 28),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z660 79),(R Z4947 u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1655 u128 128),Z5866,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R Z2501 u128 128),Z6646,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨(R u127 Z3259 127),(R Z7407 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3614,(R Z7622 u58 58),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u84 (R u82 Z906 82) 84),Z5147,(R u84 (R u82 Z906 82) 84),(R u84 (R u82 Z906 82) 84)⟩,⟨(R u102 Z1964 102),(R Z6116 u88 88),(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R u113 Z2738 113),(R Z6825 u28 28),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u8 Z354 8),Z3817,(R Z7826 u58 58),(R u8 Z354 8)⟩,⟨(R u8 Z1192 8),(R Z5411 u86 86),(R u8 Z1192 8),(R u8 Z1192 8)⟩,⟨Z2135,(R Z6368 u88 88),Z2135,Z2135⟩,⟨(R u113 Z2952 113),(R Z6975 u28 28),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4305 u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1499,Z5685,Z1499,Z1499⟩,⟨Z2326,Z6538,Z2326,Z2326⟩,⟨(R u127 Z3153 127),Z7135,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z705,Z4988,Z705,Z705⟩,⟨Z1783,(R Z5976 u88 88),Z1783,Z1783⟩,⟨(R u113 Z2534 113),Z6682,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3319,(R (R Z7489 u28 28) u88 88),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z141,Z3661,(R Z7671 u28 28),Z141⟩,⟨(R u84 Z1006 84),Z5191,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1990,Z6148,Z1990,Z1990⟩,⟨(R u102 Z2787 102),Z6866,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u1 Z408 1),Z3873,(R Z7852 u58 58),(R u1 Z408 1)⟩,⟨(R (R Z1286 u81 81) u90 90),Z5451,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2203,(R (R Z6398 u58 58) u88 88),Z2203,Z2203⟩,⟨(R u63 Z3023 63),Z7018,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z601,Z4364,Z601,Z601⟩,⟨Z1516,Z5743,Z1516,Z1516⟩,⟨(R u42 Z2361 42),Z6574,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R Z3203 u58 58),(R Z7169 u58 58),(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨(R u15 Z726 15),Z5034,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u100 Z1848 100),Z6010,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6713,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3380,(R (R Z7510 u28 28) u88 88),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3498,(R Z7531 u88 88),(R u1 Z18 1)⟩,⟨(R u79 Z750 79),(R Z5082 u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u100 Z1868 100),Z6059,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R Z2668 u36 36),(R Z6747 u58 58),(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u65 Z226 65),Z3722,(R Z7726 u58 58),(R u65 Z226 65)⟩,⟨Z1079,(R Z5352 u86 86),Z1079,Z1079⟩,⟨(R u8 Z2040 8),Z6256,(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨(R u127 Z2852 127),(R Z6900 u58 58),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u42 Z472 42),Z4079,(R u42 Z472 42),(R u42 Z472 42)⟩,⟨(R u84 Z1425 84),Z5500,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u42 Z2243 42),(R Z6458 u28 28),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R (R Z3093 u28 28) u58 58),(R Z7086 u88 88),(R (R Z3093 u28 28) u58 58),(R (R Z3093 u28 28) u58 58)⟩⟩,⟨⟨(R u15 Z630 15),Z4915,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5836,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6624,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3237 63),Z7365,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3566,(R Z7555 u88 88),(R u1 Z40 1)⟩,⟨(R u15 (R u8 Z767 8) 15),Z5124,(R u15 (R u8 Z767 8) 15),(R u15 (R u8 Z767 8) 15)⟩,⟨(R u102 Z1952 102),Z6088,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u100 (R u84 Z2692 84) 100),(R Z6802 u88 88),(R u100 (R u84 Z2692 84) 100),(R u100 (R u84 Z2692 84) 100)⟩⟩,⟨⟨Z300,Z3769,Z7764,Z300⟩,⟨Z1168,(R Z5392 u86 86),Z1168,Z1168⟩,⟨(R u42 Z2090 42),Z6338,(R u42 Z2090 42),(R u42 Z2090 42)⟩,⟨(R Z2906 u128 128),(R Z6949 u88 88),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4272 u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1470,Z5647,Z1470,Z1470⟩,⟨Z2278,Z6494,Z2278,Z2278⟩,⟨(R Z3120 u128 128),(R Z7113 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z689,(R Z4951 u86 86),Z689,Z689⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5872,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2505 u128 128),(R Z6652 u58 58),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨(R u63 Z3265 63),(R Z7424 u28 28),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3618,(R Z7633 u28 28),(R u1 Z92 1)⟩,⟨(R Z941 u20 20),Z5169,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u102 Z1968 102),(R Z6123 u28 28),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u113 Z2745 113),Z6829,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u8 Z364 8),Z3830,Z7835,(R u8 Z364 8)⟩,⟨(R u8 Z1202 8),(R Z5415 u86 86),(R u8 Z1202 8),(R u8 Z1202 8)⟩,⟨(R u42 Z2141 42),(R Z6376 u88 88),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u113 Z2958 113),(R Z6980 u28 28),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z567,(R Z4311 u86 86),Z567,Z567⟩,⟨Z1503,Z5700,Z1503,Z1503⟩,⟨Z2343,Z6548,Z2343,Z2343⟩,⟨(R u127 Z3164 127),Z7153,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z711,Z4999,Z711,Z711⟩,⟨(R Z1789 u36 36),Z5986,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2542 49),(R Z6688 u58 58),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3326,(R Z7498 u88 88),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3670,(R Z7680 u28 28),(R u84 Z175 84)⟩,⟨(R (R u84 Z1021 84) u88 88),(R Z5319 u86 86),(R (R u84 Z1021 84) u88 88),(R (R u84 Z1021 84) u88 88)⟩,⟨Z2004,Z6155,Z2004,Z2004⟩,⟨(R u102 Z2796 102),Z6875,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u1 Z420 1),Z3878,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R (R (R u26 Z1311 26) u28 28) u58 58),Z5459,(R (R (R u26 Z1311 26) u28 28) u58 58),(R (R (R u26 Z1311 26) u28 28) u58 58)⟩,⟨Z2214,(R Z6404 u28 28),Z2214,Z2214⟩,⟨(R u63 Z3031 63),(R Z7030 u58 58),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z605,Z4505,Z605,Z605⟩,⟨Z1520,Z5747,Z1520,Z1520⟩,⟨Z2377,Z6584,Z2377,Z2377⟩,⟨Z3211,Z7296,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z731 15),Z5044,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u100 Z1852 100),Z6020,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u49 Z2598 49),(R Z6719 u28 28),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3399,(R Z7514 u88 88),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3506,(R Z7542 u88 88),(R u65 Z23 65)⟩,⟨(R u79 Z754 79),(R Z5086 u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1892 u38 38),Z6066,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u84 Z2680 84),Z6777,(R u84 Z2680 84),(R u84 Z2680 84)⟩⟩,⟨⟨(R u65 Z237 65),Z3735,(R Z7731 u58 58),(R u65 Z237 65)⟩,⟨Z1086,(R Z5359 u86 86),Z1086,Z1086⟩,⟨(R u102 Z2058 102),Z6280,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨Z2870,Z6925,Z2870,Z2870⟩⟩,⟨⟨(R u42 (R u26 Z478 26) 42),(R Z4125 u86 86),(R u42 (R u26 Z478 26) 42),(R u42 (R u26 Z478 26) 42)⟩,⟨(R u84 Z1429 84),Z5504,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2249,(R Z6472 u28 28),Z2249,Z2249⟩,⟨(R (R Z3097 u28 28) u58 58),(R Z7090 u88 88),(R (R Z3097 u28 28) u58 58),(R (R Z3097 u28 28) u58 58)⟩⟩,⟨⟨(R u79 Z645 79),Z4919,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1627 u28 28),Z5856,(R Z1627 u28 28),(R Z1627 u28 28)⟩,⟨Z2465,Z6632,Z2465,Z2465⟩,⟨(R u63 Z3242 63),Z7389,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3575,(R (R Z7560 u58 58) u88 88),(R u65 Z63 65)⟩,⟨(R u79 Z788 79),Z5135,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u102 Z1956 102),Z6094,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u49 Z2706 49),(R Z6817 u58 58),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u15 (R u8 Z309 8) 15),Z3794,(R Z7781 u58 58),(R u15 (R u8 Z309 8) 15)⟩,⟨(R Z1177 u88 88),(R Z5396 u86 86),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2109,(R Z6352 u88 88),Z2109,Z2109⟩,⟨Z2912,(R Z6953 u88 88),Z2912,Z2912⟩⟩,⟨⟨(R u15 Z531 15),(R Z4292 u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1481,Z5655,Z1481,Z1481⟩,⟨(R u100 Z2288 100),Z6514,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨(R u63 Z3125 63),(R (R Z7117 u28 28) u58 58),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z693,Z4958,Z693,Z693⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5942,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2524 49),Z6664,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3269 63),(R Z7432 u28 28),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3633,(R Z7645 u28 28),(R u65 Z117 65)⟩,⟨(R u84 Z951 84),Z5180,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u102 Z1972 102),Z6132,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z2764,Z6836,Z2764,Z2764⟩⟩,⟨⟨(R u8 Z370 8),Z3858,(R Z7842 u58 58),(R u8 Z370 8)⟩,⟨Z1247,Z5438,Z1247,Z1247⟩,⟨(R u42 Z2149 42),(R Z6384 u88 88),(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R Z3012 u106 106),Z6988,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z587,Z4325,Z587,Z587⟩,⟨(R u26 Z1507 26),Z5705,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2348,Z6558,Z2348,Z2348⟩,⟨Z3177,(R Z7157 u58 58),Z3177,Z3177⟩⟩,⟨⟨Z716,Z5008,Z716,Z716⟩,⟨(R u100 Z1799 100),Z5992,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2569 113),(R Z6699 u58 58),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3352,(R (R Z7502 u28 28) u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3684,(R (R Z7686 u28 28) u58 58),(R u100 Z182 100)⟩,⟨Z1038,(R Z5324 u86 86),Z1038,Z1038⟩,⟨Z2015,Z6160,Z2015,Z2015⟩,⟨(R u63 Z2814 63),Z6881,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z437 65),Z3882,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1362 u28 28),Z5463,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2223,Z6412,Z2223,Z2223⟩,⟨(R u127 Z3049 127),(R Z7054 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z610,Z4637,Z610,Z610⟩,⟨Z1542,Z5751,Z1542,Z1542⟩,⟨Z2384,Z6594,Z2384,Z2384⟩,⟨Z3221,(R Z7310 u88 88),Z3221,Z3221⟩⟩,⟨⟨(R u15 Z735 15),Z5048,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u100 Z1856 100),(R Z6028 u58 58),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u113 Z2622 113),Z6726,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3437,(R Z7519 u88 88),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3528,(R Z7547 u88 88),(R u65 Z28 65)⟩,⟨(R u15 Z759 15),Z5091,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u102 Z1899 102),Z6071,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2684,Z6791,Z2684,Z2684⟩⟩,⟨⟨(R u8 Z249 8),Z3759,Z7752,(R u8 Z249 8)⟩,⟨Z1096,(R Z5365 u86 86),Z1096,Z1096⟩,⟨(R u102 (R u100 Z2067 100) 102),(R Z6294 u88 88),(R u102 (R u100 Z2067 100) 102),(R u102 (R u100 Z2067 100) 102)⟩,⟨Z2875,(R Z6934 u28 28),Z2875,Z2875⟩⟩,⟨⟨(R Z507 u106 106),(R Z4253 u86 86),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1439,Z5508,Z1439,Z1439⟩,⟨(R u42 Z2258 42),(R Z6479 u28 28),(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨Z3105,(R (R Z7094 u58 58) u88 88),Z3105,Z3105⟩⟩,⟨⟨(R u79 Z656 79),(R Z4940 u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1631 u28 28),Z5860,(R Z1631 u28 28),(R Z1631 u28 28)⟩,⟨Z2478,Z6640,Z2478,Z2478⟩,⟨(R u127 Z3255 127),(R (R Z7399 u28 28) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3591,(R (R Z7566 u58 58) u88 88),(R u82 (R u65 Z67 65) 82)⟩,⟨(R Z810 u72 72),Z5143,(R Z810 u72 72),(R Z810 u72 72)⟩,⟨(R u102 Z1960 102),(R Z6100 u58 58),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u113 Z2727 113),(R Z6821 u28 28),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3810,(R Z7802 u58 58),(R u79 Z343 79)⟩,⟨(R u8 Z1185 8),(R Z5407 u86 86),(R u8 Z1185 8),(R u8 Z1185 8)⟩,⟨(R Z2130 u106 106),(R Z6361 u88 88),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2940 113),(R Z6957 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4300 u86 86),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1494,Z5661,Z1494,Z1494⟩,⟨Z2315,Z6528,Z2315,Z2315⟩,⟨(R u63 Z3137 63),Z7125,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z697,Z4963,Z697,Z697⟩,⟨(R (R Z1735 u36 36) u38 38),Z5960,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2528 113),(R Z6671 u58 58),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3273 63),Z7442,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3642,(R (R Z7659 u28 28) u58 58),(R u65 Z128 65)⟩,⟨(R u84 (R u82 Z999 82) 84),Z5187,(R u84 (R u82 Z999 82) 84),(R u84 (R u82 Z999 82) 84)⟩,⟨(R u102 Z1976 102),Z6140,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R Z2776 u38 38),Z6846,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u8 Z376 8),Z3863,(R Z7847 u58 58),(R u8 Z376 8)⟩,⟨Z1280,Z5442,Z1280,Z1280⟩,⟨(R (R u42 Z2159 42) u58 58),(R Z6391 u88 88),(R (R u42 Z2159 42) u58 58),(R (R u42 Z2159 42) u58 58)⟩,⟨(R (R Z3016 u90 90) u106 106),Z6994,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R Z591 u28 28),Z4355,(R Z591 u28 28),(R Z591 u28 28)⟩,⟨(R u26 Z1512 26),Z5729,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u42 Z2354 42),Z6564,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R Z3199 u58 58),Z7163,(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨Z720,Z5030,Z720,Z720⟩,⟨Z1817,Z6000,Z1817,Z1817⟩,⟨(R u113 Z2573 113),(R Z6707 u58 58),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3372,(R (R Z7506 u28 28) u88 88),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3690,Z7695,(R u1 Z199 1)⟩,⟨Z1063,(R Z5341 u86 86),Z1063,Z1063⟩,⟨Z2024,(R Z6166 u58 58),Z2024,Z2024⟩,⟨(R u127 Z2834 127),(R Z6887 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z447 65),Z3886,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1371,Z5486,Z1371,Z1371⟩,⟨Z2230,Z6439,Z2230,Z2230⟩,⟨(R u127 Z3057 127),(R Z7067 u58 58),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z614,Z4712,Z614,Z614⟩,⟨(R Z1550 u86 86),Z5826,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u102 Z2394 102),Z6602,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R Z3225 u128 128),(R (R Z7319 u58 58) u88 88),(R Z3225 u128 128),(R Z3225 u128 128)⟩⟩,⟨⟨(R u79 Z742 79),Z5053,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u100 Z1860 100),Z6040,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2633 113),(R Z6730 u58 58),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3452,(R Z7523 u88 88),Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3463,(R Z7528 u88 88),(R u1 Z6 1)⟩,⟨(R u79 Z747 79),(R Z5076 u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u100 Z1865 100),Z6052,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨Z2647,Z6743,Z2647,Z2647⟩⟩,⟨⟨(R u1 Z213 1),Z3716,Z7716,(R u1 Z213 1)⟩,⟨(R (R Z1074 u81 81) u86 86),(R Z5349 u86 86),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2030,(R Z6246 u28 28),Z2030,Z2030⟩,⟨(R u127 Z2847 127),Z6894,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z459,(R Z4060 u86 86),Z459,Z459⟩,⟨Z1390,Z5497,Z1390,Z1390⟩,⟨Z2240,(R Z6452 u28 28),Z2240,Z2240⟩,⟨Z3071,(R (R Z7083 u28 28) u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z619 15),Z4909,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5833,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6618,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3233 63),Z7351,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3545,(R Z7552 u88 88),(R u1 Z36 1)⟩,⟨(R u15 Z764 15),Z5099,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1911,Z6082,Z1911,Z1911⟩,⟨(R u100 (R u84 Z2689 84) 100),(R Z6797 u88 88),(R u100 (R u84 Z2689 84) 100),(R u100 (R u84 Z2689 84) 100)⟩⟩,⟨⟨(R u102 Z282 102),Z3764,Z7761,(R u102 Z282 102)⟩,⟨Z1153,(R Z5371 u86 86),Z1153,Z1153⟩,⟨(R u42 Z2084 42),Z6328,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨Z2884,(R Z6946 u88 88),Z2884,Z2884⟩⟩,⟨⟨Z512,(R Z4267 u86 86),Z512,Z512⟩,⟨Z1467,Z5629,Z1467,Z1467⟩,⟨Z2275,(R Z6488 u28 28),Z2275,Z2275⟩,⟨Z3113,(R Z7110 u28 28),Z3113,Z3113⟩⟩,⟨⟨Z669,(R Z4948 u86 86),Z669,Z669⟩,⟨(R (R Z1656 u88 88) u128 128),Z5867,(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨Z2502,Z6647,Z2502,Z2502⟩,⟨(R u127 Z3260 127),(R Z7409 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨Z88,Z3615,Z7630,Z88⟩,⟨(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),Z5166,(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90)⟩,⟨(R u102 Z1965 102),Z6120,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u113 Z2739 113),(R Z6826 u28 28),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u8 Z356 8),Z3826,(R Z7829 u58 58),(R u8 Z356 8)⟩,⟨(R u8 Z1196 8),(R Z5412 u86 86),(R u8 Z1196 8),(R u8 Z1196 8)⟩,⟨(R u42 Z2137 42),(R Z6370 u88 88),(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R u113 Z2953 113),(R Z6977 u28 28),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4307 u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1500,Z5694,Z1500,Z1500⟩,⟨Z2327,Z6540,Z2327,Z2327⟩,⟨(R u127 Z3154 127),(R Z7136 u58 58),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z708,Z4990,Z708,Z708⟩,⟨(R Z1786 u36 36),Z5980,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2537 113),Z6684,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3320,(R Z7490 u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3663,(R (R Z7672 u28 28) u58 58),(R u8 Z146 8)⟩,⟨(R u84 (R u82 Z1010 82) 84),(R Z5314 u86 86),(R u84 (R u82 Z1010 82) 84),(R u84 (R u82 Z1010 82) 84)⟩,⟨Z2001,Z6150,Z2001,Z2001⟩,⟨Z2790,Z6867,Z2790,Z2790⟩⟩,⟨⟨(R u1 Z411 1),Z3874,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1287 u81 81),Z5452,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2204,(R (R Z6399 u58 58) u88 88),Z2204,Z2204⟩,⟨(R u63 Z3024 63),Z7019,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z602,Z4365,Z602,Z602⟩,⟨(R u26 Z1517 26),Z5744,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨Z2364,Z6575,Z2364,Z2364⟩,⟨Z3208,Z7170,Z3208,Z3208⟩⟩,⟨⟨(R u15 Z727 15),Z5035,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u100 Z1849 100),Z6012,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2594,Z6715,Z2594,Z2594⟩,⟨Z3392,(R (R (R Z7511 u28 28) u58 58) u88 88),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3500,(R Z7535 u88 88),(R u65 Z19 65)⟩,⟨(R u79 Z751 79),(R Z5083 u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u100 Z1869 100),Z6062,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z6765 u88 88),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩⟩,⟨⟨(R u65 Z227 65),Z3724,Z7727,(R u65 Z227 65)⟩,⟨Z1080,(R Z5355 u86 86),Z1080,Z1080⟩,⟨(R u8 Z2050 8),Z6260,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2855,Z6917,Z2855,Z2855⟩⟩,⟨⟨(R u26 Z473 26),Z4089,(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1426,Z5501,Z1426,Z1426⟩,⟨(R u42 Z2245 42),(R Z6460 u28 28),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R (R Z3094 u28 28) u58 58),(R Z7087 u88 88),(R (R Z3094 u28 28) u58 58),(R (R Z3094 u28 28) u58 58)⟩⟩,⟨⟨(R u15 Z631 15),Z4916,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5853,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6627 u58 58),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3238 63),Z7381,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3569,(R (R Z7556 u58 58) u88 88),(R u1 Z42 1)⟩,⟨(R u15 Z768 15),Z5127,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u102 Z1953 102),Z6090,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u100 (R u84 Z2693 84) 100),(R Z6803 u88 88),(R u100 (R u84 Z2693 84) 100),(R u100 (R u84 Z2693 84) 100)⟩⟩,⟨⟨(R u15 (R u8 Z302 8) 15),Z3773,(R Z7765 u58 58),(R u15 (R u8 Z302 8) 15)⟩,⟨Z1171,(R Z5393 u86 86),Z1171,Z1171⟩,⟨Z2095,Z6340,Z2095,Z2095⟩,⟨(R (R Z2907 u88 88) u128 128),(R Z6950 u88 88),(R (R Z2907 u88 88) u128 128),(R (R Z2907 u88 88) u128 128)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4283 u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1471,Z5648,Z1471,Z1471⟩,⟨(R u100 Z2285 100),Z6496,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R Z3122 u128 128),(R Z7114 u28 28),(R Z3122 u128 128),(R Z3122 u128 128)⟩⟩,⟨⟨Z690,Z4953,Z690,Z690⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5882,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2514 49),Z6656,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3266 63),(R Z7427 u28 28),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3619,(R Z7640 u28 28),(R u1 Z104 1)⟩,⟨(R u84 Z948 84),Z5170,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u102 Z1969 102),(R Z6124 u28 28),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2753,Z6832,Z2753,Z2753⟩⟩,⟨⟨(R u8 Z365 8),Z3831,(R Z7836 u58 58),(R u8 Z365 8)⟩,⟨(R Z1204 u20 20),(R Z5416 u86 86),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u42 Z2143 42),(R Z6378 u88 88),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨Z2961,(R (R Z6981 u28 28) u58 58),Z2961,Z2961⟩⟩,⟨⟨Z576,(R Z4312 u86 86),Z576,Z576⟩,⟨Z1504,Z5702,Z1504,Z1504⟩,⟨Z2344,Z6551,Z2344,Z2344⟩,⟨(R u127 Z3165 127),Z7154,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z713,Z5000,Z713,Z713⟩,⟨(R u100 Z1796 100),Z5987,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2544 49),Z6691,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3327,(R Z7499 u88 88),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3680,(R (R Z7681 u28 28) u58 58),(R u100 Z176 100)⟩,⟨Z1023,(R Z5321 u86 86),Z1023,Z1023⟩,⟨Z2006,Z6156,Z2006,Z2006⟩,⟨(R Z2801 u86 86),Z6876,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u1 Z423 1),Z3879,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R (R (R u26 (R Z1312 u18 18) 26) u28 28) u58 58),Z5460,(R (R (R u26 (R Z1312 u18 18) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u18 18) 26) u28 28) u58 58)⟩,⟨Z2217,Z6406,Z2217,Z2217⟩,⟨(R u63 Z3035 63),(R Z7033 u58 58),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z606,Z4507,Z606,Z606⟩,⟨Z1529,Z5748,Z1529,Z1529⟩,⟨Z2378,Z6587,Z2378,Z2378⟩,⟨Z3212,Z7305,Z3212,Z3212⟩⟩,⟨⟨(R u15 Z732 15),Z5045,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u100 Z1853 100),Z6022,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u49 Z2608 49),Z6720,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3432,(R Z7515 u88 88),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3517,(R Z7543 u88 88),(R u65 Z24 65)⟩,⟨(R u79 Z755 79),(R Z5087 u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1893 u38 38),Z6067,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u100 Z2681 100),(R Z6778 u58 58),(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨(R u65 Z239 65),Z3739,(R Z7732 u58 58),(R u65 Z239 65)⟩,⟨Z1090,(R Z5360 u86 86),Z1090,Z1090⟩,⟨(R u100 Z2061 100),Z6284,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z2871,Z6930,Z2871,Z2871⟩⟩,⟨⟨Z486,(R Z4127 u86 86),Z486,Z486⟩,⟨Z1430,Z5505,Z1430,Z1430⟩,⟨Z2252,(R Z6474 u28 28),Z2252,Z2252⟩,⟨Z3099,(R Z7091 u88 88),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z646 79),Z4920,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1628 u28 28),Z5857,(R Z1628 u28 28),(R Z1628 u28 28)⟩,⟨Z2475,Z6635,Z2475,Z2475⟩,⟨(R u63 Z3247 63),(R Z7391 u58 58),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3578,(R (R Z7563 u58 58) u88 88),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u79 Z790 79),Z5136,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u102 Z1957 102),Z6095,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u49 Z2707 49),(R Z6818 u28 28),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3795,Z7788,(R u15 Z320 15)⟩,⟨(R Z1179 u88 88),(R Z5404 u86 86),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2121,(R (R Z6354 u28 28) u88 88),Z2121,Z2121⟩,⟨(R u49 Z2927 49),(R Z6954 u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4295 u86 86),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1482,Z5658,Z1482,Z1482⟩,⟨(R Z2291 u106 106),Z6516,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u63 Z3126 63),Z7118,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z694,Z4960,Z694,Z694⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5954,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2525 113),Z6667,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3270 63),(R (R Z7433 u28 28) u58 58),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3635,(R Z7647 u28 28),(R u65 Z118 65)⟩,⟨(R u84 Z952 84),Z5183,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u102 Z1973 102),Z6135,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z2768,Z6837,Z2768,Z2768⟩⟩,⟨⟨(R u8 Z371 8),Z3859,Z7843,(R u8 Z371 8)⟩,⟨Z1251,Z5439,Z1251,Z1251⟩,⟨(R u42 Z2151 42),(R Z6386 u88 88),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R Z3013 u90 90),Z6989,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R Z588 u28 28),Z4327,(R Z588 u28 28),(R Z588 u28 28)⟩,⟨Z1508,Z5707,Z1508,Z1508⟩,⟨(R u42 Z2349 42),Z6560,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3185,Z7159,Z3185,Z3185⟩⟩,⟨⟨Z717,Z5009,Z717,Z717⟩,⟨(R u100 Z1800 100),Z5994,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2570 113),(R Z6700 u58 58),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3353,(R (R Z7503 u28 28) u88 88),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3686,(R (R Z7687 u28 28) u58 58),(R u100 (R u84 Z183 84) 100)⟩,⟨Z1046,(R Z5325 u86 86),Z1046,Z1046⟩,⟨Z2016,Z6163,Z2016,Z2016⟩,⟨(R u63 Z2815 63),(R Z6882 u58 58),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z440 65),Z3883,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1363 u28 28),Z5483,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2224,Z6428,Z2224,Z2224⟩,⟨(R u127 Z3050 127),(R Z7056 u28 28),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z611,Z4640,Z611,Z611⟩,⟨(R (R Z1547 u86 86) u90 90),Z5823,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u102 Z2388 102),Z6596,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3222,(R Z7315 u88 88),Z3222,Z3222⟩⟩,⟨⟨(R u15 Z737 15),Z5050,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u100 Z1857 100),Z6031,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u113 Z2623 113),Z6727,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3439,(R Z7520 u88 88),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3536,(R Z7548 u88 88),(R u65 Z30 65)⟩,⟨(R u15 (R u8 Z760 8) 15),Z5094,(R u15 (R u8 Z760 8) 15),(R u15 (R u8 Z760 8) 15)⟩,⟨(R u102 Z1900 102),Z6074,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u100 Z2685 100),(R Z6792 u58 58),(R u100 Z2685 100),(R u100 Z2685 100)⟩⟩,⟨⟨(R u8 Z250 8),Z3760,(R Z7753 u58 58),(R u8 Z250 8)⟩,⟨(R Z1097 u18 18),(R Z5367 u86 86),(R Z1097 u18 18),(R Z1097 u18 18)⟩,⟨(R u102 (R u100 Z2068 100) 102),Z6308,(R u102 (R u100 Z2068 100) 102),(R u102 (R u100 Z2068 100) 102)⟩,⟨Z2878,Z6935,Z2878,Z2878⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R Z4255 u86 86),(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨(R u84 Z1440 84),Z5596,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2261,(R Z6480 u28 28),Z2261,Z2261⟩,⟨Z3106,(R Z7106 u58 58),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z657 79),(R Z4941 u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1644,Z5863,Z1644,Z1644⟩,⟨Z2479,Z6642,Z2479,Z2479⟩,⟨(R u127 Z3256 127),(R Z7400 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3593,(R (R Z7577 u28 28) u58 58),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5144,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1961 102),Z6106,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u113 Z2731 113),(R Z6822 u28 28),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3811,(R Z7811 u58 58),(R u79 Z344 79)⟩,⟨Z1186,(R Z5408 u86 86),Z1186,Z1186⟩,⟨(R Z2131 u106 106),(R Z6362 u88 88),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2943 113),(R (R Z6958 u58 58) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4301 u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1495,Z5662,Z1495,Z1495⟩,⟨Z2317,(R Z6532 u58 58),Z2317,Z2317⟩,⟨(R u63 Z3140 63),Z7126,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z702,Z4964,Z702,Z702⟩,⟨(R u102 (R u100 Z1750 100) 102),Z5966,(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u113 Z2530 113),(R Z6672 u58 58),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3274 63),(R Z7443 u58 58),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3644,(R Z7662 u28 28),(R u65 Z129 65)⟩,⟨(R u84 (R u82 Z1000 82) 84),Z5188,(R u84 (R u82 Z1000 82) 84),(R u84 (R u82 Z1000 82) 84)⟩,⟨Z1977,Z6143,Z1977,Z1977⟩,⟨(R Z2778 u38 38),(R Z6847 u58 58),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u8 Z377 8),Z3864,(R Z7848 u58 58),(R u8 Z377 8)⟩,⟨(R (R Z1282 u81 81) u90 90),Z5443,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R (R u42 Z2162 42) u58 58),(R Z6392 u88 88),(R (R u42 Z2162 42) u58 58),(R (R u42 Z2162 42) u58 58)⟩,⟨(R (R Z3017 u90 90) u106 106),Z6999,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨Z593,Z4356,Z593,Z593⟩,⟨(R u26 Z1513 26),Z5738,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u42 Z2355 42),(R Z6566 u58 58),(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R Z3200 u58 58),Z7164,(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨Z721,Z5031,Z721,Z721⟩,⟨(R u100 Z1845 100),Z6002,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u113 (R u82 Z2574 82) 113),(R Z6708 u58 58),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3373,(R (R Z7507 u28 28) u88 88),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3697,(R Z7696 u58 58),(R u1 Z200 1)⟩,⟨Z1064,(R Z5344 u86 86),Z1064,Z1064⟩,⟨Z2025,(R Z6167 u58 58),Z2025,Z2025⟩,⟨(R u127 Z2837 127),(R Z6889 u28 28),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4049,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1375,Z5487,Z1375,Z1375⟩,⟨Z2235,Z6443,Z2235,Z2235⟩,⟨(R u127 Z3061 127),(R Z7070 u28 28),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z615,Z4724,Z615,Z615⟩,⟨(R (R Z1551 u86 86) u90 90),Z5828,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R Z2397 u106 106),Z6603,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R Z3226 u128 128),(R Z7332 u28 28),(R Z3226 u128 128),(R Z3226 u128 128)⟩⟩,⟨⟨(R u79 Z743 79),Z5054,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u100 Z1861 100),Z6042,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R u113 Z2634 113),(R Z6734 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3454,(R Z7524 u88 88),Z3454,Z3454⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37035 ok37035)
