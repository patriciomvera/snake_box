import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1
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
private def s20747 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7600842263873569800208) (lf 57349) (lf 57349)) (node (lf 7046897705) (lf 1044957720237375526) (lf 7046897705) (lf 7046897705)) (node (lf 12544308438262509879364) (lf 6936741474914936373286) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3219847)) (node (node (lf 9597722763) (lf 5637570600) (lf 9597722763) (lf 9597722763)) (node (lf 64325524299797) (lf 1004418178912763974) (lf 64325524299797) (lf 64325524299797)) (node (lf 1925351) (lf 9002920936257845018680) (lf 1925351) (lf 1925351)) (lf 3490139)) (node (node (lf 10537312403) (lf 100063611879478) (lf 10537312403) (lf 10537312403)) (node (lf 16980091067) (lf 7748461248061741924360) (lf 16980091067) (lf 16980091067)) (lf 7449731119) (lf 837759151358033948)) (node (node (lf 6936696433977169445004) (lf 945860934235734024) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1053962173196812426) (lf 882782500026875916) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 16980599003) (lf 1080966176089964602))) (node (node (node (lf 1335435) (lf 8043708236831480463376) (lf 1335435) (lf 1335435)) (node (lf 12617859212) (lf 1004403883919212594) (lf 12617859212) (lf 12617859212)) (node (lf 9224371956933029609626) (lf 9002857875967457067046) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3440927)) (node (node (lf 9731940485) (lf 105559559241768) (lf 9731940485) (lf 9731940485)) (node (lf 9076653868811560468630) (lf 1098993770618060882) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 893029) (lf 8117477222917199183932) (lf 893029) (lf 893029)) (lf 3342697)) (node (node (lf 10805747849) (lf 9298140903429819285568) (lf 10805747849) (lf 10805747849)) (node (lf 11806208975238779568160) (lf 9002893888271801679880) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 1990771) (lf 105564055535656)) (node (node (lf 1269911) (lf 1004410478438940684) (lf 1269911) (lf 1269911)) (node (lf 761869) (lf 1098955282677858316) (lf 761869) (lf 761869)) (lf 141304224719069) (lf 981897981551394894))) (node (node (node (lf 10000375941) (lf 864776894657396764) (lf 10000375941) (lf 10000375941)) (node (lf 1974465) (lf 882810542673657912) (lf 1974465) (lf 1974465)) (node (lf 8389402717) (lf 6936804531906789441586) (lf 8389402717) (lf 8389402717)) (lf 3359031)) (node (node (lf 7600842263877932630150) (lf 864786790262145070) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 32439015923739) (lf 7305541231908302716936) (lf 32439015923739) (lf 32439015923739)) (node (lf 15638257831) (lf 8117513256112264724548) (lf 15638257831) (lf 15638257831)) (lf 3416479)) (node (node (lf 6107389979) (lf 1080983764853276756) (lf 6107389979) (lf 6107389979)) (node (lf 1614019) (lf 7748299120674179547148) (lf 1614019) (lf 1614019)) (lf 68727597867061) (lf 981880387217866798)) (node (node (lf 1319069) (lf 1004396185324437524) (lf 1319069) (lf 1319069)) (node (lf 794703) (lf 6936804515414115024916) (lf 794703) (lf 794703)) (lf 2105583) (lf 131954482479190))) (node (node (node (lf 11208417415) (lf 864776896805077020) (lf 11208417415) (lf 11208417415)) (node (lf 8929061901273685835922) (lf 105015977803836) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 778331) (lf 7231970454783723536440) (lf 778331) (lf 778331)) (lf 3260741)) (node (node (lf 14161191059) (lf 1080977167783411764) (lf 14161191059) (lf 14161191059)) (node (lf 35738222026805) (lf 6567788562548890320904) (lf 35738222026805) (lf 35738222026805)) (node (lf 1925227) (lf 9002956974950468698186) (lf 1925227) (lf 1925227)) (lf 927848735286345744)) (node (node (lf 85837127663780156267462668) (lf 860268901815189512) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 13356277897) (lf 7453313345080875483148) (lf 13356277897) (lf 13356277897)) (lf 16577880247) (lf 138549404860468)) (node (node (lf 56628540203047) (lf 1099000914557960212) (lf 56628540203047) (lf 56628540203047)) (node (lf 102158438020455122562727954) (lf 8560172037099036901396) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 8658067569) (lf 138551552344184)))) (node (node (node (node (lf 155655) (lf 79170474770448) (lf 155655) (lf 155655)) (node (lf 1342130966160039946) (lf 1099000915765919782) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 51133398278219) (lf 801732000385220646) (lf 51133398278219) (lf 51133398278219)) (lf 3178761)) (node (node (lf 11476787339) (lf 837769590141796392) (lf 11476787339) (lf 11476787339)) (node (lf 93696104730989123407855638) (lf 1099000917913403462) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1990891) (lf 9003002001051137835064) (lf 1990891) (lf 1990891)) (lf 3408225)) (node (node (lf 5838921751) (lf 9298023806540972556346) (lf 5838921751) (lf 5838921751)) (node (lf 139101174472861) (lf 9002839845076273135624) (lf 139101174472861) (lf 139101174472861)) (lf 16175194287) (lf 107212853379100)) (node (node (lf 8117414155484147122316) (lf 105012488142856) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 893003) (lf 891789699281633292) (lf 893003) (lf 893003)) (lf 16846250203) (lf 927848738507571264))) (node (node (node (lf 872488965) (lf 79171280338960) (lf 872488965) (lf 872488965)) (node (lf 11745452199) (lf 891817741525762098) (lf 11745452199) (lf 11745452199)) (node (lf 6510321755) (lf 891803992932794406) (lf 6510321755) (lf 6510321755)) (lf 3227941)) (node (node (lf 1171471) (lf 113256140750888) (lf 1171471) (lf 1171471)) (node (lf 66524279136309) (lf 1099000919389798492) (lf 66524279136309) (lf 66524279136309)) (node (lf 16443580645) (lf 8117513251714218213436) (lf 16443580645) (lf 16443580645)) (lf 3277173)) (node (node (lf 1220745) (lf 113255469711438) (lf 1220745) (lf 1220745)) (node (lf 11806492703664705568800) (lf 9002956938666584981512) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 16577896691) (lf 119857706909736)) (node (node (lf 1237135) (lf 1004418175020449804) (lf 1237135) (lf 1237135)) (node (lf 7315431437) (lf 8560036929110215540756) (lf 7315431437) (lf 7315431437)) (lf 1153060609606975708) (lf 1080977173353726030))) (node (node (node (lf 1105927) (lf 85769960357916) (lf 1105927) (lf 1105927)) (node (lf 1466419) (lf 1004418177973239864) (lf 1466419) (lf 1466419)) (node (lf 6241820701) (lf 8560136024794692288562) (lf 6241820701) (lf 6241820701)) (lf 3522875)) (node (node (lf 10035172900632860393480) (lf 864791188308672564) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 103916399648923) (lf 630578721870413832) (lf 103916399648923) (lf 103916399648923)) (node (lf 16577781927) (lf 8560280149878373056580) (lf 16577781927) (lf 16577781927)) (lf 3408255)) (node (node (lf 14698127515) (lf 8053850196) (lf 14698127515) (lf 14698127515)) (node (lf 1613893) (lf 6567788564747913576460) (lf 1613893) (lf 1613893)) (lf 112434528969722038816768052) (lf 1080971124630487086)) (node (node (lf 1581217) (lf 1004406080929234964) (lf 1581217) (lf 1581217)) (node (lf 6510206993) (lf 8560117993903508357140) (lf 6510206993) (lf 6510206993)) (lf 2056431) (lf 1080983770423492698))) (node (node (node (lf 9740061023700435124228) (lf 85768350105628) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 33538661834773) (lf 1004411581708681284) (lf 33538661834773) (lf 33538661834773)) (node (lf 1827023) (lf 8560136028093227171896) (lf 1827023) (lf 1827023)) (lf 3211591)) (node (node (lf 14161240211) (lf 138546787287092) (lf 14161240211) (lf 14161240211)) (node (lf 68723570860085) (lf 8117315064743311228936) (lf 68723570860085) (lf 68723570860085)) (node (lf 16040943819) (lf 9003056054142271029322) (lf 16040943819) (lf 16040943819)) (lf 89619862126608)) (node (node (lf 121506572230805) (lf 860280996443275272) (lf 121506572230805) (lf 121506572230805)) (node (lf 1613961) (lf 9002839847275296391180) (lf 1613961) (lf 1613961)) (lf 113643749955258445950943288) (lf 927841589735833654)) (node (node (lf 127005875364007) (lf 860288695038050342) (lf 127005875364007) (lf 127005875364007)) (node (lf 1089990970752647314) (lf 9002902902068126203924) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 8658034785) (lf 702640713149677584)))) (node (node (node (node (lf 1204357) (lf 1134986279256490000) (lf 1204357) (lf 1204357)) (node (lf 15772016811) (lf 909832139498405930) (lf 15772016811) (lf 15772016811)) (node (lf 121510733439131) (lf 8117396146029278461990) (lf 121510733439131) (lf 121510733439131)) (lf 3244301)) (node (node (lf 13624500363) (lf 100063611633704) (lf 13624500363) (lf 13624500363)) (node (lf 135802102669491) (lf 1044957722653294666) (lf 135802102669491) (lf 135802102669491)) (node (lf 1990819) (lf 7453367414664683094076) (lf 1990819) (lf 1990819)) (lf 3162467)) (node (node (lf 12282159251) (lf 927847082797678656) (lf 12282159251) (lf 12282159251)) (node (lf 516155) (lf 846751503984590856) (lf 516155) (lf 516155)) (lf 16040911023) (lf 1134996726765027356)) (node (node (lf 221207) (lf 860268902083624972) (lf 221207) (lf 221207)) (node (lf 5033730061) (lf 9002920912068589207564) (lf 5033730061) (lf 5033730061)) (lf 68727329366077) (lf 105564055797824))) (node (node (node (lf 1409392645) (lf 79171280355344) (lf 1409392645) (lf 1409392645)) (node (lf 16040452263) (lf 1004423675128807474) (lf 16040452263) (lf 16040452263)) (node (lf 68725718605909) (lf 1044926380263669798) (lf 68725718605909) (lf 68725718605909)) (lf 3162407)) (node (node (lf 9731956871) (lf 8053751848) (lf 9731956871) (lf 9731956871)) (node (lf 35737953542185) (lf 134153237332076) (lf 35737953542185) (lf 35737953542185)) (node (lf 1892455) (lf 990895279363031100) (lf 1892455) (lf 1892455)) (lf 3424633)) (node (node (lf 1515681) (lf 113257751412814) (lf 1515681) (lf 1515681)) (node (lf 12953526433) (lf 1044909887589253128) (lf 12953526433) (lf 12953526433)) (lf 16577880275) (lf 10939727912)) (node (node (lf 1826959) (lf 1044957718492545036) (lf 1826959) (lf 1826959)) (node (lf 113813078204559) (lf 6936777493816350752788) (lf 113813078204559) (lf 113813078204559)) (lf 1153060609204125884) (lf 119857706909780))) (node (node (node (lf 4764803079) (lf 864776894657495068) (lf 4764803079) (lf 4764803079)) (node (lf 11289920815357093109778) (lf 1098983324787834936) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 16913244378) (lf 9002893911361545863218) (lf 16913244378) (lf 16913244378)) (lf 3408193)) (node (node (lf 720655664502898824) (lf 102261024309300) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 138001260109979) (lf 6789068426640514777096) (lf 138001260109979) (lf 138001260109979)) (node (lf 66527500754985) (lf 9003056050843736145988) (lf 66527500754985) (lf 66527500754985)) (lf 783715955024183312)) (node (node (lf 14698111115) (lf 119853210615894) (lf 14698111115) (lf 14698111115)) (node (lf 125357547602052) (lf 6936741460621285212172) (lf 125357547602052) (lf 125357547602052)) (lf 16913441010) (lf 107214597963828)) (node (node (lf 3557105669) (lf 909832138022010900) (lf 3557105669) (lf 3557105669)) (node (lf 925713) (lf 7305757411287486660628) (lf 925713) (lf 925713)) (lf 2023647) (lf 131954482479200))) (node (node (node (lf 1188972292932182020) (lf 981870487116922908) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 64324987412501) (lf 1004423676336767044) (lf 64324987412501) (lf 64324987412501)) (node (lf 942183) (lf 7748515317645549535288) (lf 942183) (lf 942183)) (lf 3293523)) (node (node (lf 46732801122323) (lf 131948912312372) (lf 46732801122323) (lf 46732801122323)) (node (lf 68723839311901) (lf 6936741458422261956616) (lf 68723839311901) (lf 68723839311901)) (node (lf 15772246187) (lf 9003056058540317540434) (lf 15772246187) (lf 15772246187)) (lf 89619862323216)) (node (node (lf 103914654638229) (lf 1004403881100640264) (lf 103914654638229) (lf 103914654638229)) (node (lf 6107553867) (lf 8117414146134136815628) (lf 6107553867) (lf 6107553867)) (lf 13872528070710125199416) (lf 107214598307894)) (node (node (lf 1035927981061849222) (lf 882810541465698342) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 51132995624981) (lf 8117513229723985657876) (lf 51132995624981) (lf 51132995624981)) (lf 8657838145) (lf 837748699420753936)))) (node (node (node (node (lf 1204359) (lf 8855301925681393827856) (lf 1204359) (lf 1204359)) (node (lf 8633913991695749628042) (lf 105014769844266) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 120410684874907) (lf 7231970444888118886438) (lf 120410684874907) (lf 120410684874907)) (lf 3293461)) (node (node (lf 86321394720907) (lf 1080966172666970152) (lf 86321394720907) (lf 86321394720907)) (node (lf 7010591510958326464662) (lf 1099000918181838922) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7047258181) (lf 882808888305942588) (lf 7047258181) (lf 7047258181)) (lf 3342691)) (node (node (lf 1237141) (lf 105561170018368) (lf 1237141) (lf 1237141)) (node (lf 1564859) (lf 7748515291257270468616) (lf 1564859) (lf 1564859)) (lf 13577380161132323242088) (lf 13086654504)) (node (node (lf 1319063) (lf 860280996711710732) (lf 1319063) (lf 1319063)) (node (lf 761925) (lf 8560280119092047478796) (lf 761925) (lf 761925)) (lf 114852675792886373586534460) (lf 105564055994432))) (node (node (node (lf 565253) (lf 1080943083460100112) (lf 565253) (lf 565253)) (node (lf 1433745) (lf 1098983324385181746) (lf 1433745) (lf 1433745)) (node (lf 68725718605853) (lf 8560136020396645777450) (lf 68725718605853) (lf 68725718605853)) (lf 3359023)) (node (node (lf 13892706443) (lf 8053850152) (lf 13892706443) (lf 13892706443)) (node (lf 12953526455) (lf 6272523563778688778248) (lf 12953526455) (lf 12953526455)) (node (lf 6912794663) (lf 8117477227315245695044) (lf 6912794663) (lf 6912794663)) (lf 3187075)) (node (node (lf 1946378259) (lf 113257751511118) (lf 1946378259) (lf 1946378259)) (node (lf 565315) (lf 6567707499954620760076) (lf 565315) (lf 565315)) (lf 16309182643) (lf 819750800632234030)) (node (node (lf 6509830173) (lf 1099000914021089292) (lf 6509830173) (lf 6509830173)) (node (lf 999912930287337614) (lf 7748434233061047418900) (lf 999912930287337614) (lf 999912930287337614)) (lf 974959) (lf 10939727956))) (node (node (node (lf 11208302727) (lf 7084387479601361141788) (lf 11208302727) (lf 11208302727)) (node (lf 837769598262853778) (lf 1004411581171810364) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 138553297944732) (lf 8560280139982768406578) (lf 138553297944732) (lf 138553297944732)) (lf 3547567)) (node (node (lf 5570453523) (lf 105559559241780) (lf 5570453523) (lf 5570453523)) (node (lf 9224227824150620029082) (lf 8117233999950018412552) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 13282196226605860028456) (lf 9003002008747719229510) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 878304191582781456)) (node (node (lf 51129237020685) (lf 1135039055815114848) (lf 51129237020685) (lf 51129237020685)) (node (lf 13893165191) (lf 8560090967907697573900) (lf 13893165191) (lf 13893165191)) (lf 2023543) (lf 13086933044)) (node (node (lf 1368103) (lf 1004423673115541524) (lf 1368103) (lf 1368103)) (node (lf 63227757764691) (lf 9002857866071852417044) (lf 63227757764691) (lf 63227757764691)) (lf 1827007) (lf 138551552344160))) (node (node (node (lf 1138699) (lf 100059182432296) (lf 1138699) (lf 1138699)) (node (lf 3825639445) (lf 122608700719172) (lf 3825639445) (lf 3825639445)) (node (lf 1925349) (lf 9002893914660080746552) (lf 1925349) (lf 1925349)) (lf 3490135)) (node (node (lf 10182981046450943836164) (lf 864791189650931766) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12953559227) (lf 9002812823478508863496) (lf 12953559227) (lf 12953559227)) (node (lf 13429788193594314408036) (lf 1099005860212736104) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 107212853018652)) (node (node (lf 103914386137229) (lf 891817738707189768) (lf 103914386137229) (lf 103914386137229)) (node (lf 129207314800843) (lf 7453367388276404027404) (lf 129207314800843) (lf 129207314800843)) (lf 8389615675) (lf 864793393975787578)) (node (node (lf 7046766631) (lf 945860936248999974) (lf 7046766631) (lf 7046766631)) (node (lf 64327672045637) (lf 1044916484659019796) (lf 64327672045637) (lf 64327672045637)) (lf 141304157569216) (lf 79171279978512))))) (node (node (node (node (node (lf 90117) (lf 783705506442493968) (lf 90117) (lf 90117)) (node (lf 7046766601) (lf 105014501408806) (lf 7046766601) (lf 7046766601)) (node (lf 12618104422856248672278) (lf 6789203551122010554406) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3285391)) (node (node (lf 10403029131) (lf 6442876968) (lf 10403029131) (lf 10403029131)) (node (lf 7852171285) (lf 1004423676470984774) (lf 7852171285) (lf 7852171285)) (node (lf 1990887) (lf 9002956965054864048184) (lf 1990887) (lf 1990887)) (lf 3539291)) (node (node (lf 10537312389) (lf 864793388674187322) (lf 10537312389) (lf 10537312389)) (node (lf 139100906021021) (lf 8117396129536604045320) (lf 139100906021021) (lf 139100906021021)) (lf 16175194347) (lf 864780749122306076)) (node (node (lf 8117288054694580748428) (lf 1004418174752014344) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8634058124478159274122) (lf 9002893890470824935436) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16980598971) (lf 102265521111098))) (node (node (node (lf 1597579) (lf 927820694518611984) (lf 1597579) (lf 1597579)) (node (lf 1433647) (lf 1004406082942500914) (lf 1433647) (lf 1433647)) (node (lf 9224371956382669815962) (lf 7748515307749944885286) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3490079)) (node (node (lf 10537279629) (lf 1080969471201902632) (lf 10537279629) (lf 10537279629)) (node (lf 1515577) (lf 1099000918718709842) (lf 1515577) (lf 1515577)) (node (lf 7852564549) (lf 8560199080687033729084) (lf 7852564549) (lf 7852564549)) (lf 3244397)) (node (node (lf 12416458901) (lf 1080969471202164800) (lf 12416458901) (lf 12416458901)) (node (lf 11806492703664705601592) (lf 8117477194329896861704) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 7852679251) (lf 107215269134376)) (node (node (lf 1269903) (lf 1004411577950584844) (lf 1269903) (lf 1269903)) (node (lf 892941) (lf 6567788569145960087572) (lf 892941) (lf 892941)) (lf 141304224719037) (lf 113260637192270))) (node (node (node (lf 13221601413) (lf 85767544438812) (lf 13221601413) (lf 13221601413)) (node (lf 1974417) (lf 1004410481391730744) (lf 1974417) (lf 1974417)) (node (lf 6510321693) (lf 8560118010396182773810) (lf 6510321693) (lf 6510321693)) (lf 3424567)) (node (node (lf 1187857) (lf 95663149187118) (lf 1187857) (lf 1187857)) (node (lf 94905178124558541550665754) (lf 7453115184498247565320) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16040911047) (lf 8560235113882099269700) (lf 16040911047) (lf 16040911047)) (lf 3441021)) (node (node (lf 10537361555) (lf 119854821228628) (lf 10537361555) (lf 10537361555)) (node (lf 1630403) (lf 8559955859918876213260) (lf 1630403) (lf 1630403)) (lf 66528305913909) (lf 95668451147822)) (node (node (lf 10805813393) (lf 860285395295158292) (lf 10805813393) (lf 10805813393)) (node (lf 925775) (lf 7231952420594004721684) (lf 925775) (lf 925775)) (lf 2105567) (lf 138549404860502))) (node (node (node (lf 13356032135) (lf 9298023790048298139676) (lf 13356032135) (lf 13356032135)) (node (lf 3825639475) (lf 122608163848252) (lf 3825639475) (lf 3825639475)) (node (lf 778327) (lf 7453331383668640809016) (lf 778327) (lf 778327)) (lf 3293509)) (node (node (lf 12013723795) (lf 119852807913524) (lf 12013723795) (lf 12013723795)) (node (lf 35738222026781) (lf 6789149491433807593480) (lf 35738222026781) (lf 35738222026781)) (node (lf 7315742795) (lf 8560280153176907939914) (lf 7315742795) (lf 7315742795)) (lf 107212048072720)) (node (node (lf 85837127663781805736230924) (lf 1004384089891045384) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1908935) (lf 8117396131735627300876) (lf 1908935) (lf 1908935)) (lf 16577781943) (lf 138551552344116)) (node (node (lf 10846928735012546469894) (lf 860280998456541222) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 133055538421954) (lf 882786898073387028) (lf 133055538421954) (lf 133055538421954)) (lf 8658067553) (lf 702640709391581200)))) (node (node (node (node (lf 9518817189505810874372) (lf 79171280076816) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 1342130966965346314) (lf 882810541734133802) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 104576584825608357357961242) (lf 9002812839971183280166) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3211529)) (node (node (lf 13624270987) (lf 864791188308672552) (lf 13624270987) (lf 13624270987)) (node (lf 93696104730989123407757334) (lf 1004418179181199434) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1925315) (lf 1044936275868319800) (lf 1925315) (lf 1925315)) (lf 3440993)) (node (node (lf 1237139) (lf 927843784262795322) (lf 1237139) (lf 1237139)) (node (lf 16980091037) (lf 7231970428395444469768) (lf 16980091037) (lf 16980091037)) (lf 16040943823) (lf 89620667432988)) (node (node (lf 8117414157133615890572) (lf 122604674187272) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 614413) (lf 8117477196528920117260) (lf 614413) (lf 614413)) (lf 16846250171) (lf 105564055699520))) (node (node (node (lf 1409359877) (lf 1080943082922999824) (lf 1409359877) (lf 1409359877)) (node (lf 11745452175) (lf 1004411580500721714) (lf 11745452175) (lf 11745452175)) (node (lf 68725987057755) (lf 9002956955159259398182) (lf 68725987057755) (lf 68725987057755)) (lf 3260709)) (node (node (lf 3154255887) (lf 1080977167783411752) (lf 3154255887) (lf 3154255887)) (node (lf 35737953558569) (lf 127556167499880) (lf 35737953558569) (lf 35737953558569)) (node (lf 15638241477) (lf 8560235109484052758588) (lf 15638241477) (lf 15638241477)) (lf 3309941)) (node (node (lf 1515669) (lf 981897974504915022) (lf 1515669) (lf 1515669)) (node (lf 12953559225) (lf 8560280116893024223240) (lf 12953559225) (lf 12953559225)) (lf 16846332147) (lf 10939531304)) (node (node (lf 1564823) (lf 990896930777956364) (lf 1564823) (lf 1564823)) (node (lf 7315628045) (lf 747678909252026388) (lf 7315628045) (lf 7315628045)) (lf 1153060609606975676) (lf 113262784872526))) (node (node (node (lf 1006706695) (lf 1134992876326158364) (lf 1006706695) (lf 1006706695)) (node (lf 32439284441139) (lf 1004423675531460664) (lf 32439284441139) (lf 32439284441139)) (node (lf 68725718556701) (lf 9002857882564526833714) (lf 68725718556701) (lf 68725718556701)) (lf 3244349)) (node (node (lf 9731956877) (lf 100061195714612) (lf 9731956877) (lf 9731956877)) (node (lf 138001394393267) (lf 9002641686692668473352) (lf 138001394393267) (lf 138001394393267)) (node (lf 15503777959) (lf 990899677409542212) (lf 15503777959) (lf 15503777959)) (lf 102265520676922)) (node (node (lf 12550627475) (lf 138546787385428) (lf 12550627475) (lf 12550627475)) (node (lf 6778691653) (lf 6789149493632830849036) (lf 6778691653) (lf 6778691653)) (lf 112434676543674628493180980) (lf 95668451344430)) (node (node (lf 1368227) (lf 882810540257738772) (lf 1368227) (lf 1368227)) (node (lf 7583948817) (lf 828743702544842772) (lf 7583948817) (lf 7583948817)) (lf 2056415) (lf 1135026963804553306))) (node (node (node (lf 1188959098322862084) (lf 1080949679992766492) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 64325524299827) (lf 1004413780731969604) (lf 64325524299827) (lf 64325524299827)) (node (lf 12987084341976450695200) (lf 846777892263657528) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3293511)) (node (node (lf 14161436819) (lf 119852807929908) (lf 14161436819) (lf 14161436819)) (node (lf 68723570860061) (lf 8560036922513145774088) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040943787) (lf 1098989367538319434) (lf 16040943787) (lf 16040943787)) (lf 107212048171024)) (node (node (lf 121506572230797) (lf 860285394489851912) (lf 121506572230797) (lf 121506572230797)) (node (lf 15637979273) (lf 7231970430594467725324) (lf 15637979273) (lf 15637979273)) (lf 13872528070710259515448) (lf 107214598209590)) (node (node (lf 819750800901554310) (lf 1004403883113906214) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1089990970752647314) (lf 8560199058696801173524) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 8658034753) (lf 9297861653864642740240)))) (node (node (node (node (lf 1335429) (lf 837748701971038224) (lf 1335429) (lf 1335429)) (node (lf 12550758539) (lf 1004413778987139114) (lf 12550758539) (lf 12550758539)) (node (lf 138003542139083) (lf 8560118003799113007142) (lf 138003542139083) (lf 138003542139083)) (lf 3490065)) (node (node (lf 1155085) (lf 1135007169977434152) (lf 1155085) (lf 1155085)) (node (lf 101717107859607) (lf 111063493083210) (lf 101717107859607) (lf 101717107859607)) (node (lf 8929278100447367282850) (lf 7748515319844572790844) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3195235)) (node (node (lf 12282159239) (lf 8855365002464456196160) (lf 12282159239) (lf 12282159239)) (node (lf 516151) (lf 9002857859474782650376) (lf 516151) (lf 516151)) (lf 16040714415) (lf 1135014318951071772)) (node (node (lf 221199) (lf 1004384090159480844) (lf 221199) (lf 221199)) (node (lf 7315628107) (lf 8560235083095773691916) (lf 7315628107) (lf 7315628107)) (lf 114852675792889672658419804) (lf 107215269396544))) (node (node (node (lf 106501) (lf 1080943082923098128) (lf 106501) (lf 106501)) (node (lf 16040452239) (lf 1044940128856637490) (lf 16040452239) (lf 16040452239)) (node (lf 51133398294557) (lf 9003056034351061729318) (lf 51133398294557) (lf 51133398294557)) (lf 3162411)) (node (node (lf 11745239183) (lf 138546787287080) (lf 11745239183) (lf 11745239183)) (node (lf 66524816023605) (lf 134155384815724) (lf 66524816023605) (lf 66524816023605)) (node (lf 7986815079) (lf 9003002003250161090620) (lf 7986815079) (lf 7986815079)) (lf 3449251)) (node (node (lf 1515657) (lf 981897974504931406) (lf 1515657) (lf 1515657)) (node (lf 17248559289) (lf 9003056017858387312648) (lf 17248559289) (lf 17248559289)) (lf 16577880243) (lf 138549404860456)) (node (node (lf 8191210140627507527822) (lf 105012756578316) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 131405532717199) (lf 7231925398996240449556) (lf 131405532717199) (lf 131405532717199)) (lf 1056887) (lf 10939531348))) (node (node (node (lf 4765048839) (lf 85767544537116) (lf 4765048839) (lf 4765048839)) (node (lf 102816619585683) (lf 1099000916973879352) (lf 102816619585683) (lf 102816619585683)) (node (lf 14832844956) (lf 8117459203021131530290) (lf 14832844956) (lf 14832844956)) (lf 3440961)) (node (node (lf 1204243) (lf 1135009369000722484) (lf 1204243) (lf 1204243)) (node (lf 138001260044443) (lf 6936642379230459625480) (lf 138001260044443) (lf 138001260044443)) (node (lf 66528037642281) (lf 1098986069003436100) (lf 66528037642281) (lf 66528037642281)) (lf 89619861766160)) (node (node (lf 14698373275) (lf 1080983764853276758) (lf 14698373275) (lf 14698373275)) (node (lf 12027736546106338197510) (lf 8560054939110678544396) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 16443654372) (lf 102265520603188)) (node (node (lf 160535408869380) (lf 1004413777510744084) (lf 160535408869380) (lf 160535408869380)) (node (lf 7584096273) (lf 8117414150532183326740) (lf 7584096273) (lf 7584096273)) (lf 2023615) (lf 10939727968))) (node (node (node (lf 1122439) (lf 9298140883638609985564) (lf 1122439) (lf 1122439)) (node (lf 4094107701) (lf 1044942878508122180) (lf 4094107701) (lf 4094107701)) (node (lf 942187) (lf 8117450199120411656248) (lf 942187) (lf 942187)) (lf 3490133)) (node (node (lf 46732801187861) (lf 8053850164) (lf 46732801187861) (lf 46732801187861)) (node (lf 68723570810909) (lf 8117333079141820743688) (lf 68723570810909) (lf 68723570810909)) (node (lf 1126030764498567338) (lf 1044956067077619804) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 107212048367632)) (node (node (lf 121506840682645) (lf 1004406080123928584) (lf 121506840682645) (lf 121506840682645)) (node (lf 7181295691) (lf 8560136003903971360780) (lf 7181295691) (lf 7181295691)) (lf 2056315) (lf 1080963977066709046)) (node (node (lf 8486322024707295297670) (lf 1004410480183771174) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 64327135158341) (lf 8560235087493820203028) (lf 64327135158341) (lf 64327135158341)) (lf 17249050865) (lf 864770297587630096)))) (node (node (node (node (lf 1335431) (lf 9298023783451228373008) (lf 1335431) (lf 1335431)) (node (lf 1548459) (lf 122606955888682) (lf 1548459) (lf 1548459)) (node (lf 9224371956933029675210) (lf 8117414160427787976742) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3326229)) (node (node (lf 9731940491) (lf 102262634922024) (lf 9731940491) (lf 9731940491)) (node (lf 9076653869361651925158) (lf 1004423677276291154) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 860261) (lf 9002893916859104002108) (lf 860261) (lf 860261)) (lf 3178857)) (node (node (lf 12416376969) (lf 1135012667535818816) (lf 12416376969) (lf 12416376969)) (node (lf 1564855) (lf 8117450172732132589576) (lf 1564855) (lf 1564855)) (lf 16175194345) (lf 107214597963816)) (node (node (lf 1319055) (lf 860285394758287372) (lf 1319055) (lf 1319055)) (node (lf 892997) (lf 990868891083964428) (lf 892997) (lf 892997)) (lf 139105067245789) (lf 1135012670153392192))) (node (node (node (lf 9463472261) (lf 9298239956233342550032) (lf 9463472261) (lf 9463472261)) (node (lf 1974447) (lf 1099000916571226162) (lf 1974447) (lf 1974447)) (node (lf 6510321749) (lf 8117450191423830261802) (lf 6510321749) (lf 6510321749)) (lf 3162419)) (node (node (lf 11745222791) (lf 138546787385384) (lf 11745222791) (lf 11745222791)) (node (lf 12886417590) (lf 6789032397843495747592) (lf 12886417590) (lf 12886417590)) (node (lf 16040927463) (lf 8560199085085080240196) (lf 16040927463) (lf 16040927463)) (lf 3219847)) (node (node (lf 1946378251) (lf 1135020364117311566) (lf 1946378251) (lf 1946378251)) (node (lf 581699) (lf 6936642381429482881036) (lf 581699) (lf 581699)) (lf 2007157) (lf 837765199141748782)) (node (node (lf 4362346513) (lf 860278798225293332) (lf 4362346513) (lf 4362346513)) (node (lf 1071978770998050958) (lf 8560090972305744085012) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 115457138689183988937637950) (lf 13087211604))) (node (node (node (lf 13355786375) (lf 837755299040804892) (lf 13355786375) (lf 13355786375)) (node (lf 1089973376620322978) (lf 1004413780195098684) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 16913244316) (lf 9003001997752602951730) (lf 16913244316) (lf 16913244316)) (lf 3178821)) (node (node (lf 10134659219) (lf 1135012667535654964) (lf 10134659219) (lf 10134659219)) (node (lf 9224227824150619963546) (lf 8559955857719852957704) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16175145191) (lf 1098987168515063878) (lf 16175145191) (lf 16175145191)) (lf 864780748316999696)) (node (node (lf 85837127537679366701088780) (lf 122606687084582) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 15503777927) (lf 801717706734059532) (lf 15503777927) (lf 15503777927)) (lf 8121147479) (lf 119859854393396)) (node (node (lf 30239724216359) (lf 105013293449236) (lf 30239724216359) (lf 30239724216359)) (node (lf 63228026200147) (lf 7453367392674450538516) (lf 63228026200147) (lf 63228026200147)) (lf 9445859000902036996286) (lf 131954482544752))) (node (node (node (lf 2885787659) (lf 102258474123304) (lf 2885787659) (lf 2885787659)) (node (lf 7852204085) (lf 1098986074036666436) (lf 7852204085) (lf 7852204085)) (node (lf 1990885) (lf 891813888537444408) (lf 1990885) (lf 1990885)) (lf 3359067)) (node (node (lf 10182981059645083369476) (lf 864791190456238134) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 106115557187741) (lf 6936804508817045258248) (lf 106115557187741) (lf 106115557187741)) (lf 1957999) (lf 783715955829489692)) (node (node (lf 121506572181645) (lf 1004411577682149384) (lf 121506572181645) (lf 121506572181645)) (node (lf 1053962173398212802) (lf 7748515293456293724172) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 8255135803) (lf 927848738104918074)) (node (node (lf 57728185999399) (lf 1004418176765280294) (lf 57728185999399) (lf 57728185999399)) (node (lf 51132995510293) (lf 9003056024455457079316) (lf 51132995510293) (lf 51132995510293)) (lf 3162371) (lf 1080943082922639376))))) (node (node (node (node (node (lf 155653) (lf 864770297587728400) (lf 155653) (lf 155653)) (node (lf 57728185999369) (lf 122606687453222) (lf 57728185999369) (lf 57728185999369)) (node (lf 12618104422856248573974) (lf 6936777503711955402790) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3293443)) (node (node (lf 11476770955) (lf 131948911951912) (lf 11476770955) (lf 11476770955)) (node (lf 1499191) (lf 108864469827654) (lf 1499191) (lf 1499191)) (node (lf 1892547) (lf 8560280143281303289912) (lf 1892547) (lf 1892547)) (lf 3318163)) (node (node (lf 85771907383428) (lf 8043645209526441345082) (lf 85771907383428) (lf 85771907383428)) (node (lf 12953559197) (lf 8560117987306438590472) (lf 12953559197) (lf 12953559197)) (lf 16175194343) (lf 927848736091652124)) (node (node (lf 8117414157133615939732) (lf 990896930509520904) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 614469) (lf 8117459182130410602508) (lf 614469) (lf 614469)) (lf 16846315739) (lf 1135009371618508858))) (node (node (node (lf 1597587) (lf 8855364976076177129488) (lf 1597587) (lf 1597587)) (node (lf 11142328850567594852366) (lf 882810542271004722) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1810525) (lf 8560172046994641551398) (lf 1810525) (lf 1810525)) (lf 3178789)) (node (node (lf 10537246853) (lf 105561169854504) (lf 10537246853) (lf 10537246853)) (node (lf 35737953558581) (lf 120959097733212) (lf 35737953558581) (lf 35737953558581)) (node (lf 958565) (lf 909830486070214716) (lf 958565) (lf 958565)) (lf 3285391)) (node (node (lf 1319061) (lf 105561170116672) (lf 1319061) (lf 1319061)) (node (lf 96718788228421268288241696) (lf 909801898767892488) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 7852679219) (lf 113260637044776)) (node (node (lf 1564827) (lf 1004413776973873164) (lf 1564827) (lf 1564827)) (node (lf 7315628101) (lf 7231871355800711905300) (lf 7315628101) (lf 7315628101)) (lf 141304224522429) (lf 113262784675918))) (node (node (node (lf 13221666949) (lf 85768349745180) (lf 13221666949) (lf 13221666949)) (node (lf 16174817425) (lf 1004411580903374904) (lf 16174817425) (lf 16174817425)) (node (lf 68725987057693) (lf 9002839868166017318962) (lf 68725987057693) (lf 68725987057693)) (lf 3506487)) (node (node (lf 18143082815497) (lf 927837187193028654) (lf 18143082815497) (lf 18143082815497)) (node (lf 94905178124558541550600218) (lf 8117197971152999383048) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16040911015) (lf 945863681135755332) (lf 16040911015) (lf 16040911015)) (lf 3506557)) (node (node (lf 10537361547) (lf 1135026961187029076) (lf 10537361547) (lf 10537361547)) (node (lf 1663171) (lf 666609717912698892) (lf 1663171) (lf 1663171)) (lf 68727329169461) (lf 107214061436974)) (node (node (lf 12953329821) (lf 1004400583371014164) (lf 12953329821) (lf 12953329821)) (node (lf 647185) (lf 7305739396888977145876) (lf 647185) (lf 647185)) (lf 2105535) (lf 138551552344150))) (node (node (node (lf 7305658333200028598407) (lf 927827291588378652) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 31339638579221) (lf 1099000917242314812) (lf 31339638579221) (lf 31339638579221)) (node (lf 778319) (lf 7748479288848530505784) (lf 778319) (lf 778319)) (lf 3342661)) (node (node (lf 14161207443) (lf 6443139124) (lf 14161207443) (lf 14161207443)) (node (lf 68723839311931) (lf 6936723444023752441864) (lf 68723839311931) (lf 68723839311931)) (node (lf 7315742763) (lf 990902975944425546) (lf 7315742763) (lf 7315742763)) (lf 981874338628845584)) (node (node (lf 86322065875085) (lf 860278797419986952) (lf 86322065875085) (lf 86322065875085)) (node (lf 1630345) (lf 8560117989505461846028) (lf 1630345) (lf 1630345)) (lf 135805928259766) (lf 837769597188259894)) (node (node (lf 10847144912192706764806) (lf 860285396503117862) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 119860928987282) (lf 9002893894868871446548) (lf 119860928987282) (lf 119860928987282)) (lf 8658067521) (lf 702640710196887568)))) (node (node (node (node (lf 1106053) (lf 1080943082922737680) (lf 1106053) (lf 1106053)) (node (lf 12550791339) (lf 1004410480452206634) (lf 12550791339) (lf 12550791339)) (node (lf 104576584825608357357895706) (lf 6936804525309719674918) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3293449)) (node (node (lf 11476885643) (lf 100061195714600) (lf 11476885643) (lf 11476885643)) (node (lf 101717107957927) (lf 1004423676739420234) (lf 101717107957927) (lf 101717107957927)) (node (lf 1925283) (lf 9003056044246666379320) (lf 1925283) (lf 1925283)) (lf 3490145)) (node (node (lf 1237127) (lf 1135009369000935482) (lf 1237127) (lf 1237127)) (node (lf 1135012671898730652) (lf 8117414143935113560072) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 16040943791) (lf 107212853477404)) (node (node (lf 270363) (lf 1098983321566609416) (lf 270363) (lf 270363)) (node (lf 6241738821) (lf 8560199054298754662412) (lf 6241738821) (lf 6241738821)) (lf 16846119099) (lf 105564055715904))) (node (node (node (lf 73733) (lf 79172890951696) (lf 73733) (lf 73733)) (node (lf 16040452267) (lf 1004413779524010034) (lf 16040452267) (lf 16040452267)) (node (lf 53332555816989) (lf 8560280133385698639910) (lf 53332555816989) (lf 53332555816989)) (lf 3309861)) (node (node (lf 5301985295) (lf 6443139112) (lf 5301985295) (lf 5301985295)) (node (lf 66524816023607) (lf 127558314983528) (lf 66524816023607) (lf 66524816023607)) (node (lf 16443547845) (lf 9002956967253887303740) (lf 16443547845) (lf 16443547845)) (lf 3252619)) (node (node (lf 12416458889) (lf 113256140800078) (lf 12416458889) (lf 12416458889)) (node (lf 141300197728441) (lf 990866692060708872) (lf 141300197728441) (lf 141300197728441)) (lf 16443662547) (lf 13087014952)) (node (node (lf 1826967) (lf 1004423672578670604) (lf 1826967) (lf 1826967)) (node (lf 1695823) (lf 9002758786880050085908) (lf 1695823) (lf 1695823)) (lf 1153060609606779068) (lf 1135020368882270286))) (node (node (node (lf 1543577607) (lf 819740897712701468) (lf 1543577607) (lf 1543577607)) (node (lf 63225878470707) (lf 105015709368376) (lf 63225878470707) (lf 63225878470707)) (node (lf 8389369885) (lf 8117450195821876772914) (lf 8389369885) (lf 8389369885)) (lf 3350935)) (node (node (lf 9731940489) (lf 864793387331960884) (lf 9731940489) (lf 9731940489)) (node (lf 102816351084699) (lf 6124985639985762959368) (lf 102816351084699) (lf 102816351084699)) (node (lf 1908841) (lf 9003002007648207601732) (lf 1908841) (lf 1908841)) (lf 734172510832263184)) (node (node (lf 14698111123) (lf 1135039055815114836) (lf 14698111123) (lf 14698111123)) (node (lf 5704818693) (lf 8560036924712169029644) (lf 5704818693) (lf 5704818693)) (lf 138554908754148) (lf 1135002774548742190)) (node (node (lf 1400995) (lf 1004410478975811604) (lf 1400995) (lf 1400995)) (node (lf 925793) (lf 9002839851673342902292) (lf 925793) (lf 925793)) (lf 2056383) (lf 1135026965952036954))) (node (node (node (lf 9740061023700435124228) (lf 85769960718364) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3557187605) (lf 945863686705791044) (lf 3557187605) (lf 3557187605)) (node (lf 843877) (lf 9002857885863061717048) (lf 843877) (lf 843877)) (lf 3342663)) (node (node (lf 7748434236364146507923) (lf 119853210615860) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35738221977629) (lf 747672312182259720) (lf 35738221977629) (lf 35738221977629)) (node (lf 16846250187) (lf 990907373990936658) (lf 16846250187) (lf 16846250187)) (lf 1080953530431176720)) (node (node (lf 121508719730843) (lf 1004400582565707784) (lf 121508719730843) (lf 121508719730843)) (node (lf 1908873) (lf 7453331359479384997900) (lf 1908873) (lf 1908873)) (lf 13872496543863466164280) (lf 981884785264377910)) (node (node (lf 1035927981531652258) (lf 860290894061338662) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 51132995625029) (lf 909808495837659156) (lf 51132995625029) (lf 51132995625029)) (lf 8657969249) (lf 79168327188496)))) (node (node (node (node (lf 1597573) (lf 7600923328666862616592) (lf 1597573) (lf 1597573)) (node (lf 15772115115) (lf 945860936517435434) (lf 15772115115) (lf 15772115115)) (node (lf 121510733373595) (lf 828753598149492774) (lf 121510733373595) (lf 121510733373595)) (lf 3227925)) (node (node (lf 1140957189) (lf 864793387331960872) (lf 1140957189) (lf 1140957189)) (node (lf 135802102669479) (lf 122609103372362) (lf 135802102669479) (lf 135802102669479)) (node (lf 1876069) (lf 8117450201319434911804) (lf 1876069) (lf 1876069)) (lf 3260771)) (node (node (lf 10134659209) (lf 105559559405632) (lf 10134659209) (lf 10134659209)) (node (lf 516143) (lf 7305793433487435923464) (lf 516143) (lf 516143)) (lf 1974385) (lf 95668450738216)) (node (node (lf 86441664369572614215221262) (lf 860278797688422412) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 6241738765) (lf 945832894810177548) (lf 6241738765) (lf 6241738765)) (lf 114852675792889672658419772) (lf 1080969474624847936))) (node (node (node (lf 172037) (lf 79172891050000) (lf 172037) (lf 172037)) (node (lf 8781505959233624260750) (lf 105015306715186) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8389369947) (lf 1098969576329019430) (lf 8389369947) (lf 8389369947)) (lf 3244331)) (node (node (lf 13892722831) (lf 6443155496) (lf 13892722831) (lf 13892722831)) (node (lf 66524279119913) (lf 5460866824533992112136) (lf 66524279119913) (lf 66524279119913)) (node (lf 7047274567) (lf 1044938474891575356) (lf 7047274567) (lf 7047274567)) (lf 3506553)) (node (node (lf 828750302433935496) (lf 113256140816462) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 9445602264933595545760) (lf 1098953083654602760) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 16846315731) (lf 95668450787374)) (node (node (lf 2214830097) (lf 122604942622732) (lf 2214830097) (lf 2214830097)) (node (lf 131405532684431) (lf 7305712375291212873748) (lf 131405532684431) (lf 131405532684431)) (lf 1007735) (lf 13087014996))) (node (node (node (lf 9597689991) (lf 85768349843484) (lf 9597689991) (lf 9597689991)) (node (lf 133603213631667) (lf 882810542942093372) (lf 133603213631667) (lf 133603213631667)) (node (lf 138553297944732) (lf 9002902918560800620594) (lf 138553297944732) (lf 138553297944732)) (lf 3506497)) (node (node (lf 3422724115) (lf 927847081589604404) (lf 3422724115) (lf 3422724115)) (node (lf 7010609527555859234970) (lf 7231790284410349322248) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 13282160193960349040680) (lf 8117477228414757322822) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 819744752043212816)) (node (node (lf 1286173) (lf 1135026961187078234) (lf 1286173) (lf 1286173)) (node (lf 12027736550504384708614) (lf 7231925394598193938444) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 138554908754148) (lf 105564055535668)) (node (node (lf 1315106070263562244) (lf 945860935041040404) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 1728595) (lf 8560136008302017871892) (lf 1728595) (lf 1728595)) (lf 1958111) (lf 13087211616))) (node (node (node (lf 1122437) (lf 1080949679992864796) (lf 1122437) (lf 1122437)) (node (lf 33538930286613) (lf 1044957722250641476) (lf 33538930286613) (lf 33538930286613)) (node (lf 13060808272824844976194) (lf 8560172056890246201400) (lf 13060808272824844976194) (lf 13060808272824844976194)) (lf 3408215)) (node (node (lf 46732801122309) (lf 138546787385396) (lf 46732801122309) (lf 46732801122309)) (node (lf 11658900734477227950108) (lf 7231925392399170682888) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 7584194667) (lf 9003056064037875679324) (lf 7584194667) (lf 7584194667)) (lf 1134996725959720976)) (node (node (lf 121506840682637) (lf 882810539452432392) (lf 121506840682637) (lf 121506840682637)) (node (lf 58829174300683) (lf 846753703007846412) (lf 58829174300683) (lf 58829174300683)) (lf 8389615723) (lf 100066497855542)) (node (node (lf 3825541159) (lf 1004411579695415334) (lf 3825541159) (lf 3825541159)) (node (lf 46734814781461) (lf 9002956945263654748180) (lf 46734814781461) (lf 46734814781461)) (lf 17249050817) (lf 927820693310341136)))) (node (node (node (node (lf 1597575) (lf 927820693713305616) (lf 1597575) (lf 1597575)) (node (lf 1400973) (lf 1098983323848310826) (lf 1400973) (lf 1400973)) (node (lf 8191345281055680184474) (lf 8560136018197622521894) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3391773)) (node (node (lf 10537246859) (lf 105558753935400) (lf 10537246859) (lf 10537246859)) (node (lf 9076653869361651925142) (lf 115461539594322) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7852630117) (lf 8117459208518689669180) (lf 7852630117) (lf 7852630117)) (lf 3211625)) (node (node (lf 1237129) (lf 105559559422016) (lf 1237129) (lf 1237129)) (node (lf 1564847) (lf 8560172030501967134728) (lf 1564847) (lf 1564847)) (lf 17248952553) (lf 102265520603176)) (node (node (lf 1564833) (lf 1004403881369075724) (lf 1564833) (lf 1564833)) (node (lf 565261) (lf 1044912086612508684) (lf 565261) (lf 565261)) (lf 139105067245757) (lf 113262784577614))) (node (node (node (lf 10000343173) (lf 85765396955164) (lf 10000343173) (lf 10000343173)) (node (lf 16174817455) (lf 860290895269298232) (lf 16174817455) (lf 16174817455)) (node (lf 68725987057749) (lf 8560199070791429079082) (lf 68725987057749) (lf 68725987057749)) (lf 3227955)) (node (node (lf 13892706439) (lf 138546787581992) (lf 13892706439) (lf 13892706439)) (node (lf 1531963) (lf 6936606350433440595976) (lf 1531963) (lf 1531963)) (node (lf 16577798375) (lf 909834884116725828) (lf 16577798375) (lf 16577798375)) (lf 3375485)) (node (node (lf 3959660571) (lf 1080977168320561230) (lf 3959660571) (lf 3959660571)) (node (lf 614467) (lf 7231790286609372577804) (lf 614467) (lf 614467)) (lf 66528306159701) (lf 864786796906020910)) (node (node (lf 6509830161) (lf 1004393986301149204) (lf 6509830161) (lf 6509830161)) (node (lf 1071978770998018190) (lf 801722104780570644) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 2105595) (lf 138551552344148))) (node (node (node (lf 11208351879) (lf 9297996768450533867548) (lf 11208351879) (lf 11208351879)) (node (lf 1089971177395601554) (lf 1004418178241675324) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1826911) (lf 9003056040948131495986) (lf 1826911) (lf 1826911)) (lf 3195205)) (node (node (lf 10403094675) (lf 113255335444532) (lf 10403094675) (lf 10403094675)) (node (lf 9224227823600260169882) (lf 666607518889443336) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16175145189) (lf 8117513259410799607882) (lf 16175145189) (lf 16175145189)) (lf 878307490117713936)) (node (node (lf 85837127663781805736280084) (lf 122608834625599) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1035941177349128326) (lf 9002812825677532119052) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 8121147447) (lf 10939531316)) (node (node (lf 25841275035655) (lf 122605479493652) (lf 25841275035655) (lf 25841275035655)) (node (lf 63228026216531) (lf 7748515297854340235284) (lf 63228026216531) (lf 63228026216531)) (lf 2105473) (lf 1135039058432458864))) (node (node (node (lf 5033271307) (lf 105557411659816) (lf 5033271307) (lf 5033271307)) (node (lf 4094074901) (lf 1099000917779185732) (lf 4094074901) (lf 4094074901)) (node (lf 1876163) (lf 9002902921859335503928) (lf 1876163) (lf 1876163)) (lf 3391835)) (node (node (lf 83418980840616371454885892) (lf 864791192066850870) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 139101174472891) (lf 7231952413996934955016) (lf 139101174472891) (lf 139101174472891)) (lf 7584211023) (lf 89620667072540)) (node (node (lf 121508719730837) (lf 909832137216704520) (lf 121508719730837) (lf 121508719730837)) (node (lf 981897982089117834) (lf 8117450174931155845132) (lf 981897982089117834) (lf 981897982089117834)) (lf 16980599027) (lf 102265520914490)) (node (node (lf 57727112241161) (lf 1004423674323501094) (lf 57727112241161) (lf 57727112241161)) (node (lf 64327672045589) (lf 1098959680724369428) (lf 64327672045589) (lf 64327672045589)) (lf 3187075) (lf 79172890591248))))) (node (node (node (node (node (lf 90119) (lf 927820693310439440) (lf 90119) (lf 90119)) (node (lf 32438747488267) (lf 1098983323579875366) (lf 32438747488267) (lf 32438747488267)) (node (lf 1794139) (lf 8560090982201348735014) (lf 1794139) (lf 1794139)) (lf 3326211)) (node (node (lf 13624254603) (lf 138546787024936) (lf 13624254603) (lf 13624254603)) (node (lf 31339772796967) (lf 122608834936902) (lf 31339772796967) (lf 31339772796967)) (node (lf 1892515) (lf 990893080339775544) (lf 1892515) (lf 1892515)) (lf 3375457)) (node (node (lf 1237015) (lf 864793389479493690) (lf 1237015) (lf 1237015)) (node (lf 16980123837) (lf 828737105475076104) (lf 16980123837) (lf 16980123837)) (lf 16175194319) (lf 89620667334684)) (node (node (lf 8117414157133615939724) (lf 1004423672310235144) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 761931) (lf 8560181039900245147660) (lf 761931) (lf 761931)) (lf 16846315707) (lf 1135014320964337722))) (node (node (node (lf 7158066364012550996100) (lf 927820696129224720) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11142328850567594819598) (lf 1004410480989077554) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 53332555817045) (lf 9002893904764476096550) (lf 53332555817045) (lf 53332555817045)) (lf 3195173)) (node (node (lf 702640716170477700) (lf 1135012667535654952) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 31339772813353) (lf 122610311331932) (lf 31339772813353) (lf 31339772813353)) (node (lf 827461) (lf 9002920938456868274236) (lf 827461) (lf 827461)) (lf 3539313)) (node (node (lf 12416360585) (lf 1135012667535917120) (lf 12416360585) (lf 12416360585)) (node (lf 11806492703664705601568) (lf 8117513223126915891208) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 7718199347) (lf 13086933032)) (node (node (lf 1826971) (lf 945860934504169484) (lf 1826971) (lf 1826971)) (node (lf 6241689613) (lf 7748380189865518874644) (lf 6241689613) (lf 6241689613)) (lf 139104664395965) (lf 1080977171206242382))) (node (node (node (lf 882786900221427845) (lf 1080949679992406044) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 131954281660560) (lf 1004413779926663224) (lf 131954281660560) (lf 131954281660560)) (node (lf 8389369941) (lf 8117414167024857743410) (lf 8389369941) (lf 8389369941)) (lf 3359035)) (node (node (lf 1140957193) (lf 837769590141796404) (lf 1140957193) (lf 1140957193)) (node (lf 103916399648939) (lf 8559919828922833928200) (lf 103916399648939) (lf 103916399648939)) (node (lf 16577781959) (lf 9002956971651933814852) (lf 16577781959) (lf 16577781959)) (lf 3383707)) (node (node (lf 12550643867) (lf 131948912312404) (lf 12550643867) (lf 12550643867)) (node (lf 1728707) (lf 9002677717688710758412) (lf 1728707) (lf 1728707)) (lf 112434676557187077582389300) (lf 1080959579020197934)) (node (node (lf 1319057) (lf 1004403881905946644) (lf 1319057) (lf 1319057)) (node (lf 7584096335) (lf 7748461254658811691028) (lf 7584096335) (lf 7584096335)) (lf 2056439) (lf 119859854442586))) (node (node (node (lf 1122313) (lf 981870486714220572) (lf 1122313) (lf 1122313)) (node (lf 4094074931) (lf 891820491177246788) (lf 4094074931) (lf 4094074931)) (node (lf 1827035) (lf 8117414170323392626744) (lf 1827035) (lf 1827035)) (lf 3162439)) (node (node (lf 12013756563) (lf 131948912214068) (lf 12013756563) (lf 12013756563)) (node (lf 33539064504349) (lf 7231871349203642138632) (lf 33539064504349) (lf 33539064504349)) (node (lf 7181262891) (lf 9003002010946742485066) (lf 7181262891) (lf 7181262891)) (lf 981891930814890000)) (node (node (lf 103914386186389) (lf 1004393985495842824) (lf 103914386186389) (lf 103914386186389)) (node (lf 1908933) (lf 828739304498331660) (lf 1908933) (lf 1908933)) (lf 66528306077753) (lf 864791194952532022)) (node (node (lf 100617059360903) (lf 1004400584578973734) (lf 100617059360903) (lf 100617059360903)) (node (lf 133055068520594) (lf 891794097328144404) (lf 133055068520594) (lf 133055068520594)) (lf 8658034801) (lf 7084252365015470014480)))) (node (node (node (node (lf 1138821) (lf 79172890689552) (lf 1138821) (lf 1138821)) (node (lf 11745452171) (lf 1004411579963850794) (lf 11745452171) (lf 11745452171)) (node (lf 121510733439179) (lf 7231952430489609371686) (lf 121510733439179) (lf 121510733439179)) (lf 3326217)) (node (node (lf 13624369291) (lf 100062001020968) (lf 13624369291) (lf 13624369291)) (node (lf 101717107957911) (lf 1044946177043005514) (lf 101717107957911) (lf 101717107957911)) (node (lf 1990851) (lf 1098979471933669432) (lf 1990851) (lf 1990851)) (lf 3514795)) (node (node (lf 1499287) (lf 1135009369001033786) (lf 1499287) (lf 1499287)) (node (lf 532543) (lf 8560136001704948105224) (lf 532543) (lf 532543)) (lf 16040911055) (lf 1080953531236483100)) (node (node (lf 270359) (lf 1099000913752653832) (lf 270359) (lf 270359)) (node (lf 7315480645) (lf 909804097791148044) (lf 7315480645) (lf 7315480645)) (lf 2072701) (lf 981890282822516800))) (node (node (node (lf 4630585349) (lf 1134986279256752144) (lf 4630585349) (lf 4630585349)) (node (lf 11745419407) (lf 1004418177570586674) (lf 11745419407) (lf 11745419407)) (node (lf 6241869909) (lf 9003001991155533185062) (lf 6241869909) (lf 6241869909)) (lf 3326245)) (node (node (lf 9731956875) (lf 131948912214056) (lf 9731956875) (lf 9731956875)) (node (lf 66524279136297) (lf 1099005865245966440) (lf 66524279136297) (lf 66524279136297)) (node (lf 134155989721284) (lf 8560280145480326545468) (lf 134155989721284) (lf 134155989721284)) (lf 3375481)) (node (node (lf 1319049) (lf 1080977167783460942) (lf 1319049) (lf 1319049)) (node (lf 17248559293) (lf 9003001974662858768392) (lf 17248559293) (lf 17248559293)) (lf 16443662515) (lf 131952334995496)) (node (node (lf 1564815) (lf 1044940126306500620) (lf 1564815) (lf 1564815)) (node (lf 5302214727) (lf 6789203541226405904404) (lf 5302214727) (lf 5302214727)) (lf 1139548161054572732) (lf 13086933076))) (node (node (node (lf 2617319431) (lf 837755296490618908) (lf 2617319431) (lf 2617319431)) (node (lf 11289920813158069854226) (lf 122607895412792) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 139103053766813) (lf 882803390747803698) (lf 139103053766813) (lf 139103053766813)) (lf 3375425)) (node (node (lf 10805715085) (lf 102260219002932) (lf 10805715085) (lf 10805715085)) (node (lf 138001260109995) (lf 6567707497755597504520) (lf 138001260109995) (lf 138001260109995)) (node (lf 62129454243881) (lf 1044942872938086468) (lf 62129454243881) (lf 62129454243881)) (lf 89619861667856)) (node (node (lf 12550627467) (lf 138546787582036) (lf 12550627467) (lf 12550627467)) (node (lf 11953940565910645915652) (lf 9002758782482003574796) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 138554908754148) (lf 100066497314868)) (node (node (lf 1466531) (lf 1004411578487455764) (lf 1466531) (lf 1466531)) (node (lf 794641) (lf 7231970434992514236436) (lf 794641) (lf 794641)) (lf 2023663) (lf 131952334995552))) (node (node (node (lf 1188972292462395396) (lf 1134992876326518812) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 7852171315) (lf 1004418178778546244) (lf 7852171315) (lf 7852171315)) (node (lf 876647) (lf 7453367412465659838520) (lf 876647) (lf 876647)) (lf 3162451)) (node (node (lf 1220629) (lf 1135026961187029044) (lf 1220629) (lf 1220629)) (node (lf 68723839311925) (lf 9002758780282980319240) (lf 68723839311925) (lf 68723839311925)) (node (lf 16846250155) (lf 9003002015344788996178) (lf 16846250155) (lf 16846250155)) (lf 1080971122617221136)) (node (node (lf 88521223348365) (lf 860288693024784392) (lf 88521223348365) (lf 88521223348365)) (node (lf 127556637982856) (lf 7748479264659274694668) (lf 127556637982856) (lf 127556637982856)) (lf 13872528070710259417144) (lf 100066497658934)) (node (node (lf 1035923583015338118) (lf 1004406082137194534) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 64327672045651) (lf 9002920916466635718676) (lf 64327672045651) (lf 64327672045651)) (lf 8657969217) (lf 819734300642836496)))) (node (node (node (node (lf 1138823) (lf 864770299735310352) (lf 1138823) (lf 1138823)) (node (lf 15771984011) (lf 990896932791222314) (lf 15771984011) (lf 15771984011)) (node (lf 138003542139035) (lf 9002839861568947552294) (lf 138003542139035) (lf 138003542139035)) (lf 3277077)) (node (node (lf 9887580933094851559428) (lf 102261024309288) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 135801968418983) (lf 1098989372571549770) (lf 135801968418983) (lf 135801968418983)) (node (lf 7315726437) (lf 8560172059089269456956) (lf 7315726437) (lf 7315726437)) (lf 3309923)) (node (node (lf 12416376981) (lf 1080969471202066496) (lf 12416376981) (lf 12416376981)) (node (lf 1581247) (lf 7453367386077380771848) (lf 1581247) (lf 1581247)) (lf 7584194665) (lf 10939170856)) (node (node (lf 1319067) (lf 1004393985764278284) (lf 1319067) (lf 1319067)) (node (lf 7315480589) (lf 9002956940865608237068) (lf 7315480589) (lf 7315480589)) (lf 114852675792889672658288700) (lf 1080971125838446656))) (node (node (node (lf 4630683653) (lf 1134986279256850448) (lf 4630683653) (lf 4630683653)) (node (lf 1581231) (lf 122607492759602) (lf 1581231) (lf 1581231)) (node (lf 6241869853) (lf 9002812842170206535722) (lf 6241869853) (lf 6241869853)) (lf 3309867)) (node (node (lf 11745222795) (lf 131948912312360) (lf 11745222795) (lf 11745222795)) (node (lf 66524816023593) (lf 6124949611188743929864) (lf 66524816023593) (lf 66524816023593)) (node (lf 7047274535) (lf 9003056046445689634876) (lf 7047274535) (lf 7047274535)) (lf 3539321)) (node (node (lf 1269787) (lf 1080977167783559246) (lf 1269787) (lf 1269787)) (node (lf 1597507) (lf 6124985642184786214924) (lf 1597507) (lf 1597507)) (lf 16846315699) (lf 107214061076526)) (node (node (lf 4362346525) (lf 1098983321835044876) (lf 4362346525) (lf 4362346525)) (node (lf 1071978770998051014) (lf 7453286327881157722132) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 1007727) (lf 131954482479188))) (node (node (node (lf 10134560903) (lf 1134992876326256668) (lf 10134560903) (lf 10134560903)) (node (lf 133602945163411) (lf 1004410481660166204) (lf 133602945163411) (lf 133602945163411)) (node (lf 138553297944732) (lf 9002956961756329164850) (lf 138553297944732) (lf 138553297944732)) (lf 3522881)) (node (node (lf 5570207763) (lf 105558753935412) (lf 5570207763) (lf 5570207763)) (node (lf 9224227824150620029098) (lf 7748299118475156291592) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 13282196222757368004648) (lf 990900776921169990) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 837759150552727568)) (node (node (lf 33537050976269) (lf 131949449314400) (lf 33537050976269) (lf 33537050976269)) (node (lf 15503843527) (lf 7453286323483111211020) (lf 15503843527) (lf 15503843527)) (lf 16913440996) (lf 13086916660)) (node (node (lf 160535408967684) (lf 1004418175557320724) (lf 160535408967684) (lf 160535408967684)) (node (lf 50033618231379) (lf 846758101054357524) (lf 50033618231379) (lf 50033618231379)) (lf 1958079) (lf 138549404860512))) (node (node (node (lf 1187977) (lf 1134992876326617116) (lf 1187977) (lf 1187977)) (node (lf 64325524332597) (lf 107764958199876) (lf 64325524332597) (lf 64325524332597)) (node (lf 1892581) (lf 882806689282687032) (lf 1892581) (lf 1892581)) (lf 3424599)) (node (node (lf 10182836931262867980292) (lf 131949449314356) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11658900736126696718364) (lf 8117369107938839773192) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 8389533805) (lf 1098999263142969436) (lf 8389533805) (lf 8389533805)) (lf 89620666974236)) (node (node (lf 121508719763613) (lf 1004410478170505224) (lf 121508719763613) (lf 121508719763613)) (node (lf 58829979607051) (lf 9002857861673805905932) (lf 58829979607051) (lf 58829979607051)) (lf 8389615707) (lf 1135007172595253302)) (node (node (lf 2751782921) (lf 1004413778718703654) (lf 2751782921) (lf 2751782921)) (node (lf 64327135158293) (lf 9003001981259928535060) (lf 64327135158293) (lf 64327135158293)) (lf 17248952513) (lf 79170474672144)))) (node (node (node (node (lf 1204363) (lf 927820693847523344) (lf 1204363) (lf 1204363)) (node (lf 1548429) (lf 1099000916034355242) (lf 1548429) (lf 1548429)) (node (lf 9224371956933029675162) (lf 846767996659007526) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3490077)) (node (node (lf 86321394720901) (lf 105558888153128) (lf 86321394720901) (lf 86321394720901)) (node (lf 9076653869361651826838) (lf 122609640243282) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7315693637) (lf 9002902924058358759484) (lf 7315693637) (lf 7315693637)) (lf 3309929)) (node (node (lf 1515671) (lf 981890278326222912) (lf 1515671) (lf 1515671)) (node (lf 1581121) (lf 882780301003620360) (lf 1581121) (lf 1581121)) (lf 140753663541480) (lf 107214866432040)) (node (node (lf 1826977) (lf 882810539720867852) (lf 1826977) (lf 1826977)) (node (lf 893021) (lf 9003056020057410568204) (lf 893021) (lf 893021)) (lf 139105067049149) (lf 113262784593998))) (node (node (node (lf 13221568645) (lf 819740897712603164) (lf 13221568645) (lf 13221568645)) (node (lf 1581201) (lf 1004406083345154104) (lf 1581201) (lf 1581201)) (node (lf 53332555767837) (lf 9003001993354556440618) (lf 53332555767837) (lf 53332555767837)) (lf 3277107)) (node (node (lf 13892968591) (lf 837765192095268910) (lf 13892968591) (lf 13892968591)) (node (lf 33539064487979) (lf 7231754255613330292744) (lf 33539064487979) (lf 33539064487979)) (node (lf 15638257863) (lf 9002920942854914785348) (lf 15638257863) (lf 15638257863)) (lf 3391869)) (node (node (lf 6107144219) (lf 119853210615892) (lf 6107144219) (lf 6107144219)) (node (lf 680003) (lf 7453151215494289850380) (lf 680003) (lf 680003)) (lf 68727597867093) (lf 95668451049518)) (node (node (lf 6510092321) (lf 860280997248581652) (lf 6510092321) (lf 6510092321)) (node (lf 8781650092016033906830) (lf 9002812830075578630164) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 2105591) (lf 13087014998))) (node (node (node (lf 13355835527) (lf 864776895999770652) (lf 13355835527) (lf 13355835527)) (node (lf 1089973376418857106) (lf 1004423675799896124) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 794719) (lf 1098976173398786098) (lf 794719) (lf 794719)) (lf 3227973)) (node (node (lf 12013707411) (lf 113256140750900) (lf 12013707411) (lf 12013707411)) (node (lf 1548349) (lf 9002677715489687502856) (lf 1548349) (lf 1548349)) (node (lf 131957033582820) (lf 945866979670638666) (lf 131957033582820) (lf 131957033582820)) (lf 927831143100301328)) (node (node (lf 85837127663781805736280076) (lf 1004379691844468744) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1630405) (lf 7231952416195958210572) (lf 1630405) (lf 1630405)) (lf 7986667575) (lf 131952334995508)) (node (node (lf 30239724199943) (lf 1098983322371915796) (lf 30239724199943) (lf 30239724199943)) (node (lf 102158438002440724053245970) (lf 8117450179329202356244) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 8658067577) (lf 138549404860536))) (node (node (node (lf 5033517067) (lf 113254932578344) (lf 5033517067) (lf 5033517067)) (node (lf 7852236853) (lf 1004413780866187334) (lf 7852236853) (lf 7852236853)) (node (lf 1876131) (lf 909828287046959160) (lf 1876131) (lf 1876131)) (lf 3440987)) (node (node (lf 10182981059645553156100) (lf 927841584434233398) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 12685107357) (lf 7453313342881852227592) (lf 12685107357) (lf 12685107357)) (lf 7584210991) (lf 819744752848519196)) (node (node (lf 121508719730829) (lf 1004413776705437704) (lf 121508719730829) (lf 121508719730829)) (node (lf 1053955576127045770) (lf 8560172032700990390284) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 16980599019) (lf 107214866743354)) (node (node (lf 3825541129) (lf 1044940128051331110) (lf 3825541129) (lf 3825541129)) (node (lf 64327135043605) (lf 6567806593440074252326) (lf 64327135043605) (lf 64327135043605)) (lf 3195139) (lf 1134986279256391696))))))
set_option maxRecDepth 524288 in
private def p20747 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x118c201440588c610121f0c33f07c137b622f846a9a0f06fc6834dcb8632372a693c4671a4d36a618b8da89b67072c6d94d01868234026dec1cd1b7936ae18c8daa9b6b0d1c6da4d6d899635b26abc5f11aad364e2738d929ad30d146b44d6b868a35aa1f5c53907d535761a28d5c9a7b128469e4d2f839e34ba6aac3111aa9358e1a28d629a63010c6984d17889e345a11ac31d04690efe23483be9bd70d14680441b88ce106a1c1c34507050df61a2837c86f70d141bd4557839e155a1dcc46907710ede23483b6877b11a41de429b86360a6a14fc31b053d0a8618d82a087c70d1c1f142dd86320b7216bc31905ad0b5618c82d483e3072c0f841ed839607b20f9c1cb03e523f60e688fc84b3073c12c425d839e09721f2c34707c907ae0e581ea85330c6c14c429d86360a72130c1cf04c1096e0e7825a84bf073c12f4219839a08621aec34306b90dfe1a2837e87030d141c043e9868e0fa219ac3170669108e2338422883f119c20f441d88ce1072210c4670841343e1a28d0e81770d0c05d4db1868e36c20c5c1cf031534960e58d249bd3011468e4de78952153a6f2c1670365378e01b834e9bc3035c6e14ddf8906153a33cc6450d1e19e2321c6b30c85377610682d49bb7051c0c045498a921aae1a786630d5530ae06a8dc2974f2e9c61546198d0a186407f4dd99b1a1aaa6ebc05d016e07ba05dc06309960d7205bc0bb016e009a1a7c339069d3756242801d03dd341e22f85f108d5308e0a78d0687cf0d1c1f34ba79baa2e9c1ff8c229bab0fdc1f98ba49ba704f40ae4dd187ee3302661c3ff07ee330a33ac151015e06ca0c7c5e908c6373c1eb867b0cfa1b1c36086870cea11ac0c784029b7f06fc6df4dcf828215ec1eb840a9b9b071c09a4dcb8b060b5a38fc31b021e0a62345c68b0d631acc35846f98df21c8c396871f05c636fa6e4c4c109bd2e461c783a91721371e5fb8ccd07ea33ba6e2c5bf0b8e16a26e1c339006e03ec6c3834e87cf14e41f34dc18be616aa615cbad18560fd46134cad93c22a8c1fa8a7c96df2f6465683f519350f9e07583e696772dbc59d83f516d536fe22f85f108d635641934dbd868a13c424942d986320b626ddc197034204d26dcc19f035a04d26dbc1c1034206126dac0e107d136ce02c81f09b63119c1f144c9899213142ed4daf838204d26d6c34701c20f9a6d5c58305b1140e2f985029b5317d419a4da7868e0f9a26bc4b500a2135c037869f8d3e1836342860c9b4b043c14f4da3839613040f64da18156089a16dc31905b5367e18c858305b5366e0a381869b33177c2a085968a23126426b450d8a221434249407b80f6082a1c6cd99071a2df41c78b9a871b36646cd838d1701367624c834e9b370e4c6cccb8f17160e945bc4d97873a0e2c65c45e18bc2165a6cac3950722332a6c9c07f0415198e34286629b23035c01a828307ee34b46c7cd2901f5363634286189b17147428d85da9b13169c2a84d878cca186e326861a9b0b0e941d38ac89b07360c1fe83f11651360e59383f7165d34562658d149b0303cc0ae4d7f8bea16b26bec5e5064916c6051809d0b6201740134d7b8942139403d8d3d041218cc3124d79868611a41ae463b8d7218ea6bbc1c71aeb02d40684d7383fe07dc6074d71894a128466943eb81d60faa144c313051135be305865c9aaf0c3c6ab4d6d851a34526b5c08706f935a60a4814506f9359e32786398d8e18e26b2c19d035e034230ec6c10c3915f62bf857d092507be0e581ee9ac7021c1bf4d15839634526b0c4a909bd357e2c0844f0b590eee23480bf0775357604383809ab7113c18585ae9ab31954346c68f0d19355e0df83289aab15ec0a082c29aa70c642c585038a06176a0c5c53901d609720c4c189032e062a6a8c49b03a9353e0fb8d4d83a6352e03686bb8c4e182e35d860a9a93037c6a3c04102f204126a2c05100dd350e312865b0d3607541a7854309ad35062f985a89a7f080c0e94d3d8066075a69dc27f03ad1a8e35686a29a7309fc69bc5910a9534d625a8d338a2e1352698c48f08f60d42697c5370b1a097a07ec3f701ae03f2696c4a50506075a695c0fd1a5318ac30bc6a50c2d349e2c0841e9a470d146914d2589820a4c03081f09a4713c4048837e9a3f11bc26a40db81ba036c0d946319a3e18c21ddc5130775340e2348513077d16c60b2816f013a06cc06d8d028b5f16bc2de85b09a07072c053802702ca05bc6814d13839e344a690c469077519ae342866a8ccf0d041a845fd8bfa199a68fc6b90d3534761a08d1c8c671ae4319469d803e041231fc4b506a51806300869c8c07180c31f46698c0219a268ec4ad06a1346e06f81048c7b1ae431846358c7a1ab431a4111822604440134d19821a042c0134d178b02052420f4d1580c607c2193c30f064d23f6044822b0431155e06f825c8aa3155c23d8550912323f415982a50562224247ecd1511fa0a9c4524d1585520ad44454d1381be14bc12e4d11833206840c34d0f828a05241c04d0d87523242685c5c50b8605a40b981b29a13066c0d181869a0b09fc64442558396120c12a81f298833414620827b04c6312a683c5c50b7a084c16d4d0584e63412620cc411a0b09fc1338c44988331041378c6c9a0701840d94d0180860d4267fc041020933f6016803500662ad267dc1bf0649) (ReplayFast.packedGroup 6 0x7b2749c31b063a07aa514ce6b06360c74512896b945207ac01c805912d6080c748ce8703a53a3e18c831b063a3a3612d825909062abe00c81f295570c6418d8a7b13d22892547c31906362abc4f48a3292fb25f453989af95562a3c1d489ae951f3a341c78a8e810b021410c4e8d9cd6175c0d7831b063a07b424083bd1ac525f6746897d1cc625d24bec97d130b398c4c4497d871e25f4741898509ca3a3a4c2c38f12fa25e4293898492fb398c4be498586360c740f581ed1cc6005c24089810702103c1d2898492f30e3c19c8e910d2619a4735831b063a07ac0f68e630092005c240897912fa0dfc1d6863e9d2339ac18d831d096212d40f9805912f13a3e73189689d1b019c735836e9d0f00bc7434e8b8c7e01b41e584d49c0f00b47034e89805a074c743c0510c5a18340374e85805a0144304806e9d070c6418e8e8189e2024410c4e6d92ca0c6c18e8e6d08ee07b273fc02d04de354273ece1309a939ee27286909cf3369c73bc0110ccd39d62fd8e738c4a0752738c48106fd39b673689649cdf1aec0e946718ce218b2736c31b063a199c00681ea9cd70c6c18e84cb00c607ca733c31b063a368a732c31b063a0dec1be8481002e07ca694c017014d281e2078d5c940712b468049ff8a5a15324fcc03501f527c618c831b13db03ac29c8260800b1a8c27c400380060014105863504a127a6297825a91a70b8c469485789ca01ea308c6110c5121460bd8cfe8cf319e4145484f90a2213c172885682b3056442949e5806a26ee07d8d2903a9144625a851092cb0c6418d896513ca096c0c58e3b0a5e27e44dd8d91140d2596732831b062e2594503826f119221e44ca89e913c70adc407499586360c5c15d496586360c5c7338e65063621e44ca84a913fe080410189e9026625924cace6513c627b410f89950746280a4f1c31b062e232418c88c7033a069416f82bf05c6278c426821d0302280c4ca8463075227c2734c0fb0c2e18ac0eb4e29818638a2732ce6506360c5c40782bb13d20ab4157887c9ccb39944f2831b062e399e13182bb13d1399618c831b04b638ec29789bb0506281a731c31b063a398602c81ea9c0f381c0e94e178a6e385a72fc805079e236272ec02d03fe129413d8e5b80de396635d81d49caf054c2c6841e9a87178c6a14e55815e02c40134da19b420ca2729c13d0af20b0a6cfc3011b3d0a2e2af810905153946222815e9c9f129c1a74e4d8ab615aa6cbc143030103a66cb838c81cb03a407281b2906b1104221843b10dd209e72688350782209a726c3cf078a24e2725c319028e06ca717c0bd0a0e38ba498c14705b520b649883c9105920e6725895710720f2449e4e4b9c960f4c1e589389c9720d41e388269c93144c05f83bc9c8f38ec6204e21860638826cec1bf1b39390e7218835079a20e2722c1471b55390e1e783d112ad3906297855283cb013c0f24d2f8b8e34bc14e4e3f8532158412f4e3d8496355271dc0df04b1350e6f68d430b2d23de1a38345083923ce3008692901f23dc479880e8b17162c10ac21505b5386618c8e189c7300f402b80269c6f2c340fb8c1a91e70f3c4794e3586b20ee2719c1f7183d38c623c84890aa538961098e249c5f0d641de4e2d8952154a193c32702be38ae30f86549c5314541234e279c0e0d3a712c253004d388e0a18145004d38860a38d9e9c3f12b42a94e1d8b7e171c2d64e1b8432088270cc58705b2385e29985da9c2b07146cd4e138c02189a708c4ef0431383e2c582da9bbb0bc46ee4e0d8b920b6a705c6970ca137de0818df69c130754703c62f0cc938160d4813486e315ec1b8840c9c07044414f4e018b1a108a6ffc0a10136009a6fec10f053937ee02080a69bf305042064df78202009a6fac4c11be701640f74df18a12147a6f7c4c103dd37762f283269baf068c0684d7780ee35da6e7c1b71b4923de47b83cd11e536962f783269b43184c32a4d9d8be20c9a6cac61d0d1237b26bec58108411a9e32b86a6901f090c4074d4f8a02089a205c5770815350e34b868880af015402b81b29a7318143104d2d81de04d267dc50707791b26283851e8d8f178c2228dec8d8303ac29c825e8d7f003400c81048b6301042d846b98946350a0c7c55b031d1ace18d8da48d5b00b46a746a98396375a235c5e908d51a962528d388d330c646ee467588ce19d2347c4611b9d1a161cb8d948aff00bc6ce45038afe140a1a8c34506a11a0618a8da0861f0c3c6be463f867618fa1aac0351a590ca61878328844b0c54112431386760d52145c3130515089e18a82268cb30c3c67d4325861e0c92191c30f06450c86187832087bf0cfc1ef435386760d4a206c4610819195e32c86568c93196432441958d1e0652339c68f0ce5187e347861e8c9b1a3c34046138d1e184a005c64d001518be326862e8c1f193430746058d0a1812338c6850ce119de35986768d2f1b0435f467d8d8219f233dc6c70cf5191e36386468c831b1c32046958d4a1aa2325c6ad0c95184635686108d231ae434845fb8d7217ea337c6b90cdd16ee36485ba88eb1a5423a46938d2611d2348c69108e9188e34c84748c431a5c23a41958c460652303c6210329002e303800a8c0b181400545ff8bfe002a2fdc5fb001534ee24e8d3a88c7011433342c386220b0a162c3110589102e230840a8807)) (q (ReplayFast.packedGroup 6 0x99c4fb8a47145a0a3468949e99406067c0d384671bd227a254bc0c7075e2a4440e4a1d8a46287407e4a9388ce0f946d88019090635e2548c46708d2207c1eb88208c0f19dc303405b80b635e2547c2711b852a162e585c308ce1144229817f0b5529ee23d8e76936326c45488389155929de06383af1041295624483e89363119c2348a551ad626c253ac2b9066929ce2338469012213c41c14a6781be2986297825e94ab2ab41d48a3514e929462d38454949b119c2294a3588ce11a41be837b001e11e433345959c161652519c46713b528766ec854a943314bc2aa4a178b96170c0be8de90b55254e6c380f892a317542e1851e9267119c234895112a60f1c4994a158bde0c8a508ce6f00e1282e332860f1a89038623380e0940f0ffc1fa89b9135227c62968db093d3060422940e181c20f924edc34707d5275614181d493a3268c05d8996938721bc2158866937f16340a982da936f03946d349ab832e375a12ac28d04aa09724d3c26f05062b3a4cfc5cf0a3d266e2c0841a933309f40ab8d2b03ad26462788380931b125c69a8e1303a525d611481ee92df04c408f81b292d711440a4845a9203114422d88cb8292108a004c00900dd231e2c7815508b1230e25a805106a5230625a8900917f0a340f8484d8b0616aa0f2c4b703c91ade146825c8ce319c41aa4623802e0dfa17ac1d705ea192c3144619806600b455f43278426053c16a41df81b2099c12881df03ad093671384a70072074a07fc4a70072075a042c5eb064a195c2b54079810a01e407f4207894a14940ea824f03bf18ec31240ff843e267a03cc085043e264410380ff1336077c4cc80d504da129c01c833906e60c6418d831d1196233c461824d03b60754312862f00f1077e06a826d040e0dcc18c831b063a232c46781df1185081e1fd83ff135636244db41e1836e0c9a0efc207094e00e419c81db03be39d2042c08514aa0e6c530408581fe06740d28085133e266c4c881810072129c13381d70c4a18b43178d8d03c101e61b98319063a01e20f0c0d50672213430c8623057e07844cc462386e60c644b541e186e60c6418e8317049a0b8c460807983c2077c31185fb09c201e410c461981aa03da042c0ff010a03fc512826706e60c6418d831d043a22fc50540858632021430c89c304ce233c15f88c68c33129c01c8319062e09f446788d705c6075c30c862c810b02141cd8a34810b1adc46383f507fe0fec04249658c5a363407b408592de0e3c5588a9d143214b44b2808492df25bc74180851c622a5a4b7ca1d142a285c508852d140e259623c8552918f26fc74189d1071e276a35bc26706e60c6418d831d117d195e32b86b6917f0afc45f8965118d25ae18e88bf12cb076c43d49618bd60ca2426c31906360c5c46388c905c6213207fc0ff094e128453b40ff945225d44b080ff131a25d4514896101fe264401c828313e228cc4d340ff92ca27c407f83f507fe27a455040ff807226544b5896f050607543168d8d13aa055407f49d586320c6c4c0825892df25ac01c896f0a212606008801f014d25be18c831b04f2096c2978a5092d70dcc0fa839b149925a602781f71cb525961cd89da92c328a44b2899101860dcc06689610d5b013c356496586e625a40fa80c312ea00e44f8827903aa18b46c6860d14e625bc4b2896b07ea03344c0496b92d60dcc01c81f504f226ea4b5c0d312d525964f883ff019a25944c0496f86e600e40fa827903aa18b46c689f1134e035c1fa80fa92d325d401c8a2913e225bc4b489a71322299c4c6c9e9136d25a601c89d500ee25a41ff82830a2125a64f480c313e20dcc550898d07ea25a2533c283150a07524eac9f113aa27a44ef83f301860dcc066896112d3013c4b4496f86e607dc4b78991019a25824b7c03913e225bc4d389e9136e0a0c519ca8506a927a618c831b13d125be1b981f7019a0c6c18b82bb12dd25d651489f104920dcc4cf8a6d139600d45338a3314f62a140ea81f712e92a161fb80d71b1d29ee1248aaa92eb03344ba4a73809e01a2533c283155528ce53b8a33043e2952519c03513e229b418c831b03ae18b43158d8d0d2a28cc53d852f04c2004400f8a6702aa029a533c0d701ed28ce1fb85231a6d28a618c831b1c75021618c831d010926be18e8317048d2616312862d0c4e17f43068601096a0144745490180a22402001c2bf000525f625a84d492f314b46d3496581ae03ea1b9c9651cce0dca4b5c0d706320c6c4f882610a5e2a824b4c02f069e35bc03646218cd618821b9ce6d06e6126c2538a7286e739b41b9896492030ebc1a946b98556240229ec40f07c513d602882031cb50eb60288e5a86e725f41b98e8f075a13d41378a3289eb3a3c735831b063a09bc4b543ad84de28921b9ce6b063a0c5c1b98a6714e612d4731897500a2080c01681d50c5a189c306860100da38a426a437392fa39ac29e837307362a121b9c9af09ea261401c84b50a4a0ce402882031d0a381c2fe8691069e0d4c1fc83f3075a0dcc5528a9d1526103c73244f5935e149418c831b063a13d410181eb03da398c4bc80170902139410c89688a7b14f47478a328a7b3a3c51445119c4e075227ac039096a0ce40ea86b90c5a189c3318601069e144426a853d09ea1a424bec31906360c744be8a8f14523a4c00c82610906) (q (ReplayFast.packedGroup 6 0x35407c84d90a7201321efc05b12f609f413c826d148a01341ef832b080a281422e805b12f611b601689e888bb080c24d804b14a1101614682ba87bf11a44f742059cfa075202dc20513a20d9402d821f14b108161b283a3150d016e1ef89d100b6120c266849b04090f7e1b2805b0902270453f8389150d081601480f904fa00d40ab80fb92ca075a07cc46701a6035c1f484d880fb138c543405b80b601f41b48a6880fb016c03e89d107522a1a03ec05b08ce11a46b5838514fd012e26684b1096e12d4025897b00b603e403d80fb009a01f40938a4481f712c425b84b5009625ec02d80f901f6257452240fb80b634fa07cc4b7096a012c4bd80fb096227d41368279009a34f4522407d84c603ea038c28d04ba006445f404b899a18ec2a484b5096e012c1028aa4809b11a430b404b896a12dc31d812b00fa1344695802f12b612cc236847108de11744f8855109b2163c1fa80d7069e196c332865f0cde186c30786a307be0f8407c813f0096133c27c8942809701c403781b5009a012c30384048c7712d425b80fb035a174423484cd148a18ec552866100f6098c4ae80bb053e268e68989e68cc3019c33044d181f612d425b835f09a2291413c895d81f612d425b84cd005201ec4e8826304e628ac6a48a588c7709ec07d44d1899a15241af80fb096a12dc1028aa5095a154c297826d1455081614180fb896a12dc2668205026625ec2a484b5096e268c55284b109a234ac1af89f5040a11b4238846700562ab4312862d0c7636344ae80fb09b2363c1f240fb81ae0fdc07d4aad840607524d1c4b509a234ac25b836912f6080c4d144d1896a12dc6c384d107fe0fd45568aa489a3361c25a84b708da11a426880bb1856279c5198de109b113466c3803708da081425a84b709a22a941a7865b0c7611c425889f512ba30ac515852f04ba363e00c81f092bb0a141468a2b01aa093a268cd87006e13424adc46912ba02ec4ad44d188da11c42684d87840a13342a4c12b00f513462a4834f09a2382269fc9f51a7b016445f4aad93e213624f7ca59017627ba540c17b08a5185e51580bb13cd081630b86610409268e1af84b7096a25ec015846d140607544d1862d018e183403844d988d227ec05d8a80840b081425b84b5155a172c2e184cd005201ec4e880df008204140bc817b0b5a1542102c4b7096a291430b897b040a2a942b3802d09b2250a330c0ef1b71185e5568a33096a0d94540812900fa34f401a80d708da03ec30b866106d20d3c6954d3d87ea0da46954aad955a06b42e8829d096a12dc2588db906ca36cc4fa4aad835a174414e84b7096a291423684b1040204a44bd802d03aa18b43068aad13ea01bc02481f0955b35e4024806e92f711a44bd80bb12cd136623681d50c4e180428b84d894ef01ec06f802913a209ec5228a7713ea2964550c28d15230cac15d4a7788d202ec6a389ee948b11a452280bb13d529ce1018e7e93a311a44e84a2d805a013c50dce6f00dd284e0fc820312cd144601c851093bb03840958a4904c609cc5178d4914b927664ec826304e6288a4ecca3f04ce288203dc07b13b9274e146825a80f700a44c9846708d20e2403d49c188ce11a404383829043119c2348d6a80f735ac4e94029805226c441083a313ba250c03d80e1153d250e23484b7096a250a03dc46708d2126c4e0807b09c20dea4e0c033093618940e989e90402262c0938a4e80f70cfc319869100f6149c29182bd146e299c5594821805229cc4e08a73143629cc233846906f611e423183a914190e5673e81d2805300a41ca89d9072e00cc4d889d9092e284c4168a2d03a6208469e4a2d936228b44bf83a906d229aa516c6270c02361c24b82031a65284e4d88d87092e2a645168a5b142625fc10189e914a3189c3008d32945b03845458523092e164469d827f0c561a546c78546942703845458a990a460cfc4d88d87092e049c52382010436074c5098e7b0c49276601989d893d3126c69f49d98252262c4d882030936074c316860d00de11a4028804f12872a1c05d8a04905b05f42338a50904308040fc8a2c8bff06fc2f883291ab2341a1cac38b13a50cf623389e90b4e1142014c39513b2274c01483a7139901f623484b7096a26f405d89ce805326c401489d70812024c0d8819f08ce11a41af8369139e258c0688a76805301f419e84671b620f9424180d300320da46bc8963139e00a41d780510bfe19a44614395872a024c0d8819f08ce11a45508aad01c220b41af836901a2250c5408983075e031c40e8823084e20824a1c39515422ab4416894307de024c0d8819f06be0da454480d1131e0ebc0638a9092870e54550882d0812250c5508395155a20b40708093136206c40cf846708d204ac094835f01a2375c551898f1512102453b4dd788ce11a42b38a49148a0fbc20483af125520b64d88a99105a363e2b3812b148d20b654c80e115160fbc04981b1033e11a44a4812901a220b2556caa1072a0e9c5564d8788d212dc25a89f7017629fa69bc12913052ab64d88a6b14fa2ab42b3812b148534ae23484b7096a2ac64f980bb14d12ab653e80e114de0fbc204894388ce250a552c469141202ec5444aa1951a0e5c5534395954237a45528395072229c21cac395154b2a341d38a6a954327641ca89d2953b037c12f4a2d94b6) (ReplayFast.packedGroup 6 0x4ac03d80370932016c03e80d7067a00ac101813307b725cc4cc895e86ef00ac19fc99d0752293a19ec02b0932133401c833f133a0cf4014433f80721264266812b00f60cf602d824c80fb00ac24c89f1001613344d480290062016c1a786650c5e01f4524833d099a00a4018837703a90cf64f88203067901f626680290062126402d834f0cca18bc100803107b100ae0268499005601f402d8037069e1994317833f04020f6613c81d4867f0134015807d006e126402d834f0cca18bc00589f114920cfc556837784da03c4517433f94920cf6099898280fb1264266807b01c204ac524803913ba08040ea8e871a6d00ae02684cd005601f403d812b149e080419f826304e628dc6a48a6280fb00ac24c800b099a016c01b834f0cca186c03e820304020cf4527407d809a126401b805b069e1994317800b03aa09e41368a0b149e28dc03e898a867f1264266807b00720754316860d025235144c5402b899a00ac095807b006e126402d834f0cca186c005833f06790dd6136827d14450cfe02680370932016c1a786650c1e080c6a240f18b96069c297828d080a097412d832b003203c219ec133025601ec06b89f904fa09b44b98aa112d900ae0158201062717542e18469099a080c4b880cd0252147c03d851700b624bc4a383c9105500ae026802b007212641a7865d0c0234d2015c04d099a016c1f6807b008200e401583131496098c1398a3108ba297a189c041105a05ec68d89d88057126419d804b005639cc348846707b20f6c475402b8932138427189c103aa3a1c094897e8017013419d804b035a1744266800b005201ec4cb80e1093627ec0158313067a04ac4f5829f0402344c4f38527067e27cc01c81d5140a18941ef8690867f1334005807b0052265c07089fb0626280c19eca0907de2a144fe4313899a002c03d812b13d608042ea85c30a3e281428b88ae805700ac504827b025627aa015c1ad0ba204ac4f5829f04c6268a005c04d00b60c4c00589f3093200e41a786650c1e370c13c89eb0266259c5098d4480170cf44fd831300b601341b48967005628d44fb800b092e2812005c0510676012c2338469075e24a449588c307ba19b4334800b06ee1a4a19ec05b01de01340d685d108ce11a41a383d507d60a8419e89f306d236c41f28db90912007c151838313ee0ebc49488ff0abe042433c8402867b119c1a383eb13ce0c4c02d849913e22a3c504431388ce035c06a89fb13b6279a127ca03150901f62e581a700b20a3445f82bb03d6120c12d832b00f9081e1b48133148503c60f5807d84520b6a02dc05b00fa03c413e820713e20fec1fa8a9b1b122972103c9f114de295c1f88d8914e103c603e80350936016c02680f1040e13d44bb420793e200d424d83f509ea260a078c07d13e200d424d804b08d203c41fa8133149208040ea86270c02135407cc3cd078622a2078c0350936016c0998a430402075431386010096135428b8a7880fb00d424d805b009a0cec025846708d201f44f98a7d05060fdc537834707d60f946d88a2701a6007c00c84830a4212241c18a6b01e225dc6d9828503de093c30184750452139c506407d8936016c077804d0676012c233846907fe32b4504834707d60f946d88a3b01a6007c00c84830a4212241368383153201f4127828503e103c624d833b00a22ab431285fd0bf61a441ba88c280fb180c23a84e31565016e02d847b1b6212b451a80f107ee01f202dc36900b503c65458389153d01f654c83891565016e026846700b6340403e8e7707c901f603e898307ee0cf44c7407d81de33f451a834900a2109419d804b0936080c6a284d70c12183c30585fd0d42189c461831309aa2ab42ad85e7050609f413c80f10ad617ec35a867308020f6434883751532362452d405b80fa016c1f889830936080c016805100de183c3508d35153d016e4c3849b0406016c30786a11a6a2a9a03ec34108ce11a41f589f107ca36c400f8489070603e41fe898f14762a6424d8203005a09b41d7807d03a903e65548987151a28c410183af1cfe01f6461866b0c59016e4c3802b1a89013626680f900f6013407084d8809b133407c802913a2016c4bd802d0936012c19f8207154a148c204807d0d2218945568a7304fe29dc026407d89c2270403e8a7e881311a405d8207154a148c19f84cd01f200a44e8849b009628141ef86910d3611c21efc4e109c627044fb4207867e03e41ef84cd00522744258846f104225441af8467150e081c53f84090a2e2502258c0f907be016c4bd82030936012c234857f0cba180423880bb1a662a1a238c05b12f6080c24d804b1a662812237c469156111760bc8d1a87bf133401489d100f6119c23480e109b20f7c05d845d14d20fb45408a8288bb133401489d100f6038426c846909360f7c05d845d067e016c4bd820300960d244108207150e29fc4a8840909c624cc69983d911e5117655283ef150a2a0a1efc4cd00f6038426c802913a2119c1ef89f307da2a044fe43df86be27d207cc05b12f600b4101846907be03e426c83f707ea0fc4552820701760d7c4f9420794d20cf454140f981f2119c1a383eb13e20f946d8804d154a0064241826f040e0ffc6bc828514d227d469881f313a2088c1148a871af6283a1efc0f900b625ec016820309360f7c4dd40f981ae)))) (q (q (ReplayFast.packedGroup 6 0x2232451ca5b040607dc61644c5898a07b2423c847114501a624d805100d129fe53f81ff03ea2bb253fcb0703ee305253dc8ab078222da53bc38907460e6c5bc4939878624e2539ca73186207dc5984a73840607e45764a639142223c15688b894bf06fc0dc884094b72ba40fc8b2a94b307dc5a64a5183fe07dc60b4a37956e07e45634a3183ee2e9a517cd191b9928ae07f84a70072389a391cbc3179a0fcc5e346f98df21cb40df8722943b17242e085aa942700b403586bb03ad284650185aa941f126c67c4a01941e280410081f515d528065008b04941f07fc10181f7182528361c2839b1649282e24d84a1094e333a502c4c503dd28060fc8ae293fb27f41ff83f5190527f663c83f718e101fe029807f1a7127ee4fd8ad515ae0fcc56f49fb93f60ffc1fa8b2893f72c841fb8b1893f3148c2a5489991322c3c0fc8ae4913307dc1018c1c908f2264171884693df0b8c4f749f78a1635744ba4069805a01a24fac051009e30a24f9c03515a927be09e81e093d32d9c1c58c7e8caf17ac32b832893cf03941f249dd97e20fcc5ef46a7827e10b403e45198bde14643538da493a306640d480d09387270c1cc83871921270e65083851929216e4e182e505e2216a4e1c90f05c621da4d1c20d028e0bfc16d4685879a19e2275c30b1abd0b0e2eb85d509d608644d1808903650a26144819105850e3629f843d1a8503a61c680e90d0a0eac1d38cbc8caf195c2b6481b90360bcc402486385ce0ba443149c198c231ac1c78c62937700ec0534465885e119249bc3c5126d26de32b8e4c920b15dc48247eb8fd60bbc17887e48fd71fac17688108027004c01080a693530d6403249a7801a34a24d2cc8b16ca0ea463a49a3811a256a4ccc861120e0bac493499789ee33da4c1c39117c525ee297825c92eb02d41dc496784de2ef2432c3c310c90c962f5832492cb02c4032495d805a35324adc4eb0431217617082ed05de217232cc659079a0f0c488495785ba0c324a8c4e906fd250e041808103651fd61e783c10fe92506006800f018124f61ae836e92671e4c1e0878892570d1c72b87cc925311146ca84e0922713342b748ff839e0a82287c9bf08a5119623283710af6143a33ece410539044e14e829b022607ba2fdc13d05ce36022ddc1cb039e0a6a287c67d0b75081e28782068b67177c29f856a8ae332942fd8c988adb15c42d9856c91e70b942bc88eb8a7e165a462c0c1036522fe0dc87e69067150c2a088b2904b151440748038a8214fc44045998bbe14fc2cc480190020f04401469f879e0f144624693803e00640604691888a0bc425d468183420a8233cc93d0782255a034ce5900d101b6028806d12f9166622385988ce700b4508466f82a6052c1f4466d805a19ae23680511a9519a601c81d48c1700b40198ac8800b0014314418d81ce182a0b1c9a715be09b457c416182c206340b1466191c220341e488f08cbf1fec3fa865d878e1fe232dc06103e1196649183c1122518ee0a982dc8c63018c0f7461b8c62135230cc825078220ca30bc9130792248a192c3250cae15ba305c2c904bd181e2ef85410ad512ee6838d59097501b634f806c8c072db41c78b6a8bf70e445ba45b199a633ac1c88ba08aff050c076455f839616c20efc52703bd14864f889b687bf06ec1ef44f5892e34ca270c1b91ca1135e24d8aac87b300d41ec437182820dc2235c45f08d507960fe81e489a300e430c44cf85d6394a25ec1b71bb90ce619c857e897717c432c44b5816a33ea259c4671a2d002e0058a00896312c4259878505c61c42259c2e505e21c02258c7790f360bac381404d87ee013223ac4a3069d11c6207838088df036c082445d897612f42ed4409898225d2144c55d0511100610689be87d7052420f43df8642359c34043dd87ba09bc1368be887bb2ed41418c5487b70f6c62e828317750f6e137826d17f50dde70b825e867b11a405a81b2862713c4048844f0701081e285849282bb023c20a838082b317042e485a881e3071419a407d8372057202dca7b07c9013601a8283143900be1d18aa6805700ac02d8a790056016c2338469099a00bc01489a1071235ac535402f8056016c24d804d005e34d4350862f001600d41ec8d51148609b40788a2680b7081c0ac84ad06d200bc02d804d0362067c68080d106260ebc51a807d13490c4e0258469118624b440e85fd07a61a6c24d84d4840f12b42668029040e34044da420782b200bc24b804d1a6a1a84317802d03a505662568369099a05640148d0112bd05661b4804d00b613344c589510a2e06c40cf8469125e251c1d783c912fe20ac41080d080fb031c3fb4031938621a2017c02b0016080403e805b005e00c4103836901de067c0d3820312be25c419584051b1225b40c1898704da0562103c201040d00c601582010061081e101820712ed01f6266802900f604ac4ce8313149d00be015820100b600bc01580318406081c5018976805f126c101803513e200bc1b48a6f14ae268406b8998805f260c06b83da805701f401584cd067a00bc0188377067a01f424c805b006e0d3c332862f07b10dde094807a805f013424c802f1d2100c624c84cd12be00a401883d900b6389a19ec20100fb01f424c800b099a0cf41bb812b00f6016c06b83dd154204cc6e1820304da25b21eec4cd06ee) (ReplayFast.packedGroup 6 0x1c6a343c31f19e20d041a382a3026639344fd8dd514621c9a2f3c1551265140622684490f79091625a82451a36109428085e70d0e090c11f86dd036e0b8c15b8dbf1a921f4426983248d0f14041228d1b084a0d1c25982bd047e1be22f3c2450f12068c1a384b30e1a0d0c1a283c107721c12280c2450f12068c1a18345077213f668b86eb07821b82232c7370ea2076c38c43718bce12d2188c79d12ea0f44371424588ca091412187c70dce34ac1e487a0848b091423288d30852341c343867b06e234ac27e424588ca091425a85eb1a561e94188850104761d12122c6dd1a9609122f3c55b0f5d13f625a879d031e1e7a232c465096a13f43db87d10f92063c3e044fd879a34da232c7930de608e423284fd0a021d22232c5e706220f043e3431187820c4425a8d4908ca1ed2379c7a5079a1ea225ac6f30faa0d0c3ed84b507821eaa379cd510de5106e1a28347084625ac20d4d51879e1f523edc7db0faa0f4c37983c70f261eaa6a7c2fb1821353619588989a9734ac68b4d498ab61efa6a1c2eb1ba534e61208d38848b09143754d3f85e204fa128c52704a134f61c88ca69a730b9436e4d3787a21baa69ac2b90aad34ce15c831f19e2375438f4669834e176a31ac4a70cd1094606c82bf04a218d46c94c11828e0b52469c2410db92176469885c9267009400a81049253178c49447978b8e16aa3c9c343068a25d23c4c345068e304236ec6dd12661e5a36ec7930dba0d0c1a283c70f111b761e986dc92670d0c1a28cbb126534ae1a1834519751e264ba878899e308e46784a59949629024d6c20314b117b61a289ac8bcf179c3ea85ed0fb5179e2f385e90fa134a63d683c10fb10c260e283091b5133c611b8cf09a370d141a3899a9a2f0f3c1e287a49a07340c22584450f69340e384843d0e1933c611d8cf10f121e5c1e586dc8c7f18fc1b74cf18a260d0c1a280bf077d23de0a488f6997b111c21787cc9977141c1db4ca1817e340a641ca610d82039c6934c578382392a469c2f1109d2176427885d11a50e36172838c977331e413c8be4976309fc5204ba185fe376a4a6c2b90e3d219e21484430876219a48bc441087622ca3f1c6910fc523164a188c4849b129c126486b90d6245c4a38691129922de2078454915722ac1e488b6970314b41f4424d80720932406c8f1079e2032484c2f3121121362fa884c8d570e6c5c0454b8d56152a5c0c38919752d861e2891091530f144544801816a02bc1bf469f8d3e20023f7c7f3055a1fba288c4a70a21232615788c88cb7043c32d4aab881e276a553c1c91651104e276841307012a36740821b05b12a0e20a816908a529c62568554918717f44614a6d881e0fa2525c26f04fe0a0c5d84a41948209b413e8c4a94832f641338bbe90b30b8c6e7466d840619b2427c84f10ba218c42c4a25845e07ba06dc0db020a04646f2413f8bca04fc21c81e093db0ba414445d5856e355a22ec5c90baa170422e8d608e4727f439149cb8902122412f81129007200c4434825904a2e841cd8b82935b0d0453b498787420e7c5c04825873a0e8c66946af8b9e2a2c14f402f873600ba308c82518a209b45f2449f893e12642518cf8812f00cc0eb8611012d1906240847909bd18fe242847d09bd18be243847f09bd0f860e68b6086c3388c0c0404b80960d84131899514810d8602583730636265452081f5050e21e2025c3190636289455589ed1c7629b46c889ca805f0e741cc8b9a800300bc4d8849b07c2000428b8aa6805f19041b38a70800300bc3208a7110422a3402584d50d361a842fe862f03a611b4000898706c22a0c1d7863e8c8311a40178467070a35ac546460787a622a2017c02f13590f864d882010406292c099898681af035c1fb852307c115762ae8bbf07e62ee22aec3ff07ea315a154c043014d0a26154824b0aba15e414486af0c0d0a263208647051130a6218868e82a305446144c71829207040c14c6f8d8616ce35885b298c7054c2c682d898571fe41e888b6985305340134c138a86237a010c021092530462c084228b13054c70045858b0a16242494bf18a0e34825e3c0b507792ed6207847109120f8a5c7c2290c6101362c8804c96f702040438d2087b308041ec4a2d83ee28b25bcc62f08d913e62c8849d09f126461e983cb11bd02460488990904b0a0c1378bb28fc3385c12d47bb8f761ef43f085430ec51eee41287bb0a821d5a412c53f104914c629a85310bb514a629585290bb526de0dd85eb136e0ca25b6c2d901da16342c383e2815b02b46a746a785e21a9a010c02107012dae21d85fe898f131c2ed4b679066203c458854511792d860e5823492070ba417789029653043c09a46578376195a58cc5431c9929ee53d8cd0960b17242de851e95db07241838da895d72bac26d857c95d717242de84dd0a3d2ba608782a0805700ac4d849999082229c175889490b7216c4cc4ae387fe28aa026c4a50099063e213818e89af00b426b4631899618c255bc3031c892a3e1d1838916c129de53b8a8e95632ac41cd83a316bd2ac663b839d16cd2ab61c48c6e955307e460b4a9f982207e46424a9b839a0882274c4e906f52a3e547838b073a32f2547cb81070a2e3a545c05914092a1e21b8443127d2a161fb8b7a94f733c41fa8bfa94b732dc0fc8c2081f303e453d488d855a)) (q (ReplayFast.packedGroup 6 0x1d7c17482f30f02353c38745938bda13f428083d30bf6164c24245fb848218ba2f6c2410a02179e36783d30e5d1786049822089fb09042808491039e11fc317854f0bc21ccc39887170a82310409384fc8bc311fc248854f0bc216ce2d986d28bc3073c0e58c41024e2ec45258a5a8b670f4c3af45b1839e072c4a64599839607340fb8c008b27073c0e686d305d20bcc36b8d4f0d99162600982208a031f5c280875d039e073417482f30efa353c38545018e56072c12087cf099e1f4c31784d31839133e395807d039e072c0ed894d0edd122e155871f0edd12160e58d4d140110fe0e781cb0e3d06463c5843d087e1e6c185870280fb01f411d819088fb17cc28f419188fa01f40c8848509161e8c1e586e889170f4c1e386de890b01f40c886ed0f4e0f243e7447d847201f21f0cc1503f2322a152c1cb032f26b451b4191817e144c1f0407d80fa090c36883cf0e8501f60c8847d032e1cf43a684850df606dc39a82a50caa193c30f864709161d041a5873b061a133c280807d0e851406077827109f9122e0cb873d036e0a94328869705e210e42bb8d990e9512162428735032e1cf4159874a890b140432886970e8e1d34242873b0e6a1d0c2458579032e1cf417285e1087a1cfa280c74d032e1cf4242873b05ca28543a3447d832211f2152c1970e7a0bbc0e781cb061e0a8c152871f0e7112160e781cd05fe30420c8c1970e7a1d1c28086fb036e1214180873b0e6a1d0c42c86550c3e064439f44858a021d1c0cb873d039e07346e58589090a0882280c5010b13065c12345018616139e0e6848f814608820cbc1cf0396065c4a68738832f1cd40cb82410e8d065e0cb873b0e9627b43a6824b0e2a123c0e7851509a618bc1838c48891f123c0cb873b0922073c23f84e70e6a09043a3871505721d2c317873909a6092c2a98c5c89cf1cd40cb873b05ce0ba437d83090e99123e39a873f0a861d2a0cbc1cf039a353c248847f0e6a0be46e582d505ae1d340cb85bd066a123c273855509fb073c52044e78e9a123c37d873505e6124423f81cb024e153c38a84b5984207dc589448f8e6a122e2a0874a8697054c1a5407d85e211140dc8d430d4e01f439d8741026e0d2a242c5ef012608e437d873b05c604f40f084490e7d11f623f84910aa9119610f8d76886705ec20dc0871bf5100e28486ae806f00dc201440b91ca0f4c404440392a60d3a1ebc21b05b90dc6219844b087e2552175c2eb11b50d360dc81b7036a205a1a5c1cf039a163416e4347879e1b6a1a2c3cf0de90d0e211841d0b02116a1a0c34105de0bb4437434191d20bc44294337915a210c44e8691116509164d5818083e728c44fd4191887e17ea078c2fb01e100962a182b3136d00761eb84030322102a00ac025048a0d2c247847d0a9a0054695801d096a0d041a28347066e16242288d2903e614fc3434245802a34ac00e8345068e091419b858908a613f405185ec866f1dfc1e0877a83e70d041a28347197233741f98ce68047160c1808dc0802b00543e8801507821ea43c983cf0ddd00562f6801d03e60d041a1833700460054053821d1c421dfc1e986d883e7009425a848f08fa0d041a2854d03e614fc27b8ceb070a334a0f9c1f3003a0d0c1a283470f0e162422c85ed02fe0f0c3d683b70b920a2610e893083e7009425a848f08fa09142a6834b03e600941a58289003a1e1c49583d70f890d2e280844706e21c4a19bc0cd0c7d09161a0834501d20914188c21f0b5d0a261a08345068e3374660838f19d9091623e848f0aa507ce29f8996831f31bc2cc407f856e17fa012c07f1a561e74121802480ff1edc1a1834507860c42012c3c50dc5007600e8289031e123c23e82450a9a1eec3da84410e120d04012807f19a60d041a284f701b21edc0bf8d39193501fe1a2838500fe13dc5c887b702fe34e4653407f868a33aa012c341068a1b8200ec18f091e11f4122854d057a12d4012801d0046122c19b8341090a0d0c1a283470a7e111c20d8261069a33c410c81f300fe12d40c7844708360d34678834a869b0e346a485df071a23cc3b886c3055a16ca1a5c24508b6106c0c784b50a7e123c23e854d08c903662d88b91197e0e5c5c1407f99ce33bc6668cd918b630fc617852701b20d2c1a684b909ce01fa232c5ed003a12140f9802506820d1c0bf885116de2e9c17484648837164c0c78447096a14fc2ef8245004a106c2f386dd071a23cc3df86c30d62393415b872c8b27063c22384b50a7e123c23e82450a9a0d041a285930dc3339c343cccd071e33da2c9c347031e12d429f85df091e11f4122854d068211642f6817f02f62dbc17487590eb6111c2bc8341068a0d1c1eb8c29198e338433d838f0d7a164a2f3c10f057234ba1c6c579037e0e321b8c42511ee32f20c7c2450fb2091425a87bd06e21f340c787c486e309141b883c10f590dc612282890e260d141a388cb0b920d0c1db42898512091425a87d9037217a43de83711bda1a2430e85fb0ec50dc621f87d88513055468182eb096a177c2bc8245057a123c01285e706e21eec12f87570b2e0a24361876b0d6215ac1598d330db9179e247847d048a15342bc84b50bbe0bac29f85970d7a191c26786c30d62055415e8341068e179c5b7830d063e33c43438341068e1c8c1248dd50e3e2e9c2328287056a) (q (ReplayFast.packedGroup 6 0x4241458645032a06f43c8424b82c204e424881cf08fe072c08782a10b8e154c6e04227839e072c151871f0ece0a9c3aa4225844a0f3c105422582be0b843ae420b83c2057c36d82e10da5057e0098155039e073409c8dcb02bd0786120816182c2073c0e681391b961b5c1e8878082c304e40098107061205840f0872f041616c43b9420b80fa073c0e584870496076c13f827d18162e8c6b08c070406049c57041e1820e058403e81cf0396121c1e886cf0b621b5412581db04fe302c6b0820b180d058636983d10ebd041e03e8223048d004e0e781cd0272372c00981e1020e08fc00981cf039a04e46e5816107a61b5c36682e70da505862068013039e073409c8dcb0f020584387420b89a61bc2083c40d020e082a0f0c77d090a1c2a0b0c2e70ebd041e0e681390026073c6e581070e020b8437e4107839a04e400981cf1b960b8c1c94013839e073409c8dcb020e058400987650dfe07843b385f1044a17cc110809313de109421685ad0b021db2112c3cd0ee5078611f82410daa0f4c3b9401382c2073c0e681391b96004c0f082250ef208fc1208444844b073c0e681391b9601f411281db0e3908960e781cd0272372c1a281cf039a04e46e5807d04861b5c055822683c3073c0e681391b9601f427f836b0f01004e0f08161039a0884009823f069507860e781cb044a301416282c102c207342f88221183e024c0098243073e0f340f0870e844f36746b38226844b0584155822500fa076c2f881cd0442024c37b844313dd0aae03e81db047e09042f34161820e1dbc03e81cf039a04e46e5877d03961cac0ed8c0504961d72083c1cd0b62041c3c8870b02c21ba412187cf0bde17840e781cd0272372c3be89ef08921eca0b0c1cd01861622083c107079e0aac09e81608557073c0e681391b960d1a083c5b100fa041c05582ab0db60d2e121834a855701f408380ab05560586366824302c10aae2f881cd08860aaa083c107039e073409c8dcb079e0d1e1a386d6820f16c40e681070b12090c23f81cb090e073411080cd09be2262083c7210be2297c37b845f027201f418a81cf039607346ce865504420654049810713de0a842128e1c858b0b1412082c508721cac397823f07a61b3a21cc2c5039e073409c8dcb08721df43858459090b0b9c3ae4459839607342678c0088730b140e781cd0272372c11f8439088b1e041e986d6887301f40e781cb039a16c431785b30872076c1258bfe887307343ba84390ee6134c61c44398dfe0b9c3a742c5858a1e44206834b879a1e52162c34b058a0b8417186fc858b0d2c03e82230396073460084390e161cac09e81b70b3207d40fc8af10642193c323840d058a091c3e785b7019a14641d18b50887307340e58c0108fe121c206843903f2137c61c4439879a1cba206c1cd06d7090c2c4434b839e073409c8dcb0efa073c0e681391b960d2c3bc81cf039a04e46e5871d00fa1b5c055870103720884049836b0caa184c064859907270bb43a9436b8baa1e0a1a5c1cf039a04e46e5834784860d161e68780844b01f40ed872083bb072c1c48385183e077464c81f906d632d2105c795079a1e420eec225162107463678193879e1caa09fcc910736329209dc64d1bf104e609f8139032604ec3eb82e50ef904ee0c98485096207340e8824304420d14172813a83a3121403e8223048e121427384b08327121425881cd03a21e4209cc139090a064c3818791090a07340e8c22101460d1a0c9c13903261c443eb8a9b01460d120c9c1390bca074432a86510c261a5c0c981dd1536024c10580a3088201f437480ab037603241cf8225839638ca105c70b087a1c1a0eec4410e5507460e781cb06463674151848b0e55064e2f2813f1b7e1df43e988f30f6505861e6870e82bf1df438082210277028c1e786d6827304fc242807d02aa12c40af834b032604f409d81390ef21c74365877d097a111432a864f0ca2187c31c869702c216dc2ba8227044a077410586370c0a07443a941618bca073c0e685970442024c0b080ef07250d2e242813f02aa12c40af834b0caa1b1425e87790f2215e42f184450b2e1d542a087988697187c242813f02aa12c40af81cd069610343c8434b8c3e07341a5877d081b1784270439394961d4a1a5c34b088a112c3d9434b8bca04f40e682aa82bf121409f815509621e140af813d090a1e6c0e687d70be20aae2f081e082bf110c3eb413f890a01f40e781cd06960b5c16a84fd0ae604dc0a3813f0f361ccc3bb87cb0e220aac0ed815f08720e4c20644398cfe190c14587c282bf01f409f873309fa1ddc0ed84850f360aac0e781cd05aa051c38881370442024c0af82ed0ec10e4e21687d682bf06dc0e58321183e195430f839302bd04fe09f8439039e073416a8147090a1c0c17786fc887304fc17882f3090a1d52001c5270006077a09fc48500fa04fc21c81db08b104fe0e781cd05aa051c27e834b0ece1db409f86fe8873072c27e848508b210e415382bb181911660e781cd05aa051c1a587210e521bdc09fc5e1027d10e60e781cd05aa051c37e834b08b2112c21c87b088b3072c60d834b039e073416a814708b1121611f84848a03092c60244fd839e072c0e682d705aa171c34044858a02090424286f507a61f72242c5ed09fa09042c9847f090e137c0e781cd090a) (ReplayFast.packedGroup 6 0xe0c1a786650c1e351419c821503f607dc5508a0880170cfc19c846907b202ec1b18365001601ec1c1828306be0dd4656806e87b30ce44e7828315110e0e19c898f0506258a1bac33914fa0a0c4e6406f805a01bc7274339842a0e1c6c4800080df35bc03742c78d7601ba10ac1fb02660b1c1ba8387000208544b9896d04fa14bc4b180df10a2257c7168028842b0e0c163802b136207ec2a482c7067e0dd413e8a5d042a12b40378a570c1e0fd4332833887af2de43504383858e12a40fd8375042a390413e812b13890b1e1638a6504fa278409581fa858f07ec13f8283058d01be016804f03ee01ba19fc3d513e2038424641fb83f60dd4510838314a60a0c4e380df07ae0e1c000836710a20cfc52143d783f60e0c529837514420e1c0008283138e00a406f885113390e0e0fd837514420e1c00081ad0ba2119c234852f07b200ac0ec829f1a26097400f83d70b4e286423c84ad0706290c527838f148d0f6625481fb06ea3904510437584ce09241ec837507b203bc1248387092200021ecc249070e00041ec848f09233624242448f84de0e1c000882d03f6123a1ecc1fb147e0b1e09589c8842b0e1c0008d890aa614bc51141fb858e130c10a89b103f600aa10ac2a30922130c25482a3070e00042ec85cb035a170c0d385d1097a20b42dd829d053e14bc53383d9042a076a163c2c70987130c13d827314ca0e1c000817d14990b1e16382a3035a174401584a9092219f425e42c7858e0a8c1eb838700023624261c27904f62782163c2a30ba206b40ec829f097a098c09482a30ba206b40ec829f070e000413d82731476263c53280df1c76013c0168851057a0b1c0378ab31372287c304863310ad12f615183870002344c41689d88963031c4ce43d787ae271c13989c887af09e413e8a3e857f0f5c1864003857e000a246c467090a276c24689d689270adc35c4491835a067c1b68134891f04ac529448d85062a8a242c48513c209bc4e24485850609b451d4387890a0e1a245c5230a4a29bc5198a26870f0e7c1c38a94890b119c2348d6b146a121453c83ab134112161d283a713690076362864d0d8619dc00e446185ca12ea22fc28312cd1176253803907e6152a0e8c07d03a111661418bae82a7054c2c68e5707ce0b62222c321030510fe0a4843983820612216c1c11b760602206cdbf113d0f660ec84c9098200aa04fc0bd004d026604c809f03b90e4e1e5865c86d708ec74043538c420d4a1b0c487098212fc0328026869716042d54347861606221a2c4c3098d005600a858482a300540a84325802a0d82190c0151c450c7e00a8e02862b005457542e7802a28ba162c0151c49081e00a82068583005472a42ab802a37da154c0150a190a9e00a8e38854b00546ff428b802a1aa2125c0150abd089600a857c8223005408841dd802a3462013c015004d076e00a8492832300d4734407d80fa06441d181db0396073c009821f1692124423f880f04de154c5a7419180fa076c0e581cf092211fc604880f04de154c61a407d8026077419582bb044a004c0ee832b00fa088c12381cb039e043c15085bf0b9e147c0e581cf03ba004c195810f0542156415182df099a064436d86e9037e0c920c8c1dd00260cac03e8223048e072c0e7810f05420a8c12585cf0b7e15640c8879083bb004c0ed81cb051607741528c15043e0e8c5a542a5854e0abc407428b8026087c0ed81cb048618bc1458201169a0e8c618428b83962d2c1d18c1483bb10fc0ed80130922073c23f81cb0eea077412083070ee618bc3a7854f09a6301c13782b51919077603e86d50eea004c0ed82df044612440e7847f03961d9c12382b703760c842f58c0307be194c3a785b909f61ac41378c170ad2153c266847c83b7089400981db06560a2c3c881cb039e0774151807d0446091c36d810f054215642df85cf03231e642f481bd0026147c266856f0d6a1a340c8846a8517077400981db06560a8c16f807d04460894123824b0dd236742f886530d62072c0e7810f05421bc42ac85bf0b9e244c28f424b80260cac03e8223048e072c0e782a305be06ec19086530caa1ac4346824b021e0a842ac85bf0b8e173c28f84cd0be212442b78d07084a38b42d487b9087a1f7a125c2a30376072c0e7801305be043c15087d30ab216fc2e7851f099a0c92113cd2706190896121862f03c2072c03b82a504170e8c53941dd80262a440edc43f00fa076c0ee876f079e1b520eec07d03b610fc0f082431aee07720f0c21f002507763b78769078e1dca0e6c1a50cd106560dc892883270c7c42e41618bae11720afc2b9154d04fe24d83d88277021c15440b7802a088c03e80b6827327dc5e341098a5a1482083c449150d01a6101806881570b844314021817a26a2009c0150272004c08385f30156124423f848d090e07341108d5f004204243958d0103ba04fa084c139020e17cc0098d5f0482090c0af80ab021215ec21483cf0db61b3c6ce865503ba04ea084c3cf0dc9041e084819302be02ac03e81cf03961cbc3af810702c21dca083c5b1020d064e1e8815f020e02ac03e81cf03961b3c2d886d30daa05860ed85008283313c1d18b54815702ac084c1cd091e004a055c20b0326082c0f0815f027205842f98013044a092c3b38d5f0f1e11840a0878d00fa076c11380ab062a))))) (q (q (q (ReplayFast.packedGroup 6 0xdec1be84810dab005c0f746d391b20bcc43046d190ee249c17688f48d9f246c179885e8a7314e433786c0863f16ec18f46b791b20f0446a461b8c361adc1d08b5e8d9b22c4446889c8d9731ac1cd8c608d8b321c1cd8c728d77039c03542c180260b0235cc8a51116225445389ed10f90ab644a8889055a226a35bc61b18e51796224844d1295165644788bb110622e44f68896861f17942ca830e85d70bac46640ab8156242235ac6b515860e3c56446b587520e4459246af811a08622d4cdc70b5237441f646a98326266232dc65b038e12c426181ee8b5b17cc2d646a7811e0df2350c4b103dd1a5e26e81da8d230e2458b468d86ea38b2343c63106dd0ac615889e28d0b160c6e046818be619f233fc5c90b5919f658285ac8cef07fc0fa8ae48cd319a410081ff161d19a6634820315f51916322820103ea3072332c3ff07ee324a191c5eb06450636263818d0e3d19760fa8ae68cab35cc57e4651800a075a326ce5707ce16320d3c373034d191660681f918d1190e0a8841c8c7f2c341018cae84c30b4407382608c770c6c088802700d6039c15044d782a2135a31bcb03040632122e1c9ab0b8518d622488448c5f228445c8897108a17ac4f7400186de000449e454d86ea15322c2c5851231188660781f918e9187e0fa8c328c370e641ce8b628c271424545460f863201aa1a2c891068918262f9851f0b922842302c041054d180e424883f055a21022fdc5c50bae147a2f8c42710e517be0fe84b70c3607922f6c5bf133d17a61c48b8c8bcf11dc6ef45e3951e27a22f0c603072e34321a2c345101e0adc46445df9126229c15688bc8bb7153c6fe45d986da13222ccc19d035604d2070c319012e03842cc44f38b8e13cc2a7458d8b1a18ea2eac3831b4d17461ba855308ee15922e5c4b103d5170e0e181828b732abc12e456f8b3e15ba2dbc54f012d16ce14a80968b630fec1f645a987da0ffc6e345998b0e076a2cbc431123d164e5ae826d168d1626213843d1241161643689490d22253a2bec3f507fe2e5a2bac38301cb03946d34573967a2d1c1f98b408adf169404b456993062fb22afcb3d168a0e3c59f45598ab20fec1fe8c788ab331cc1ff8c888a9f158c2b081da8a970774035442182a210822a4c3cd079e18622a3c1c1030114c608c812500d514b600985f30a530c542d5452783e20c84088806a8a47068c290c19b030914660ba816b00d5102e20588e68a2331b41418bc08a1b037c25e4503825a046c1c34501825a046c03544ff823a04bc03544fd864201aa273c0df004d138606780cb00d5136624d84a117390b36252803513a90b2616482cd044112f6125825c85a70b4c10c414f829e04860a58026822b010408a8121070e12f4053816500ad135e0478380899f0b0406844c983363812263c31b021e01aa261c1c7016601aa25ec1d1070e010415580a68963018402e806a8947068c6b48d0f0a160ef2248c0eb0a721ada247c3e70e3d12362518de287f30a9c0b2806a87db12341f68bf507f22f721f6c3ed07de2f92246c9dd17ed122e046806a890b0a0c571447586fe0df4276841e868b224443c880f055a21f2000c001068911be00087e088d3000446244678002315a06dc00101b51176000896e87b300044f3437780020dda1c3c00112850e0e000853086eb000429442a7800211ba127c0011b15092e0008e16842b000472540e5800203920fdc001054d06ce0008e1880af000402b41ad8002140a0d3c0010991067e000824a81c300046a940978002176a035c0010365002e2ef88ea800300041cd839d136a0e144108a9480030004005402b8d0a24e2014c157012d002e005837514d5002e4108a7907462682000c36907b201ac15183870002119c22884530016285c6dc400b805201ac0ff802d0016067c31a862d0c1a00ac6a282148057002c03581ff0a22119c1c3800108a2163c01583ff001618d4316860d094e00b41638d4509b2038454989ce833f119c1c3800108a2163c014806b03fe00b40058a7d091612940ea862d0c56183434a85470ace26c41b18d4514d100ae291845c8053067c01580ef0706069c01489a1073626d20d3c467033e0e0c01584691c5a12241bd8a7680570d9c015419f833e06b403582a3026901ae0d3839d049e01ac0d3812b1326281c0fd41a780d6069c2a48367025627320d3c24f01de0e1c000819f034e119c2288453061606021ecc3d912ee28d44bf838913150f66127895f0752262a1c1c3870002119c540424f870620841c38001049e29ac1cd8a9487070e1c000824f070a0dd61c48a78869f189c300897c867f08a4110433988f6137a10ac00b154a29f425382c680d706b40cf8d2d12e2002c0d685d1138e085452184a700d6294c01584a91c820a7416389eb1b9208ec6d142c7805a25a2015c00b136200ac16384d6842b0e1c0008367049e00a44ce406b870e00040708a490a4600b4005846707e611d422e806f0cca163c522860f08aa01440bd84b100d507ee0058a2a836337bc11d8dc88177120c2a9400b83f604ac005407b850a2a42005c339091a002c0fd828300f60d9c1ba83f302660e0c242821500de2a844de400b86720e1c00080bb146a2a6412789b9001612340d8819f08d20da41c180d1152d02ee19c89e1006a002c242833f03f60dd465684a70266) (ReplayFast.packedGroup 6 0x30ca366c27f05d7080c0fc8aee832707e456640ab85d6213c0c980aa8d730f1c1e9881485d7064c175884e8c33101452c43cb879624421e1c6f510460f0c30c4689906e0f444ac409f8172027a343cdcb1b3e052c4bd467d9b921a1a337cae90575197622d896b0be1187669e8b7682e705cc0b4806a8c0709f413f8be48be304ac2a345df8a6e24c2168c06b05a21be224fc49f094a126c6684251964e2bdc5868af304a22c8a224cc4d187633041288cb8887b1124223884a885723a421588e285c3240c48d82e11219109e213843d11dd165e2cb82e985d20bbc170890e820f219c08345978d9e23622cac3cd108d15f64df89db05ae0b5429a866e8ae710bc22488708a53216c44c44ed8b2e249a268c877086221c225dc8ad079a22ba130ce8f04c1122e59081f7184d09860f685cb04c2069a200c9db08021b02073c0e704b911a62a98e410ac20a82225c5f1101910b62768d6288370aac6d743f382ea05ac23442e388ee12042418a9d0bb50abe6c28b1f07562afa0dcc87b107a0b8c43e41b3891610b209eca7b19862fcc1f98be08047008c1208529156204f40d98023140205e40bd86810aa206e4156cb671006203a0dccc8f18f20e9464441b38046280409e824303a2122c216830b05be06cc21281c116522e8412086b9097616520dac5730afa2a145c14195855e1b3209ec023048214a40ca813d004613420cac023140104f6011865d00462804156821f032a090c10e80ef0482008c04985ed027a1acc09b85df0c061c140da86cd0896056c30e86890372298a156c21f032a090c0118119024a090420d82ad06320e1c6fd41958046065432ec5f30836087c33e42ad94021aa43898c66832b19740118a011b760904049821d043e04f60118b050bda0b6c35986a9055a177c301813d032a298a32ec3990837008c20d82431bf6020404185fb0a61106e10f841a8b0b0de42a745298bda1acc1a2441b8046106c043845b0be6161220dc243130236ec22d84530be60d2c2c08979084506ce0e08dbb0916060a048c2250b55008e120851d0a36136c26e81b30a521974048822108360d1418d871f0d661584017868d153a05f4011845a8cbb06cc53b452983660d8c28e851b048613242cc83bd0d1a2ac432e882504f60f220d9c4dd09b608ec120851d0a36087410f81b3008214a41a2871106361c7c38d810106ed14a60d9841b8486106a0d9c21f043a137426d82410a3a146c12181d11b7616640d9848b130214a41bb871f0689122e052809d03ba36ba0edc089091506ce0d981da8e77037c1bb46238902188a39cc3851562021c2c2473787362f5a39ac8a105de22ea399c3a9163511863fc87f30ffe11843f8473182f637ea396c7f30ff21f8c3ff47298fd6206c3f344d581160e02268c515134a126c26a84d103a51356313860109aa12dc607839d16951c0644e85ff115914a6120851d0a36090c0e88093043e087403c868d0a521c0238dc24303a203842e389308e031c041cc86cb0e36115a32eca7f073635cc32e43c990fe220c1e487ec8e4f068c032472198ea080c57e471d847618c238dc9bf0d511c661c380a68e2f08ec0f7471586ea379a389cc61074a31aa20dc41b156205ec1cc441b870a106c5584711868a0414087801901be37bc14c436b8fea22a43fc40919b7a0dac0488e8304961bba387c3c911c9001600281d2870b0e145568c768e1b069c350470b849a3182384c045054d1c1e2fb86c8813305e400980988e0b1fbc3fe47039576080c5b2470194fe0e6c32a46ff8956372211ac513017e08d20edce0f03b50a6e2a7829a8227044c6d146fd83ee3032078c5f701e11bee2588dee8df3038c12f45f187a20f34405437186e210f42f846cf91a20b9447a434186821b3c46b46f79a460882377c58d0436318a174c90705d2249a017c02f0ddd0c3e29f830e8deb0f4449b46f38de60f3c1e088148de72d8440b46f1906e0b9440946ef930e332c1d18b7c8b0b147c3648950840b12dc10244d38b0a21ac2698336820f041c43446c7878624b235dc1510d4d183e1c58ce48b530f341e188de8b3b1fdc1e788ac82ef0684363416d82ee05b4035450b87722f1c285815c89e7054421143f18b9e13ca071c0e30d750fb62d483ed07fa0fc22b4cbc904da310a2afc55f0ad20e5c1d48bda8aab16742aa447188e2122453640e781ce038c307825a883f0f9c20f46ed879e251a375c8e50bfe235a1f2c40f07c91ba661583cf079a1fea330c6611322201c1e3880a8dcf23c41e088e08dcb21fc44283c711051b8e1dc83b71c92066c0d482c28dc30e8c1c48b8a8db700e436d45b7863616da36fc15108a5158e2b18df28dbb3a047248d228db700cc01a8b3c8cbf051c35746078122318c740433989060ce20cec19d03010e4e32f88ab0cbe0e4c30346d98db209f41338bba8db331241368bd48d8f06640c0402984fa00a200ec43100390c9600983248bcb110c2f241b983721b1a261c31d0985098629b826087d3103c23c8381003e11ec1f441a783b2069a36bc14b16d90b160e782c48da7111c43b46d1906a179443446c584fa09fc5e64493818201aa1c2c39b070a31fa1ccc3990d890abe24988f9055e24622ddc6d10da60bbc1788854853b0a742dd81108b63004c155854687e30fc42d88cc687330e641cf8c7686f7)) (q (ReplayFast.packedGroup 6 0x89e03b81090296047c0e38751067a130c1af83670486030c2e586a1051a11dc24180bb0cce00446d38227020e1ae42d4420b84360a94186864d04150a966be820b820e1b9a0a5c243065a047c0e3807702121d4419e84c306ce116c2cf870d0295058607c814d8416065a0a5c24301f229cc10f83a3032d042611f810906c6090c32083390cf20534009811f02560a8c03b81c7029620040688d5d08ba03940508d6302a208e41de802102c205646d1828d0589052e1218109067219e40a6811f02560a8c03b81c7029613840d180e504720a9433e8da3051a12a42d782c587da296436886ea854b01dc10e81c70486042419c81a301ca02841b18679029a004c08f812b018625940a882a5020e038c1628e2d14b10b164e182510892129c509839b13e9052e12181090c8219e4009811f025601dc0e380d10162011c11084cf11fa0b1436b4109847e01dc1b78679029a004c09582a3038e090c1b081a31356026c05082390c621044084835b06b2054415283d9020e052c45186a90ea90d6e2fc80130d7610b46b58d6312a20d6c04b815308f212242b282910a9a296405586e4821301dc1b0823906de18c44d5821d0142026c04981a30cf205340098243023e04ac15181c70b5e3874084841506b218ec0a886870b291056121807704720dbc3188415087a0e7c539443d8c6a12ea20ac2430dcd104603b836104720dbc31889ab0cf2053400982430546104420a84231386228c35480f902960d641524423820e10f441a81530a51105626986d10d5633ca208c07706c208e41b786311356028404d81a30cf20534121811f038e16bc70e81091336041c45180f906b218ec15d4361823e1384017814d8cf2004c121811f025601dc0e3845308b619d42c08423014215c40d18415082205340a882390a4e1dbc1b18361092635846d18773851a1dc652c85a88edf08e403b836f0c62090c07c862f8c5e29ca2b8c5710847114c22d8581023e071c33a8679048601dc11c89ab01a21dbc320880108460f9c6d58e1a8edf01dc3b6c1c701a202c46ba893d09021dae4008a768cf3047c0e380770ea201ac0658679005d0cb62d2832c8cf301dc3a8845308b608fc2c085a50cf11d4610f89aa8cf30aec121811f00ee071c263833d016200043208801019629da215c42b0ea100ae015867885a7012c1b980c3094e1ab41cd8988839b20cc29f8886811b02340e684ef05a518be35583890736080c58b4595820e228c31785950ea918d621d863488bf117c62f826d17f91da62538d708dcb22643724751993a1d44657475f90fa36fc441475597a632a464a83f50e011d161bf83428c6f1d1431b40bb88ee02ea2d9c2310b6518ee47f863a8a67219443a418d85721c7c35985bf0a66063419a45e197c60a046694571823e13821d5c1f518490e9e2f08570874b0e9c5bf8b9d074a2e621d3c3ab199e0e9c67943ab87560ea4664472799322c440378c1e89e713cc54f41e183c20a92113ce57044d1b9e45180f88b5316a437346b98ebe1ae4336872680071394001472799ea09bc62c46b998a609bc66c46918eaa32da30bc5cd0b5513ce0fa8c2c81db06a4076809e8927108c39384f285430c54582411183a2044424982a084e309c40a044bd8d222c7a1e9cbab07522cda1cbcb1f162e0e5c55f43cb8d72185c1e983ca840b127c1024319863212f221ac94b086a24fa20ec47508391d9e40285ff10151c3e46e870f10111d9604080c08ec72e641018ac4840b04f41028ba68ec3003400c87528ebf2cbc1378af68ebb37cc1718e60886f0f141e788de864f0d7c1dc4031886e00c2064c1bb1b420322090c2d5064e0482388c71110520f14496471187820f3c40e431b86361c441a28a3c8eb704040cf4759825619740c444418882239422388f4888310ec22088e88eaf2b4c1018bd48eab2f546c88caa8e8b07fc1008b2a8e5f08ec30646c58e8a09cc36245bb879e16ea306c36f0c62008a218c87b110e0b9443e442b97a609b462340098c1a0022213c42b084e23d421888ec885310a42208944885f10ec217844712a91b862888a9d1881110e7238510886f110c21b45d1873e1b82293c0bd1c690bee17d8e1485fb0bf442644e7839e139a268c1d104861cba1fcc1cb0a4d0d4e2df85d086770cec1a9437180820fe2001c267000500c6018837109a110ae21588e48ea70d64389475180d22c321c9ca0107251d3e19081868bbf037c2ab85df04b11d3654e8557021e119a192c0730649067e0ec8373033d1b1613d8cb28a231d0c36285108e9701d403980268e93083454e4747945631820dec1bd117d1d166828c668e8709e4139827b17b111360718258886f113421b474197a60a0c659450f9262143a39fca5908951cf655a828315951c6e0d184d7077115262a482ba877f0b0c1df46898d120f341e7883a8e27027c1de4705979e0a0c64d43198632096235cc6b910310cb619685f8859f0b3c39d4437886e2552371ce810dc51ae635c881680bf017c0604521877a128c290461d8c3a326a2bec1871b361aba162c2c5057515ce04e80a5004d153e1468e8c820f219c2b981068a93153c337449389620a4c24943c38a920f0a168c341015615f41f641818346066c0c0428f851e0a4416881cd00d51b3636687048e230c5c18c80aa8e0b09fc37acb3303ee) (q (ReplayFast.packedGroup 6 0x4b40a78e0c825b092c09a40c38b8e16fc0d380c2824316fc14883188237209c37982b706d50386015812502321c62048c3ff091900ce0708c5d0122302c0fc84b700662be42368c5f0c4e180427a4033823600cc5ae8035177e00ac51c81148237038462e8091181607e425b849b072a038462e851718bd0386070836718a103861cd8c5e8123046c62e80910476038462f411b98be046c57c8091045230dc111846d0c4a18cc101849b09ca082400380d08237317c048823700b208a461b822f0446072c51c811b188a080409683a316ba087c6258c41024206e404e81c10642152a096c03b007a2d745df82791af5046e048823900b208bc0e58a39023604b40358a3900ea0c841d1871916b905de24d8203069e11b2048c63118aa024462e815b15f2072c6f984771cc2120409985da82b7126c1018e888123317c04880e18dfe0e6c62840919bea2be428d851d039613046f7804902ee2d7462f84a1043e0904625839b18a212ac04880d103fe311406180e102b602aa0bbc3a318bd05ce15c824682c3058417982f110f9058641e82ef10810266011824680fb03bc23e403f813200fc256815a807f05cc04c84ad0616004c0c4818102ee199c110800f007e0c4c0d28467061601f40b081890b4208840d580ef002606bc23e83c2835f0aa44ad41ab8a5e0dd455b822d12b506962568d210776081c4ad852f156d05ce6f48099861616bc105846308f201140e38221143a03bc23e8173035206bc47e8ab701be02640d24173861616bc105816902e606ac29841738b5e05cc685861684170c2c50e81c7044206042d7831301de348423e81e180560f0a0e3c30b014603bc3048a1d1ab6056c23c8d5d0786070e1af83b6822f04042bf40ef81de028408b41b78a42358a0cec5bf0f2d045e08b830b01de028c6ad86411aba28741b183b70785045e01581b70616067425485af044211e40778013135e06940b98117041e040c0ee4117836e0c2c0ce84a90b5e03bc4d78479044206940b98247022e0c220d2c22b034906de18581b7038201d419241b78616067423c8177030208841b380470a8e051c00983210d5e08a41b18064833b03bc015819d025602841858309048e088411589af0b5e04640b941a591fa0bf4123419d861605dc0c0836701de004c26f8dc906da12fc02380650642151a0b0c1a50339056e052866681df0d9c1858013062a370426e8e31048217cc185801302b603bc2db82ba8223180c38240ef82b60904121830b0b9e175c28480ef143a141c15d810f038205840b580a5013a0fcc088801914c208746cf41618382043c185850902b60884161812b1741056e2f984eb0616004c0ad85d70a1203bc283850509d229dc121817502d6029404e86a1004601542a5415b88fa137423e830b09b617cc00980910d1a399c1b68022800b12840024159976e0e3c5d94153813e14c209bca9f040213ca09ac28f01cd01c623d847700e1042637c825f003e0152083c391190103be2e0867e81d3025c148846e81a300b450d405580aa0302065c1a301d9030e14a81ec81772e54662839119bd02ce23b847b0b7101f60e1824480ef16141f8402b80ee00ac0518d650056028c03e8077038e034412183670c821daa050c3391c5901f603b807c813305f4160817280fb00ac0e380a10206040403e8099017501f60e38d75099e01f4268872b078e1c92050c0b3038e028409a40b3825602ca05dc3711a8e0b02059c02b01461db41af81c7005603440c082ff0b86362412180b31aea030c05d854f041616a205dc1c71aea090c0b040b581b2157c1ff8270816324bc1e08946815f0a642b18dfc8143042c08681e113a1026e00984af012100ae03b802b062e17142e68d65043e026c2cc82d31bd216ac18d409b932a00ae03b81c7017602bc00980cb0136028417380b50162032c05d80a100ee02bc009809b05ce37a41b3823f005616bc0ac86370cd2041c41a815310b500ae06580b10142199c23c8d63017601dc057801301360b9c23d8dad1bd203bc049823f04861094229845b06860d2c09b85dd01f2196401585ff0a6606dc0ad8e2b0651032e0588077038e35d44d58108816b02d430240b1817602c40508077015e004c06540b1816202bc03b81c71aea1bdc07440b1817602bc00980b1014201dc065c09b01960b9a015c2b70055032e0e380cb054d056612180f8816302bc0e380771aea03444d580b10176132412181591b5a114c37b834282b3120c19c893c82971ad41cb40af88ca01dc0578751043e04261b380bb00ee071c12180d10992118c23b865b140203e2057c465043e02ec03b81c704861d4406880af01621324017845308b616942cf8001067219046d68744817708fc0a5801302120d7c1b3811f025601dc06180bb0142199c23c84ad09c2068c15d82a5077a1c6c285813902b200840a9828d01562964220842a854b028433384ad06be0d9c03b811f0256090c15d87730026090c4b286df054902ee03b8109038e35d44d5823902960d9c095824305760b14350828d01761dc2162c013058a03e444c86cd0b510b1625685531c8212242a442a58b5e03e445184230da1089e1ed81638406058a105c3db07ba19b40b1414b847e089c08480770ea2047c0e3806b067a052c15283670486082a152c0af100211d423c84891cf1) (ReplayFast.packedGroup 6 0xccc08583cb16ce11842ce806301ea04341e38cb7131a327a086c3cf0e69042e3b383e11cbe0f3c367889881cb004c03c817f1a6205d410e89bf06ee0dc40728d0108fe042c086857280f3340423f8d31008600ac4d3813b130205446d383428027010c00982e70026118c23f847b013a36b403c41b7922e22ec22388ac80f305241f5841d0b921d8415540138056087c009804300f206dc4d389810c86108429a8da6836f087c21f4079843e0d7c043813b0946148c0c281c51bd611e41bf81b719f601e21f8c74107df09f413f806287d3319c5868e5d19650f9672486e28423084412343c197960f941b3836906be2f2456883c117890f961cd8bc287c70d9c01143e190fa17fc441432f95523232160c5bd065e0b620b7c16f05810f2e366889882b305645de431b805a27ca159c0a5008d09ae13c826a84b70c6c2a84233839e169c10f802e839f14bc70f40998cc220e415983ca81130c2c2978e410112096c12f81430032007c00886c10966299c254847908ee07042a384c7030a06fc2d0859b1aba29d404c81b3063e173c28f8365048e32841e1409981d208cc1238507018102260a38e211c8212b423b852f039e0f8406f83e3061207043a6810301120a2c11581fb01310f8e0a38e21043a17c21f0c1471c4208742a341b3802606ca1eec59b012d07c61a981f087b7043c19d41df82f2077a1ecc57912090f5e10a837087ab2c1c1d18aba80b7016c1f142e185c2235c46782e511d10f36597815b19b103ee01a80fa878f2c445168c1e841f00ac0e880b7041e0f1a194cca106510f1e0ee806a863717cc18d43c18a2e05da1d5c3ab00c60efe1368032875709bc22c42459b06018c1228ad8826b04d431042d182660b441df8369026b04d41d543bf85a204cc1b4862085a304cc168839b07c10b461cd81f5040230c2025c04b05a1039602580e48777012c280412d809604b21dcc04b0a05076e02581da8213012c08440e9809603a21d7c04b0e110e5e0258604872b012c2d94391809611321c3c04b0e310e0e025871486ef012c28c437580961c321b9c04b0ba90dc602586f881c7012c071416d809605b2000c04b00010d86025856e86b7012c2984359809613fa1aac04b0b950d4e02584b0869f012c1fc40db8096036a1a5c04b08b90cf60258376859f012c1c3429580960e0a127c04b049d092e025824a83f7012c0fd40578096015a0d6c04b0359025e025809680d7012c035408d852a08a404642b7809615d2131c26304f22eea135c27b00c508b6007869c82e709a4135806282a7012c080810302d2054a08bc0df022e0adc015833d045a05cc025851b059e093a19ec02b0a3a0ccc19c8749048d0ade15b8333057508b6025820d045a1cea15bc557056e146c19c433b8096070427e432d8022094c14e43299d020efa192c04b0b7e171c2e782db0e750bd613e803505e90c7639b8bcf063a0d9c5ea431d899a0c743ab8bd715a600b439b8bcf131a0d7c5e8431d8e6e0da45e7431b80961a3218cc4ab0ccd0b1e41784f71055071e01580a680f3144c123400985060022025c04b06ce01e20dcc4a1058d01e62fd81c68097012c03c81b9073a26ca0dcc39b009501e604981b900f10c5e73386fa862b20c41e28934822713040894313974a04cc0fb8ad485fb027c1dc42fb8c961852179ca1d08f90bbe1f2801f17690bb63328b6e85c7050c20c8a551a1d0b4e1d784e306750b4614985ca834f18c46f7836e81fb1a5435240d78746000e140839f1732000c5c9805187d2199c007801108e1000e0288b43073e2e6414080d7173e12b41ea803509420d7c6c48b731c822d640d38003057a1b745a940d780a22d0c01a839f1732128414180d707ee101c1aa862d0c56363434a80fd118e27e2028cde9173e0d7c5c3836902562b1c5b280511cb9000e2508002859b00ac34442c38116027c1bf4009806a0b344f280090c590456015811485030e2435582c3073e338c1688a0319d2127417182ed17d60b4c65182810b2200d40eb86290d46028c344851509f208742728c3c81cb05d407242ed808605ec173c02b13020412171c21f05850b4e161839f19c60b4422d40d78ce2035a168c02b0d56280c168821f14390b4623e803f0086029c5bd83c2858b087c30442c3874617a2153c5cf054d0b060dc8370856f28a428642a5893225f20c6c1c90319006e00d82a4824310ec21441158372045208bc5cf0241042e0858116837f017451241bd837e00ac0de42a985be0b42153c5d306a50a96006875285331624276428f890e0b8a138c01303821d3a058c0b1079a1b1a122c3ef15ad082e20688b482c30584453888705da212a104c1c10889018e5fe820b048a018c1b48ade80c7018c5fe41fd818e19ca031c27100c608245fd406397f60a645f4828f0086277c5fe81fd0996018c1c4839f17de2fdc043813b02ea18c411783f8851f08e4147429982ee2fea147c63103f909c61d18b46848b2ff41b3820b87362f92104c51717f907f65d681fd096e2ff41eb84f480c307641b989a700ba018428c40e1837201040bd80e0840f068c0cd818283bf05ec2d741b98372071e18e8317035d06e62fd837303b204a41b3812b004506be01582468357087417d82370431069e5ac8b7303be2e4a0d2c1470bbe0b5209ac2010c4104b600980e304be)))) (q (q (ReplayFast.packedGroup 6 0x2d43918133017e096414681f3114102fe2ae8140816b0b8c29c80b4816f062418e80b7050618741718b6e816f38c40ae83a6814701242a38149031210940e08ddb05d2247c4838049124e15ec49285511b321af43238d550492296204fc0490a8e0704015809f007e070402489151bb6249c17485450aa22dda04fc9150292365c6ed809f124e0ba42a28b3b17022dda04fc915028a05246cb809f0a722e0452c409f836a022404f8e310701027e59d855f04d22d6c0a0838f16ad026e1578ac50e662cb203cc68b08d501a62af83a701aa09a407b82fb05ed0196015844a806f00ac374402180ca047c09982b903820c14120804900560744034803701de00fc2fa836f056634541e1802106ae0c8419d809b030a0ed415383dc80d30904225403780ca154401581c100920c1412082b9023e1ba4099815503a229640c58069034606041e18e43014a004c04f80bf0ed2034c1aa81f302161a2439385e10a8200dc0314069842a0e42032c049060a090401583090aa21444225404980560744080810300ca027c024824107850196024823706b60684034835b029205140b48079009201940c68e3b060a09043578e110c8238c46bf812b1882109c09b82ad10f232240198287185d0196024830500f2040408181c10eb6088411b80650cbe033410c4065890207b415c89cb0b7e0cd2024c0790202040c0e0802b03a2028c032875b025602dc06d8b8f0452086c7408247024e15f4688818704e20ca423c848909de05240248a9d0aa616b46208427101e0fa4218859700fe1ada06dc1c10206040403c80650256039c05bc1a3016e0a2c147835480cb019408c80db0442045409580130045054e09c8b0481b7040c08081790056028c0e081d102fa054c04f80da82fb0c640174153805604a40958a0106d50466015824700ca040408180b701cf046403440658202040c0e0802b03a2019410781a1064208ec03982750785019610d821d02560704051857d00560844688810304e23424039806506be008a066c20f03b6043c1aa40a382fa05a408088510206070401581d10442083c051835306aa0aac08781da814704ac01581d10202040c0b481c102fa214411080cd042e07ec03c8489153a083c12384250e3e008c1f1803f14e2280422180a2819b0404428817d02d2088403c88fd06b5028e218875e80f304ac05182ff028e162c0808103038200ac0e8807904820cd42df85bd18460b0416d82ab03f606ac1a98153063e097419c839281470bfc0a381010206070405b89a30d32131c2c380e680f30bfc08080790146088203cc02b048e03342a881470202040c0e081d104260aac0fd804906a60f8c50082ad0bda0c7c1a280791611028e0d2819f01450a6e71f86b282cf059c14f4277879a33d2051c1010e3e028c35942758202040c01581d1013e008419d41b3861606ca025c1a10095033618180cc82a3121c0a8403980720c6a132c01f0659006e00c801a81db090c07642519262051c29b82d4848b00ac0e84127824e1d72057c10f015d077e02082e6835306a424783448353127c09e8ba70ace12dc0d48062826b077c0eb83ff026908fe39182010279077e19782010c3d075e1e0820103ea2ea20e2c063006609941d541a9840239f409f4171917200ac1e787fc819b2adc12180890d09020606689bb0102020e041835882df09e4139873682cf1c7c2b08a9c82cb179436986d082a311dc24081e9053504e626d8696825b142428285070daa2542086cdef140a147a02dc5d100b62e6a076c5090a0e1a4a075c631098a0ef2074c24105750396099864481a301c46e440cf96220e6c58540bd8cee1bf457d40b1837a0d3443040a38b7e171c2e789310679025e13b827500c501e606884a50942323a034c16f0442059c0b8806a80b71744307401380860da468e8012805b025c165833c802701e4009836706be340423c847b1aba00b402d8179043a01a4051812b1881028e0bc81650bbe04ac192875b0d6501a60ef817900d2090c09c85a880d336d42258b05197624c454e80a280b7004c02d80131a0211e46ae8079005a087c29183270b5e36dc23d836706be01a4058821507ae08742d482430147109c2d480a304a102c62d780cf043a109c2d4870f160a091449880a381d207fc076863e80d3148c6db851114b20f5c067821d07862c1449889d3079603a2016c069043e00b2034c04305cd00b603c801300b6010c680847b06ce0d7c0518245016200b42d78d0108f2357424a803103ae18942fe80bd01ca01a418e83f7195103966728cd7118233ca034c59111ea0e2414083cf00d2335205eccf70712339a058c5af00620fc2051c5af0126028c2888a5901620d040188740816308741988333017a090c09c80b0817b269c05380810259028e42988e911c634fc46b823f0482102a03cc01308a6004c01f8450802701e4051801300f2113c0bf817b1a0211fc23b80431a3a10941b3835f043a26fc07280bd01d603a40df889914020a8c07640eb87860edc17e85c9119603ac39f40ed848232ec37985ff0de20f1449d82e5121503a61b58cbb0dd102f6021801301ca020403c817f043a26fc227816b02f6340423f8479092a11dc68e842506ce0d7c209837f00a20ecc05e80e901d9042e34482c709ee1bb2074c081035206fc20d82a301d2) (q (ReplayFast.packedGroup 6 0x2b2204ec03108aa228a049c02b1c85021e115820d06e101ce65a80730736325a039ccb5005601cc5b9804305020e7c09d8caf02f6014468e869080e7024c65a83a316e5016612080590092055412181d100e601d404e861306d20db40438ab108fa1544013821f093e034c28880c4813b02742f9805900920da41b6855107322ac41688425043e14441f0409d80b20da41b6873880b301640a3809d015e03c41a240af8382012408784030d66131c2df85d90a3d027602c81c1028e027411e834503d2033204ec1c1028e015c0578e611be60a5c13284c70902090c0e8807506d2009c161809d14ed01660e080490486038c02c823b015e37cc6fa86c10906179c084870706d203cc05f859d00661d0a02cc0e304760c2402c824301d5038e071823d068a1acc2df836d1be1038e0e0824301ea043c38f86b3053616fc071869306da1b2207ac241068903ce158823f12320ad446b40c581f60f0205bc2330aa1023669d80f70c5611cc07e407b809231c2029c4a5016d013e1f78119006709ac391832b006602340628aa1174e014c0d78769043e1b6c0e986250c7a088c09989fb009e01ec0f140c58aba1842046c26f026d00ce1358723043e06d40198ba715420e74308407980f20232019c2a300a600ca046c13303e600ca03cc13101d20a4c11d80c307da01e409e851d0a36130418b824f037e023420b811480f304cc01984cd03e61c741b7403384820a8c1f6842507c205c412082bb050a150c03180f301ea04dc019828d174e01e413e811880f304cc4fd82a307da109410f8769036a074c3568625018a18f40f2865700f2002c420413784da018a08cc2ed0639045601581d10232372408a822106ee004422a4119849e105c1508450822b0d840b6845480a70454029811881ef164403840538ed207e40fb81d902660c4c0f98b1d09162c7c1b183fd162a2c6c25c805301ee0ce41f3853d15ea04dc58b40f783ee07e458e851b0a3a0a5429e80f6823304540ec8118822b04540fb813302720ffc1cd8adc82730e6c59a411583b2045209bc52505a5049e0fa8aee823304d41b68654822b0f041ff813514a20db4584411380320dba085c30d01560c72082c45b0209041e1018b9c820b01f44514005892e347c0024103808a025a016c51b0a3a00b2073c02b01cd0406146833106660982065c041012d02d6555802e814f3234584817718f901b64be806d0d360f1446140a381461c0a043c385010e2ac2050cb0d183606e46584099819633ea038c4a10ca10066050851b04b500460088071060e00ac00c4071802201c418384ab08f2137426081cb046206fc10f82bb03ce04ac01583c306da011c69084d7069501c604c807109562ac204cc21f002101c6008830709ba00ac123807106c63922038c02b09ba0262008c01100e2029a008c47b016a03bc080801104bd040605a847b0dc20674089823b047237f468a8e490cc101c609880711a4a08a4110823904760b3c2d787310e7d029e05a85af08f237bc00b82190442018601580608033137412340118022007c00c8def081208e40538220816b0c0408085af016a087418085830a1e16ba080c583060216aa07bca0d097903b6360866e81d7091c6f78a0508f9039e123832b0441036e40883cf11e903560158710819b08bc26381f080bb07ac02e80ea8183091409c40bf8fda0f3c441407980f215b2057c0af1cc102ee05d8133191d02ee094802b00c60db467c8201027e189c300836906ca334c66d82a50a2a1ba205bc4a1141d02d628e85a50bea00ac19f8246814708040ff8ac6813f126c0c8400380062e7204bc0df0092041204ac3ab04f6071203ec83502c901a636480c080ab012421c400b8016228200ec02b03a2077403980550675002e005821d043e007401581d1013a02940ee806900e60c84013833b01da01f404a858b04a2054c49840958016087c034892511b20ad4174836902661b2a034c00b043e007401581d1013a02940ee8013122a012411d81c1005607443798e2f06420cec0c2806906de18c41d8862e80d338bc283823b01de14741b18def08a20e0c1db840f03e50076015881707a2248a005c01d0d06192446c800b00d20b7c02481c1012a060c63881a3028e05146dd891f120e355471e824911f61c7c057815103ce01d41a74095924a007433d86bd11b201a416f84251b120254493809f1b31025648a88d90a8600fc412401d80d200741858926803b025448a88d90a8a163c005806900920704492855100c6007417f890713da23ec5948369012e27f45b48c79081e041a04bc8d9056a228200ec92500d2025421288d9122a0b7c48f85771b3224742ad801c812b24542c780490382060c6388147123e0a6404b400b922a01a416f80490382236404a89270a8a028c0c18c71028e247c14c83d9120e1544031892500161af4323826d1aa9028e04a855111b2245404a89270a8a012403180a3077d027e2bc809e814701a417f82bb051a025449288a100d2109448a88d9124e151416f89070af2002c36186b1054604cc175856c813f0bfc4834097920e1a3c48e4095861601a646c80490a8e05240e08d97031200ac40b8155013e2454051858f007e025404b8b81011238c40ae806902b205041d183f50175025e02485470382376c48a80a3007e02dc6cb809702e6) (ReplayFast.packedGroup 6 0x7840108027035d017602c808080af0da4026405185060f02026c05715fa2c1c1cf838907aa2c0c57f8a0300a204e409e8b09160205540bf83c1009a022202bcb0706920e6c57e404f81160eea00ec0750039012e0728898808f066402540458092077a01fc0bb166900f6024803d0a3a146c00183670032070411d803f00f2035201fc2b703020dca01ec363035e39240f04035827606f407a80b0804f0d9472440258a56155200fc0190006001c288816a8037015c0b340159c9203e2005c87b1106221c440838d10f9000e00a803d09ba136c00580030482141c00d85f3021208ec077824f021a00646e2819d003e008a00ac015007a1374283801b036100560058003004600f40138363197600941b18cfb0032137426d82410a0e00542288379006a030200ac1a30a4601f400a858b01561d040504015834613540ae8015083d009601e83631976002c0018023004e141c10f804702b200bc26e824108a20de4012403d8016000c12080270a0e006c23e85ed160a08ec1b7860d034e047c1518045043e011c01e817905fe00fc0ba40458016000c11d860d0546141c00d81a708fa090401380450cba062401e40458016000c11d860d05460dbc08f81310a0e006c0d385ed160a11f41208027043a00f40be80a51262050c0bc8185007f0ec40768900807b041403e81710e02054c1e788a11176211445a81bb05e2021201ac15d0a3a092a012c0c10576095c0ae401f8576086c03b845280170db4283807500160d940ac400b8a0e002c1b283b680170d942f680750016007c0018133063e08ec582850708fa090401380250aa212ba012c13300b233ec0d180750a2a0094546805f05ba27fc45b830d012a0aa41a2810b0ab21d1a012c13307ce286401283c103ae06540d48170804b00d4012819505a20cda012c04f026a0812005c01f01a608ec2f6850708fa01d40018241004e37cc73085e70266016414e826501560f9c186810b00e60464288809e80070da4283802703860904009835f06ce33ec724847d0a3e2c1405481a3099217741518025037e017414685e7151a088416f82bf040e109400583a300060ab42c980be8017117c3758115101e05cc06d818f037616d418740038006002c0b1817280170f3c0058203019100960098367029a009c1af8cfb09920a8c1b380b90336068c283847d0036004c1208171036e1c0401e85b117420b7c1f08169041600941e7800a807b001422d815304ee0f3c29f88ba805316ec0a84027805217cc2838049007a0114283801b005217cc01f806d0bee009c01e80490b7a01f418c80710156053c04b82d880e32dc4041807280db00a42f9803d0092141c01f802f008b2dec0e3403f8092116a01ec0490082011422d802e804f141c00d812b007a086c01485f70be616f4283801b004e02e45f88507003600a42de85f30bee086c01380b9011e0d6a013c04909ce009c06e8956807b00f402280230476069a014c5070a3e001e09483670256008c26080490d7e1c5a002c01306ce001c0018de900260d9c1af84ad06d201b4003802919fa15442c78517000a02245608ab5131a09f40cb80711c8213942718ab9158608a430340058a2e163c101846d1c260012014c4d919fa2d145c48ac916ea02bc13e83ac800f01b468e800f0aa2163c1b4835f002637a41d1803f000e022456e815709360bd415e838b04420f9459284f106fd001e01f83a300da0d7c6f480c70406020c24d895d0cda001c0148be6807f0e8c036836906ce37a40398b3117f2031c0ab803f04fa03da036c06d074601b42a885a71bd2004c1b48cfd06be0d9c07580d7074233ca075c06d0aa2169c1b483a11659035e06380d70742335a06bc2030cd501b62a882331bd2004c1b48cfd06be0d9c26c806d168a2e245ce8ac9015e2d6c136898501d501b6009836709b215442d38de906d233f41af839f0006035c5c28ac50ec601b201fc03f0aa105be0b7827d04f2319a0b7cbdf02de0f0207ac1bb01e9060e12a854e813309143a5405f848a0262015c02b00bd036e01580da817f00ac05f40b1805602c20c0c02b0d2505f6122857282f709141ed4179848a0cea08dc02b023505de0158314829f09140a74175848a082203bc24500ed05ce015876682d700ac1e44169805611820b2c02b070d0576122854882b30914389415380561cb20a8c02b0e51051e015869e828b00ac413414180560daa09fc02b0de504f60158432827700ac1a64139805604ea00ac245002904de0158940824f00ac4d341158056397a084c2450449041e015880a804f091401340fd8056207a07dc02b100d03de01587e481eb00ac3f440f38112080c03940d78a2e035a078c541019d004600c801081d7182c0ea40e398f619b464540cf940200645288127161103362178121086902260678b110746004c55e40838746126c1b48b11040607f2034c0190bd9015e35f828f03dd000602b80190001015e000821f0a59000616280010be61b2411d80570486269c4dd8765010500062f986c900ae090c58289a70001015e066816b02ea17cc121808900b2015c1dc80ef047601a41dd40898be603340b5817b02ea090c0778241047606cc071859b01120dd42f6866e81c703340bf80ef05e50336188821f00321a02042c53f0ab60212062ce310aa236ac10c40af820e))) (q (ReplayFast.packedGroup 6 0x25c1f780230009000e00380010006002c000810300020d9c0298003003e00841f7808900e60c741418a2d02b630846b68c9e800f14bc70f800080070004003801f02562a840108367001a0a0c0018004801b0d9c00980048017040c0134007803e0004081803504d60f0414183a316d1000600f8011003200340158017000208a4003802700921b844df800b08ae00c436240018022000400f801900560054014811701960882014c02107de0c7414184b4802b008405e827f019d0006008800d06c60002008c011001a08dc20280148047008407940158022003400a801f0056008444c827d0d9a004c29780df0092008a009c0210025008e091808719fe088200ac00d046e004415d8011026204ac006828d002a14bc04382350281005600f800d005600e4200802c802300ac0078022801b00ac01980370012003400c8011022e025c0208028801b00cc004803b0a5e34d40158033006e003400f8021002a09f40098004807700240158033006e003c008c2b9002100de00780330012040400f802b004200dc00c83ef02220c741268485096900de01980090202007c0158021141600dc13e803b049a004e0098203032500ee0108ba5145a2b5201bc021011222641268036807300841f7811111320932006c01f09220a340598e41005a037c04b800d030500ce0078032806f28b460c4033805600cc0108027001214ec6dd81c906aa033c00240238042007c01183c104fa3184334870b07ea0fec632816f05de2702019c02102be0022015c00f016e087c01b8039003e2a841f38033005601bc1e98283073a2d3a015c02100560ea439e4039806e007c01c8769154228b46138283174900e60108ad505062c8201bc03f006e00e401080ff145618b4022866303fe186c0238aab0e4500e613583c1050600ea01bc4a7004200e40e9824d0c5a198c02380b5006d011e2af809101b1011604d814b155627ea01fc01f04d601445dc403b873a2da201bc39d036900be14183be804709cc01b401d84c615a200dc4690575004e5d481f715b5004600f8a59031600b2007c01100921afc1168013001e011453b83b11ce20d72008c12500920044009835b072e2a0c53b401180260114017400f8252004c1b7801b025204ac00f800f00222bb400280f10045006e01f803b0036011c008c0110039011e094801306dd00fe09580130252044c023403b8026012435f8129044210241b74013809208b40958013020600fc0d1804b045e013c01d80c50441013e01f804b045e006c004404b825604a41b38a010009011e10f8041012e00ea00dc0490d7e08dc00d81ea807f012409283ae8037043c15c823705f2006a015c03f05062b72008c3630055002e008800a807b0e94101809a8077310400f403784f20c7201ac26b00a2323a016c3ef0231009e288801e80430014099802106d22ac400782b5003d008601d811d025e059400e8021004e0022015ce490011005602580048003000400a40298002039a011c0010599007e0008064803b00040f0401780020ce2007c0010125002e0008dc8801300040d7400780020342002c001006d000e17586f48003001c0008a770016002400282f3000600043ac800e80130d7c001813306560b7c00582a3000e000465d814101aa04fc0a280090bd60c8c0ec86530c9e1ac431c801f003a005c11d8177028e39340568c12803f000c15181450646193c31c86530d6217ac27d8509028e0f7c05680fd163203ea00ec00b08fa003e003845b00fa003a00bc0490bfe109403d83470241002e1b3800a801f000402d400b800e000453b40038482000c00380010236178a003c003000d0026000814c800f005c003800f0012002a007c007001e019c02b4017800e003c00083671561003e120811a8017000428f85f702360504026823b1402028c31883a3018e038a004c12d14020502003c23b048203a40878007007a35a40e0806b011600ac09b837f003a11e41a8836e800f001c1be86a701160d2a003c2410002348c1108007054600241808035028a04fc0a089610ca61ac400585811a82320c034866e801717ac21280d500fe05dc2ad856b0a8610dc0834009848203a40008d230442001c18686ef0592094c148802d028204140278098800f348c0008221048208ec1bd80c3008e001c146858d001212040d681bf061a05b403d400984760dec6918007051a16341208001044204b41bf800f002e022c6f7817b08fa0c32003c1ed0c4607aa000c00100ba04cc000c241000e087c004801f0006000401e800b024e116c0a080290476069c71b401f86ce0022005c42500fa03340a480548013087c003800b0006090415d8285160a04ac00f82a3000214541448023063a022403980f3093617bc0b8816b0c320022011c2e10b2e2dac09f400b800e090415d8b050002087c00581610156087416b89bf051a0272005c001000e090410f82bb050a2c14095801f0a2a0c740448073093617bc07981710016002661081cd0011002e0b8821f0256087420282d714b2002a00fc0010aa1001e009872f0046090410f8019000e1d0c02c801e8047004c011871d0476087c000839900c237bc0f785e701c2145405383c100be0ab41ff872080bf00e4288805f0a2a28ac63c808d18c1017e5158c7680b30ac408a4057809a015c558808100b2) (q (ReplayFast.packedGroup 2 0x2408f80108003000452c802f08be087c031826f0015000e0008a590006006410186d8800f007c006800f000d004e0008021044d004615d85510b4600941ca801a801b008410082030099002e1d18b38800f000404a80190039000e0008021011209f41338ace800300040e780010006010c00f8367043e) (ReplayFast.packedGroup 1 0x5000e007c0028001001e000a000c00f00120064000400980120014009821f000a3624010803c8013001400984ad0656))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20747 : (runProg 6 (evenMask 217) (s20747,get4 s20747 0) p20747).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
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
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h38 h40 h76 h82 h84 h86 h88 h90 h100 h104 h106 h108 h118
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u36 := (R u100 Z1818 100)
  have u102 := (R u38 Z1924 38)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u100 (R u76 Z2277 76) 100) 108)
  have u112 := (R u108 (R u100 (R u76 Z2286 76) 100) 108)
  have u124 := (R u108 (R u100 (R u76 Z2288 76) 100) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s20747 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4805,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u18 Z985 18),Z6284,(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R Z2157 u44 44),Z7296,(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3320⟩,⟨⟨(R u65 Z221 65),(R (R (R Z5228 u84 84) u90 90) u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1307,Z6580,Z1307,Z1307⟩,⟨(R u113 Z2530 113),Z7666,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3739⟩,⟨⟨(R u76 Z486 76),(R (R Z5636 u106 106) u124 124),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u86 Z1535 86),Z6823,(R u86 Z1535 86),(R u86 Z1535 86)⟩,(R u63 Z2826 63),Z4142⟩,⟨⟨Z718,Z6006,Z718,Z718⟩,⟨(R Z1922 u102 102),(R Z6999 u118 118),(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R u127 Z3153 127),Z4502⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4878,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u118 118),Z6404,(R (R u86 (R Z1127 u82 82) 86) u118 118),(R (R u86 (R Z1127 u82 82) 86) u118 118)⟩,⟨Z2345,Z7352,Z2345,Z2345⟩,Z3463⟩,⟨⟨(R u86 Z285 86),(R (R Z5264 u84 84) u112 112),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1393,Z6670,Z1393,Z1393⟩,⟨(R u49 (R u18 Z2548 18) 49),Z7708,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,Z3800⟩,⟨⟨(R u76 Z602 76),Z5746,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R Z1627 u24 24),Z6847,(R Z1627 u24 24),(R Z1627 u24 24)⟩,Z2912,(R Z4210 u84 84)⟩,⟨⟨(R u79 Z747 79),Z6064,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u40 (R u38 Z1939 38) 40),(R Z7036 u118 118),(R u40 (R u38 Z1939 38) 40),(R u40 (R u38 Z1939 38) 40)⟩,Z3215,Z4632⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5062 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z6454,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R u38 Z2362 38),Z7567,(R u38 Z2362 38),(R u38 Z2362 38)⟩,Z3572⟩,⟨⟨Z349,(R Z5420 u90 90),Z349,Z349⟩,⟨Z1464,Z6722,Z1464,Z1464⟩,⟨(R u113 Z2624 113),Z7755,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3875⟩,⟨⟨(R u15 Z634 15),(R Z5844 u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6895,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2978,Z4350⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z6112,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u40 (R u38 Z2032 38) 40),Z7107,(R u40 (R u38 Z2032 38) 40),(R u40 (R u38 Z2032 38) 40)⟩,(R u127 Z3250 127),(R Z4684 u107 107)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5144 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1287,(R Z6526 u118 118),Z1287,Z1287⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7633,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3637⟩,⟨⟨(R u65 Z441 65),(R Z5563 u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1501,Z6766,Z1501,Z1501⟩,⟨Z2700,Z7807,Z2700,Z2700⟩,Z4020⟩,⟨⟨Z696,Z5958,Z696,Z696⟩,⟨(R u100 Z1848 100),Z6974,(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u127 Z3057 127),(R Z4418 u90 90)⟩,⟨⟨Z935,Z6168,Z935,Z935⟩,⟨Z2108,Z7134,Z2108,Z2108⟩,(R u63 Z3266 63),(R Z4732 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4819 u90 90) u106 106),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1046 u17 17) u22 22),Z6292,(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z2300,(R Z7330 u118 118),Z2300,Z2300⟩,Z3351⟩,⟨⟨(R u65 Z232 65),(R Z5235 u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1364,Z6600,Z1364,Z1364⟩,⟨(R u113 Z2534 113),Z7684,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3759⟩,⟨⟨(R u15 Z531 15),Z5662,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1542,Z6828,Z1542,Z1542⟩,(R u127 Z2841 127),(R Z4164 u106 106)⟩,⟨⟨Z722,(R Z6022 u118 118),Z722,Z722⟩,⟨(R u40 (R u38 Z1927 38) 40),(R Z7007 u118 118),(R u40 (R u38 Z1927 38) 40),(R u40 (R u38 Z1927 38) 40)⟩,(R u127 Z3164 127),Z4524⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4885 u106 106) u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 Z1156 88),Z6414,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u38 Z2350 38),(R Z7368 u118 118),(R u38 Z2350 38),(R u38 Z2350 38)⟩,Z3491⟩,⟨⟨Z300,(R (R Z5288 u84 84) u112 112),Z300,Z300⟩,⟨Z1398,Z6700,Z1398,Z1398⟩,⟨(R u113 Z2569 113),Z7719,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3847⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R (R Z5817 u106 106) u107 107),(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨(R Z1631 u24 24),Z6873,(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R u113 Z2940 113),(R Z4234 u84 84)⟩,⟨⟨(R u79 Z751 79),Z6080,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1943 38),Z7065,(R u38 Z1943 38),(R u38 Z1943 38)⟩,(R Z3224 u118 118),Z4640⟩⟩,⟨⟨⟨Z88,(R (R Z5071 u84 84) u124 124),Z88,Z88⟩,⟨Z1235,Z6472,Z1235,Z1235⟩,⟨(R u38 Z2366 38),Z7585,(R u38 Z2366 38),(R u38 Z2366 38)⟩,Z3596⟩,⟨⟨(R Z374 u24 24),(R Z5510 u90 90),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1479,(R Z6729 u118 118),Z1479,Z1479⟩,⟨(R u113 Z2635 113),Z7763,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3882⟩,⟨⟨(R u79 Z648 79),(R (R (R Z5848 u106 106) u112 112) u124 124),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1712,Z6919,Z1712,Z1712⟩,Z2989,Z4360⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z6128,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u40 Z2039 40),Z7115,(R u40 Z2039 40),(R u40 Z2039 40)⟩,(R u127 Z3254 127),Z4700⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z5174 u106 106) u112 112),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1294,Z6536,Z1294,Z1294⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7640,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3644⟩,⟨⟨(R u65 Z450 65),(R (R Z5571 u90 90) u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1507,Z6775,Z1507,Z1507⟩,⟨(R u113 Z2738 113),Z7816,(R u113 Z2738 113),(R u113 Z2738 113)⟩,(R Z4034 u112 112)⟩,⟨⟨Z704,Z5970,Z704,Z704⟩,⟨(R u108 (R u100 Z1859 100) 108),Z6981,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,Z3093,Z4438⟩,⟨⟨Z961,Z6246,Z961,Z961⟩,⟨(R Z2134 u106 106),Z7144,(R Z2134 u106 106),(R Z2134 u106 106)⟩,(R u63 Z3270 63),(R Z4764 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4825 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u86 Z1053 86),Z6318,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2328,Z7339,Z2328,Z2328⟩,Z3375⟩,⟨⟨(R u65 Z239 65),(R (R Z5245 u84 84) u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1371,Z6620,Z1371,Z1371⟩,⟨(R u113 Z2538 113),Z7689,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3765⟩,⟨⟨(R u79 Z550 79),(R Z5728 u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6837 u118 118),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u127 Z2850 127),Z4186⟩,⟨⟨(R u15 Z731 15),Z6030,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u38 Z1931 38),Z7015,(R u38 Z1931 38),(R u38 Z1931 38)⟩,Z3195,(R Z4538 u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4890 u107 107) u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 Z1162 88),Z6436,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2354,(R Z7395 u118 118),Z2354,Z2354⟩,Z3498⟩,⟨⟨(R u79 Z331 79),(R (R (R Z5296 u84 84) u106 106) u124 124),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1405,(R Z6710 u118 118),Z1405,Z1405⟩,⟨Z2594,(R Z7728 u118 118),Z2594,Z2594⟩,Z3860⟩,⟨⟨(R u108 (R u76 Z610 76) 108),(R (R Z5821 u106 106) u124 124),(R u108 (R u76 Z610 76) 108),(R u108 (R u76 Z610 76) 108)⟩,⟨(R u88 Z1649 88),(R Z6881 u118 118),(R u88 Z1649 88),(R u88 Z1649 88)⟩,(R u113 Z2952 113),(R (R Z4246 u84 84) u124 124)⟩,⟨⟨(R u79 Z755 79),Z6092,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2016,Z7096,Z2016,Z2016⟩,(R Z3229 u118 118),(R Z4654 u106 106)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5104 u90 90),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1260 u17 17),Z6490,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),Z7596,(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩,Z3615⟩,⟨⟨(R Z401 u104 104),(R (R Z5528 u90 90) u112 112),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1492,Z6736,Z1492,Z1492⟩,⟨Z2656,Z7767,Z2656,Z2656⟩,Z3990⟩,⟨⟨(R u79 Z659 79),(R (R Z5853 u107 107) u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1763 u102 102) u106 106),Z6935,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,(R (R (R Z3014 u90 90) u106 106) u124 124),(R Z4372 u90 90)⟩,⟨⟨(R u18 Z878 18),Z6138,(R u18 Z878 18),(R u18 Z878 18)⟩,⟨(R u40 (R u38 Z2046 38) 40),Z7119,(R u40 (R u38 Z2046 38) 40),(R u40 (R u38 Z2046 38) 40)⟩,(R u127 Z3258 127),(R Z4712 u112 112)⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),(R Z5183 u112 112),(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨Z1298,Z6556,Z1298,Z1298⟩,⟨(R u49 Z2515 49),Z7646,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3704⟩,⟨⟨Z469,(R (R Z5581 u90 90) u112 112),Z469,Z469⟩,⟨Z1516,Z6782,Z1516,Z1516⟩,⟨(R u113 Z2745 113),Z7841,(R u113 Z2745 113),(R u113 Z2745 113)⟩,(R Z4042 u124 124)⟩,⟨⟨Z709,Z5984,Z709,Z709⟩,⟨(R u38 Z1873 38),Z6988,(R u38 Z1873 38),(R u38 Z1873 38)⟩,(R Z3097 u44 44),(R Z4456 u112 112)⟩,⟨⟨(R Z967 u84 84),Z6254,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2143,Z7159,Z2143,Z2143⟩,(R u63 Z3274 63),(R Z4772 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4856,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1075,(R Z6342 u118 118),Z1075,Z1075⟩,⟨Z2339,Z7343,Z2339,Z2339⟩,Z3418⟩,⟨⟨Z275,(R Z5255 u84 84),Z275,Z275⟩,⟨Z1388,Z6628,Z1388,Z1388⟩,⟨(R u49 Z2544 49),(R Z7695 u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3774⟩,⟨⟨(R u108 (R u76 Z595 76) 108),(R (R Z5736 u106 106) u124 124),(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6842,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R Z2881 u24 24),(R (R Z4200 u84 84) u90 90)⟩,⟨⟨(R u79 Z743 79),Z6042,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u40 (R u38 Z1935 38) 40),Z7031,(R u40 (R u38 Z1935 38) 40),(R u40 (R u38 Z1935 38) 40)⟩,Z3203,(R Z4546 u124 124)⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R Z4901 u124 124),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z6446,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2358,Z7441,Z2358,Z2358⟩,Z3536⟩,⟨⟨(R u79 Z341 79),(R (R (R Z5308 u84 84) u112 112) u124 124),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u76 Z1426 76),Z6716,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u49 Z2610 49),Z7744,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3866⟩,⟨⟨(R u15 Z619 15),(R (R Z5833 u112 112) u124 124),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6888,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2958 113),Z4318⟩,⟨⟨(R u15 Z762 15),Z6100,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2025 u104 104),Z7101,(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R u63 Z3241 63),(R (R Z4666 u106 106) u124 124)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5127,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1282 u90 90),Z6500,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2399 u102 102) u106 106),Z7627,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,Z3620⟩,⟨⟨(R u1 Z426 1),(R (R Z5538 u90 90) u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1496,Z6744,Z1496,Z1496⟩,⟨(R Z2673 u36 36),Z7793,(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z4004⟩,⟨⟨Z689,(R Z5870 u112 112),Z689,Z689⟩,⟨(R u100 Z1798 100),Z6968,(R u100 Z1798 100),(R u100 Z1798 100)⟩,Z3018,(R (R Z4400 u90 90) u107 107)⟩,⟨⟨Z917,Z6156,Z917,Z917⟩,⟨Z2086,Z7127,Z2086,Z2086⟩,(R u127 Z3262 127),(R Z4720 u112 112)⟩⟩,⟨⟨⟨Z194,(R (R Z5222 u84 84) u90 90),Z194,Z194⟩,⟨(R u18 Z1302 18),(R Z6564 u118 118),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨(R u113 Z2526 113),Z7651,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3722⟩,⟨⟨(R Z481 u12 12),(R Z5601 u106 106),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u86 Z1528 86),Z6817,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R Z2775 u22 22),(R Z7852 u118 118),(R Z2775 u22 22),(R Z2775 u22 22)⟩,(R Z4124 u84 84)⟩,⟨⟨Z714,Z5994,Z714,Z714⟩,⟨Z1911,Z6993,Z1911,Z1911⟩,(R u63 Z3128 63),Z4470⟩,⟨⟨(R u18 Z974 18),Z6270,(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z2153,(R Z7170 u118 118),Z2153,Z2153⟩,(R (R Z3316 u112 112) u124 124),(R (R Z4780 u84 84) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4809 u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u18 Z986 18),(R Z6286 u118 118),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨(R Z2212 u44 44),Z7320,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3324⟩,⟨⟨(R u65 Z225 65),(R (R (R Z5231 u84 84) u90 90) u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u18 Z1308 18),Z6588,(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨(R u113 Z2531 113),Z7677,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3741⟩,⟨⟨(R u76 Z496 76),(R Z5656 u106 106),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1536,Z6825,Z1536,Z1536⟩,(R u127 Z2834 127),Z4146⟩,⟨⟨Z719,Z6008,Z719,Z719⟩,⟨Z1923,Z7000,Z1923,Z1923⟩,(R u127 Z3154 127),(R Z4506 u124 124)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4879 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1129,Z6408,Z1129,Z1129⟩,⟨Z2347,Z7356,Z2347,Z2347⟩,Z3465⟩,⟨⟨(R u86 Z287 86),(R Z5265 u84 84),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1394,Z6672,Z1394,Z1394⟩,⟨(R u49 Z2549 49),Z7709,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3813⟩,⟨⟨(R u76 Z603 76),(R Z5747 u112 112),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R Z1628 u24 24),Z6859,(R Z1628 u24 24),(R Z1628 u24 24)⟩,(R u49 Z2920 49),(R Z4212 u84 84)⟩,⟨⟨(R u79 Z748 79),Z6068,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u40 (R u38 Z1940 38) 40),Z7055,(R u40 (R u38 Z1940 38) 40),(R u40 (R u38 Z1940 38) 40)⟩,Z3216,(R Z4634 u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5066 u84 84) u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z6456,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u38 Z2363 38),Z7575,(R u38 Z2363 38),(R u38 Z2363 38)⟩,Z3575⟩,⟨⟨Z353,(R (R Z5424 u90 90) u106 106),Z353,Z353⟩,⟨Z1470,Z6723,Z1470,Z1470⟩,⟨(R u113 Z2632 113),Z7756,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3876⟩,⟨⟨(R u79 Z645 79),(R (R Z5845 u106 106) u124 124),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6898,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2981,(R Z4354 u112 112)⟩,⟨⟨(R u79 Z786 79),Z6118,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u40 (R u38 Z2033 38) 40),Z7108,(R u40 (R u38 Z2033 38) 40),(R u40 (R u38 Z2033 38) 40)⟩,(R u127 Z3251 127),(R Z4690 u107 107)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5147,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u18 Z1290 18),(R Z6528 u118 118),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7635,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3639⟩,⟨⟨(R u65 Z446 65),(R (R Z5567 u90 90) u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1503,Z6767,Z1503,Z1503⟩,⟨(R u49 Z2706 49),Z7812,(R u49 Z2706 49),(R u49 Z2706 49)⟩,(R Z4024 u106 106)⟩,⟨⟨Z697,Z5960,Z697,Z697⟩,⟨(R u108 (R u100 Z1852 100) 108),Z6978,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,(R u127 Z3062 127),(R Z4420 u90 90)⟩,⟨⟨(R Z938 u17 17),Z6234,(R Z938 u17 17),(R Z938 u17 17)⟩,⟨(R (R Z2130 u106 106) u107 107),(R Z7135 u118 118),(R (R Z2130 u106 106) u107 107),(R (R Z2130 u106 106) u107 107)⟩,(R u63 Z3267 63),(R Z4751 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),(R (R Z4822 u90 90) u112 112),(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R (R Z1048 u17 17) u22 22),Z6310,(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z2318,Z7331,Z2318,Z2318⟩,Z3352⟩,⟨⟨(R u65 Z233 65),(R Z5236 u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1366,Z6608,Z1366,Z1366⟩,⟨(R u113 Z2535 113),(R Z7685 u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3760⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z5683 u112 112),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u86 Z1546 86),Z6829,(R u86 Z1546 86),(R u86 Z1546 86)⟩,(R u127 Z2846 127),(R Z4174 u112 112)⟩,⟨⟨Z723,(R Z6024 u118 118),Z723,Z723⟩,⟨(R u40 (R u38 Z1928 38) 40),Z7012,(R u40 (R u38 Z1928 38) 40),(R u40 (R u38 Z1928 38) 40)⟩,(R u127 Z3165 127),(R Z4526 u106 106)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4886 u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 Z1158 88),Z6416,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2351,Z7387,Z2351,Z2351⟩,Z3493⟩,⟨⟨(R u15 Z308 15),(R Z5289 u84 84),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1399,(R Z6702 u118 118),Z1399,Z1399⟩,⟨(R u113 Z2570 113),Z7720,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3848⟩,⟨⟨(R u108 (R u76 Z607 76) 108),(R Z5818 u106 106),(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨(R u88 Z1643 88),Z6878,(R u88 Z1643 88),(R u88 Z1643 88)⟩,(R u113 Z2943 113),(R (R Z4238 u84 84) u112 112)⟩,⟨⟨(R u79 Z752 79),Z6086,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u38 Z1944 38),(R Z7066 u118 118),(R u38 Z1944 38),(R u38 Z1944 38)⟩,(R Z3225 u118 118),(R Z4644 u124 124)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5072 u84 84),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1236,Z6480,Z1236,Z1236⟩,⟨Z2367,Z7587,Z2367,Z2367⟩,Z3601⟩,⟨⟨(R u88 Z382 88),(R (R Z5514 u90 90) u106 106),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1480,Z6730,Z1480,Z1480⟩,⟨(R u113 Z2636 113),(R Z7764 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3927⟩,⟨⟨(R u79 Z656 79),(R (R Z5849 u106 106) u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u38 Z1729 38),Z6920,(R u38 Z1729 38),(R u38 Z1729 38)⟩,Z2990,(R Z4362 u124 124)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z6130,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u40 Z2040 40),(R Z7116 u118 118),(R u40 Z2040 40),(R u40 Z2040 40)⟩,(R u127 Z3255 127),Z4706⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z5175 u106 106),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1295,Z6540,Z1295,Z1295⟩,⟨(R Z2477 u44 44),(R Z7641 u118 118),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3649⟩,⟨⟨(R u65 Z452 65),(R (R Z5572 u90 90) u107 107),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1510,Z6776,Z1510,Z1510⟩,⟨(R u113 Z2739 113),(R Z7817 u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩,(R Z4036 u112 112)⟩,⟨⟨Z706,Z5978,Z706,Z706⟩,⟨(R u100 Z1860 100),Z6982,(R u100 Z1860 100),(R u100 Z1860 100)⟩,(R Z3094 u44 44),(R Z4444 u106 106)⟩,⟨⟨(R Z964 u84 84),Z6248,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2135 u107 107),Z7149,(R Z2135 u107 107),(R Z2135 u107 107)⟩,(R u63 Z3271 63),Z4767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4845 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u86 Z1057 86),Z6320,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2329,Z7340,Z2329,Z2329⟩,Z3397⟩,⟨⟨Z247,(R Z5246 u84 84),Z247,Z247⟩,⟨Z1375,(R Z6622 u118 118),Z1375,Z1375⟩,⟨(R u113 Z2540 113),Z7691,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3767⟩,⟨⟨(R u79 Z555 79),Z5729,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6838,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u127 Z2852 127),Z4188⟩,⟨⟨(R u15 Z732 15),Z6032,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u38 Z1932 38),Z7024,(R u38 Z1932 38),(R u38 Z1932 38)⟩,Z3198,(R Z4540 u112 112)⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R Z4898 u112 112),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u88 Z1165 88),Z6438,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2355,Z7396,Z2355,Z2355⟩,Z3517⟩,⟨⟨(R u79 Z334 79),(R (R Z5297 u84 84) u106 106),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1407,(R Z6712 u118 118),Z1407,Z1407⟩,⟨(R u49 Z2596 49),Z7729,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3861⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R Z5823 u107 107),(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨(R u88 Z1650 88),Z6882,(R u88 Z1650 88),(R u88 Z1650 88)⟩,(R u113 Z2953 113),(R Z4250 u84 84)⟩,⟨⟨(R u79 Z757 79),(R Z6094 u118 118),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2019,Z7097,Z2019,Z2019⟩,(R u63 Z3233 63),(R (R Z4658 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5108 u90 90) u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1273,Z6492,Z1273,Z1273⟩,⟨(R (R (R Z2396 u102 102) u106 106) u112 112),Z7601,(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R (R Z2396 u102 102) u106 106) u112 112)⟩,Z3616⟩,⟨⟨Z406,(R Z5531 u90 90),Z406,Z406⟩,⟨Z1493,Z6737,Z1493,Z1493⟩,⟨Z2665,(R Z7768 u118 118),Z2665,Z2665⟩,(R Z3994 u90 90)⟩,⟨⟨(R u79 Z660 79),(R Z5854 u107 107),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1788 u36 36),Z6943,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R (R (R Z3015 u90 90) u106 106) u124 124),(R Z4374 u90 90)⟩,⟨⟨(R (R u18 (R Z887 u17 17) 18) u22 22),Z6140,(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R u18 (R Z887 u17 17) 18) u22 22)⟩,⟨(R u40 Z2050 40),Z7124,(R u40 Z2050 40),(R u40 Z2050 40)⟩,(R u127 Z3259 127),(R (R Z4714 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z5186,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,⟨(R u18 Z1299 18),Z6558,(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R u49 Z2518 49),Z7648,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3713⟩,⟨⟨Z478,(R (R (R Z5582 u90 90) u112 112) u124 124),Z478,Z478⟩,⟨Z1519,Z6789,Z1519,Z1519⟩,⟨(R Z2750 u118 118),(R Z7849 u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩,(R Z4044 u124 124)⟩,⟨⟨Z710,Z5988,Z710,Z710⟩,⟨(R u38 Z1874 38),Z6989,(R u38 Z1874 38),(R u38 Z1874 38)⟩,Z3124,Z4458⟩,⟨⟨Z969,Z6256,Z969,Z969⟩,⟨Z2144,Z7160,Z2144,Z2144⟩,(R u127 Z3292 127),(R Z4773 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4858,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R Z6344 u118 118),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨Z2342,Z7349,Z2342,Z2342⟩,Z3420⟩,⟨⟨(R u86 Z276 86),(R (R Z5256 u84 84) u124 124),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1389,Z6660,Z1389,Z1389⟩,⟨(R u49 (R u18 Z2545 18) 49),Z7696,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,Z3793⟩,⟨⟨(R u76 Z599 76),(R Z5737 u106 106),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6844,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u88 Z2892 88),(R Z4204 u84 84)⟩,⟨⟨(R u79 Z744 79),Z6050,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u40 (R u38 Z1936 38) 40),(R Z7032 u118 118),(R u40 (R u38 Z1936 38) 40),(R u40 (R u38 Z1936 38) 40)⟩,Z3209,Z4550⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4902,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z6448,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u38 Z2359 38),Z7449,(R u38 Z2359 38),(R u38 Z2359 38)⟩,Z3553⟩,⟨⟨(R u79 Z343 79),(R (R Z5309 u84 84) u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),Z6719,(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,⟨(R u113 Z2621 113),Z7745,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3868⟩,⟨⟨(R u15 Z620 15),(R Z5834 u112 112),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6890,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2965,Z4322⟩,⟨⟨(R u15 Z766 15),Z6106,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z2027 u104 104),Z7104,(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u63 Z3247 63),(R (R Z4668 u106 106) u124 124)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5134 u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1283 u90 90),Z6504,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R (R (R Z2400 u102 102) u106 106) u112 112),Z7629,(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R (R Z2400 u102 102) u106 106) u112 112)⟩,Z3632⟩,⟨⟨(R u65 Z434 65),(R Z5541 u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1497,Z6745,Z1497,Z1497⟩,⟨(R u100 Z2679 100),(R Z7796 u118 118),(R u100 Z2679 100),(R u100 Z2679 100)⟩,Z4006⟩,⟨⟨Z693,Z5890,Z693,Z693⟩,⟨(R u100 Z1801 100),(R Z6969 u118 118),(R u100 Z1801 100),(R u100 Z1801 100)⟩,(R u63 Z3024 63),(R Z4404 u90 90)⟩,⟨⟨Z922,(R Z6162 u118 118),Z922,Z922⟩,⟨Z2089,Z7129,Z2089,Z2089⟩,(R u127 Z3263 127),(R Z4724 u124 124)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5223 u84 84) u90 90),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u18 Z1303 18),Z6566,(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R u113 Z2527 113),(R Z7658 u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3733⟩,⟨⟨(R Z483 u12 12),(R Z5604 u112 112),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1529,Z6818,Z1529,Z1529⟩,Z2806,Z4130⟩,⟨⟨Z715,Z5996,Z715,Z715⟩,⟨(R Z1918 u102 102),Z6995,(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R u63 Z3140 63),Z4484⟩,⟨⟨Z979,Z6272,Z979,Z979⟩,⟨Z2154,Z7171,Z2154,Z2154⟩,Z3317,(R Z4781 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4815 u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z990,(R Z6288 u118 118),Z990,Z990⟩,⟨(R Z2214 u44 44),Z7321,(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3325⟩,⟨⟨(R u65 Z226 65),(R (R Z5232 u84 84) u90 90),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1341,(R Z6594 u118 118),Z1341,Z1341⟩,⟨(R u113 Z2532 113),Z7682,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3756⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z5658,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R u86 Z1540 86),Z6826,(R u86 Z1540 86),(R u86 Z1540 86)⟩,(R u127 Z2837 127),Z4160⟩,⟨⟨Z720,Z6014,Z720,Z720⟩,⟨(R u40 (R u38 Z1925 38) 40),Z7005,(R u40 (R u38 Z1925 38) 40),(R u40 (R u38 Z1925 38) 40)⟩,(R u127 Z3162 127),Z4510⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4880,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1153 u24 24),Z6410,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2348,Z7359,Z2348,Z2348⟩,Z3488⟩,⟨⟨(R u86 Z290 86),(R (R Z5266 u84 84) u124 124),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1395,(R Z6694 u118 118),Z1395,Z1395⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z7710 u118 118),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,Z3823⟩,⟨⟨(R u108 (R u76 Z604 76) 108),(R (R Z5748 u112 112) u124 124),(R u108 (R u76 Z604 76) 108),(R u108 (R u76 Z604 76) 108)⟩,⟨Z1629,(R Z6861 u118 118),Z1629,Z1629⟩,(R u49 Z2921 49),(R Z4222 u84 84)⟩,⟨⟨(R u79 Z749 79),Z6072,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u38 Z1941 38),Z7058,(R u38 Z1941 38),(R u38 Z1941 38)⟩,Z3219,(R Z4636 u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5069 u84 84) u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1228 88),Z6460,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2364,Z7577,Z2364,Z2364⟩,Z3578⟩,⟨⟨Z364,(R Z5484 u112 112),Z364,Z364⟩,⟨Z1471,Z6727,Z1471,Z1471⟩,⟨(R u113 Z2633 113),(R Z7757 u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3878⟩,⟨⟨(R u79 Z646 79),(R Z5846 u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6899 u118 118),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2984,(R Z4356 u112 112)⟩,⟨⟨(R u79 Z787 79),Z6120,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u40 (R u38 Z2034 38) 40),Z7109,(R u40 (R u38 Z2034 38) 40),(R u40 (R u38 Z2034 38) 40)⟩,(R u127 Z3252 127),(R Z4692 u107 107)⟩⟩,⟨⟨⟨Z139,(R Z5168 u112 112),Z139,Z139⟩,⟨Z1291,Z6532,Z1291,Z1291⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7637,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3641⟩,⟨⟨(R u65 Z447 65),(R (R (R Z5568 u90 90) u106 106) u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1504,Z6768,Z1504,Z1504⟩,⟨(R u49 Z2707 49),(R Z7813 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z4030⟩,⟨⟨Z702,Z5966,Z702,Z702⟩,⟨(R u108 (R u100 Z1853 100) 108),Z6979,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,(R (R Z3068 u107 107) u124 124),Z4422⟩,⟨⟨(R Z941 u17 17),Z6242,(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R (R Z2131 u106 106) u107 107),Z7136,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,(R u63 Z3268 63),(R Z4754 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4823 u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u86 Z1051 86),Z6312,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2319,Z7332,Z2319,Z2319⟩,Z3357⟩,⟨⟨(R u65 Z237 65),(R (R Z5240 u84 84) u106 106),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1369,Z6616,Z1369,Z1369⟩,⟨(R u113 Z2536 113),Z7686,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3762⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z5692 u106 106),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R Z1549 u90 90),Z6835,(R Z1549 u90 90),(R Z1549 u90 90)⟩,(R u127 Z2847 127),(R Z4176 u112 112)⟩,⟨⟨(R u15 Z726 15),Z6026,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u38 Z1929 38),Z7013,(R u38 Z1929 38),(R u38 Z1929 38)⟩,(R u127 Z3166 127),(R Z4530 u107 107)⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R (R Z4887 u106 106) u124 124),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u88 Z1159 88),Z6420,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2352,Z7392,Z2352,Z2352⟩,Z3495⟩,⟨⟨(R u15 Z320 15),(R (R (R Z5294 u84 84) u106 106) u112 112),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1401,(R Z6704 u118 118),Z1401,Z1401⟩,⟨(R u113 Z2575 113),Z7722,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3854⟩,⟨⟨(R u76 Z608 76),(R (R Z5819 u106 106) u112 112),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1645,(R Z6879 u118 118),Z1645,Z1645⟩,(R u113 Z2946 113),(R (R Z4240 u84 84) u112 112)⟩,⟨⟨(R u79 Z753 79),Z6088,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1977,Z7067,Z1977,Z1977⟩,(R Z3227 u118 118),Z4648⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5102 u90 90),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1248,(R Z6486 u118 118),Z1248,Z1248⟩,⟨(R u38 Z2368 38),Z7593,(R u38 Z2368 38),(R u38 Z2368 38)⟩,Z3613⟩,⟨⟨(R u88 Z391 88),(R Z5521 u90 90),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1490,Z6732,Z1490,Z1490⟩,⟨Z2647,Z7765,Z2647,Z2647⟩,Z3978⟩,⟨⟨(R u79 Z657 79),(R Z5851 u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u38 Z1730 38),Z6929,(R u38 Z1730 38),(R u38 Z1730 38)⟩,(R (R Z3012 u106 106) u124 124),Z4366⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z6132,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u40 (R u38 Z2044 38) 40),Z7117,(R u40 (R u38 Z2044 38) 40),(R u40 (R u38 Z2044 38) 40)⟩,(R u127 Z3256 127),Z4708⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z5176 u106 106) u124 124),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u18 Z1296 18),Z6546,(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R u49 Z2509 49),Z7642,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3651⟩,⟨⟨Z455,(R (R Z5577 u90 90) u112 112),Z455,Z455⟩,⟨Z1512,(R Z6777 u118 118),Z1512,Z1512⟩,⟨(R u113 Z2743 113),(R Z7838 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z4038⟩,⟨⟨Z707,Z5980,Z707,Z707⟩,⟨(R u108 (R u100 Z1864 100) 108),Z6984,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,(R Z3095 u44 44),Z4450⟩,⟨⟨(R Z965 u84 84),Z6250,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2141,(R Z7150 u118 118),Z2141,Z2141⟩,(R u63 Z3272 63),(R (R Z4770 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4851,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u86 Z1058 86),Z6326,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2330,(R Z7341 u118 118),Z2330,Z2330⟩,Z3415⟩,⟨⟨(R u38 Z260 38),(R Z5247 u84 84),(R u38 Z260 38),(R u38 Z260 38)⟩,⟨Z1376,(R Z6624 u118 118),Z1376,Z1376⟩,⟨Z2541,Z7693,Z2541,Z2541⟩,Z3771⟩,⟨⟨(R u76 Z593 76),(R (R Z5734 u106 106) u112 112),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6839,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,Z2859,(R Z4194 u84 84)⟩,⟨⟨(R u15 Z741 15),Z6038,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u38 Z1933 38),(R Z7025 u118 118),(R u38 Z1933 38),(R u38 Z1933 38)⟩,Z3199,Z4542⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R (R Z4899 u112 112) u124 124),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨Z1181,(R Z6442 u118 118),Z1181,Z1181⟩,⟨(R u38 Z2356 38),(R Z7397 u118 118),(R u38 Z2356 38),(R u38 Z2356 38)⟩,Z3521⟩,⟨⟨(R u79 Z335 79),(R (R (R Z5299 u84 84) u107 107) u112 112),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1409,Z6713,Z1409,Z1409⟩,⟨(R u49 Z2597 49),(R Z7730 u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3863⟩,⟨⟨(R u76 Z612 76),(R (R Z5824 u107 107) u112 112),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1655,(R Z6883 u118 118),Z1655,Z1655⟩,(R u113 Z2955 113),(R Z4314 u90 90)⟩,⟨⟨(R u15 Z760 15),(R Z6096 u118 118),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2022,Z7098,Z2022,Z2022⟩,(R u63 Z3237 63),(R (R Z4660 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5111 u90 90) u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1274,Z6494,Z1274,Z1274⟩,⟨(R (R Z2397 u106 106) u112 112),Z7604,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,Z3618⟩,⟨⟨(R u1 Z414 1),(R Z5534 u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1494,Z6738,Z1494,Z1494⟩,⟨(R Z2670 u36 36),Z7772,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3998⟩,⟨⟨Z671,(R Z5865 u112 112),Z671,Z671⟩,⟨(R Z1789 u36 36),Z6961,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R (R Z3016 u90 90) u106 106),(R Z4378 u90 90)⟩,⟨⟨(R u18 (R Z888 u17 17) 18),Z6146,(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨Z2083,Z7125,Z2083,Z2083⟩,(R u127 Z3260 127),(R (R Z4716 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),(R Z5187 u112 112),(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨Z1300,Z6560,Z1300,Z1300⟩,⟨(R u49 (R Z2524 u17 17) 49),Z7649,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,Z3718⟩,⟨⟨Z479,(R (R Z5583 u90 90) u112 112),Z479,Z479⟩,⟨(R Z1525 u22 22),Z6808,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u38 Z2756 38),Z7850,(R u38 Z2756 38),(R u38 Z2756 38)⟩,Z4046⟩,⟨⟨Z712,Z5990,Z712,Z712⟩,⟨Z1887,(R Z6990 u118 118),Z1887,Z1887⟩,(R u63 Z3126 63),(R Z4462 u124 124)⟩,⟨⟨(R u18 Z972 18),Z6260,(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z2145,Z7162,Z2145,Z2145⟩,(R u127 Z3294 127),(R Z4776 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4876 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z6346,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2343,Z7350,Z2343,Z2343⟩,Z3452⟩,⟨⟨(R u86 Z281 86),(R (R Z5261 u84 84) u106 106),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1390,(R Z6666 u118 118),Z1390,Z1390⟩,⟨(R u49 Z2546 49),Z7701,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3794⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R (R Z5739 u107 107) u112 112),(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6845,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u88 Z2903 88),(R Z4206 u84 84)⟩,⟨⟨(R u79 Z745 79),Z6056,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u40 (R u38 Z1937 38) 40),(R Z7034 u118 118),(R u40 (R u38 Z1937 38) 40),(R u40 (R u38 Z1937 38) 40)⟩,Z3210,(R Z4624 u106 106)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5059 u84 84) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1217 88),Z6450,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2360,Z7465,Z2360,Z2360⟩,Z3557⟩,⟨⟨(R u79 Z344 79),(R (R Z5312 u84 84) u124 124),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1447,Z6720,Z1447,Z1447⟩,⟨(R u113 Z2622 113),(R Z7746 u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3873⟩,⟨⟨(R u15 Z621 15),(R Z5835 u124 124),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6891,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2968,Z4326⟩,⟨⟨(R u15 Z767 15),Z6108,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2028 u104 104),(R Z7105 u118 118),(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R u127 Z3248 127),(R Z4672 u106 106)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5137,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1285 u90 90),Z6512,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2401,Z7631,Z2401,Z2401⟩,Z3633⟩,⟨⟨(R u65 Z437 65),(R (R Z5559 u90 90) u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1499,(R Z6746 u118 118),Z1499,Z1499⟩,⟨(R u100 Z2685 100),Z7804,(R u100 Z2685 100),(R u100 Z2685 100)⟩,Z4008⟩,⟨⟨Z694,Z5918,Z694,Z694⟩,⟨(R Z1817 u107 107),Z6970,(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u63 Z3025 63),(R (R Z4406 u90 90) u112 112)⟩,⟨⟨Z923,(R Z6164 u118 118),Z923,Z923⟩,⟨Z2095,Z7131,Z2095,Z2095⟩,Z3264,Z4726⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5224 u84 84) u90 90),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u18 Z1305 18),Z6568,(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨(R u113 Z2528 113),Z7659,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3735⟩,⟨⟨Z484,(R Z5606 u124 124),Z484,Z484⟩,⟨Z1530,Z6819,Z1530,Z1530⟩,(R u63 Z2814 63),(R Z4134 u90 90)⟩,⟨⟨Z716,Z5998,Z716,Z716⟩,⟨(R Z1919 u102 102),Z6997,(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u127 Z3151 127),(R Z4498 u112 112)⟩,⟨⟨Z980,Z6280,Z980,Z980⟩,⟨Z2155,(R Z7172 u118 118),Z2155,Z2155⟩,Z3318,(R (R Z4782 u84 84) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4818 u90 90),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1037,Z6290,Z1037,Z1037⟩,⟨Z2295,Z7329,Z2295,Z2295⟩,Z3327⟩,⟨⟨(R u65 Z227 65),(R (R Z5234 u84 84) u90 90),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1343,(R Z6596 u118 118),Z1343,Z1343⟩,⟨(R u113 Z2533 113),(R Z7683 u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3758⟩,⟨⟨Z512,(R Z5659 u112 112),Z512,Z512⟩,⟨(R u86 Z1541 86),(R Z6827 u118 118),(R u86 Z1541 86),(R u86 Z1541 86)⟩,(R u127 Z2840 127),(R Z4162 u106 106)⟩,⟨⟨Z721,Z6016,Z721,Z721⟩,⟨(R u40 (R u38 Z1926 38) 40),Z7006,(R u40 (R u38 Z1926 38) 40),(R u40 (R u38 Z1926 38) 40)⟩,(R u127 Z3163 127),Z4512⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4881 u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1154 u24 24),Z6412,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2349,Z7361,Z2349,Z2349⟩,Z3489⟩,⟨⟨(R Z295 u102 102),(R Z5267 u84 84),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1396,(R Z6696 u118 118),Z1396,Z1396⟩,⟨(R u49 (R u18 Z2551 18) 49),Z7711,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,Z3832⟩,⟨⟨(R u76 Z605 76),(R Z5749 u112 112),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R Z1630 u24 24),Z6870,(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R u49 Z2932 49),(R (R Z4232 u84 84) u107 107)⟩,⟨⟨(R u79 Z750 79),Z6078,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u38 Z1942 38),Z7062,(R u38 Z1942 38),(R u38 Z1942 38)⟩,Z3222,Z4638⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z5070 u84 84),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z6464,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u38 Z2365 38),Z7584,(R u38 Z2365 38),(R u38 Z2365 38)⟩,Z3589⟩,⟨⟨(R u40 Z366 40),(R Z5509 u90 90),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1478,Z6728,Z1478,Z1478⟩,⟨(R u113 Z2634 113),Z7758,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3881⟩,⟨⟨(R u79 Z647 79),(R (R Z5847 u106 106) u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6900,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2987,Z4358⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z6124,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u40 Z2038 40),Z7112,(R u40 Z2038 40),(R u40 Z2038 40)⟩,(R u127 Z3253 127),(R Z4696 u112 112)⟩⟩,⟨⟨⟨Z141,(R Z5173 u106 106),Z141,Z141⟩,⟨(R u18 Z1293 18),Z6534,(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7639,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3642⟩,⟨⟨(R u65 Z449 65),(R (R Z5569 u90 90) u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1506,Z6769,Z1506,Z1506⟩,⟨(R u49 Z2719 49),Z7814,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z4032⟩,⟨⟨Z703,Z5968,Z703,Z703⟩,⟨(R u108 (R u100 Z1858 100) 108),(R Z6980 u118 118),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,Z3086,Z4426⟩,⟨⟨Z960,Z6244,Z960,Z960⟩,⟨(R (R Z2133 u106 106) u107 107),(R Z7143 u118 118),(R (R Z2133 u106 106) u107 107),(R (R Z2133 u106 106) u107 107)⟩,(R u63 Z3269 63),Z4757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4824 u90 90) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u86 Z1052 86),Z6316,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2326,Z7333,Z2326,Z2326⟩,Z3359⟩,⟨⟨(R u65 Z238 65),(R (R Z5243 u84 84) u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1370,Z6618,Z1370,Z1370⟩,⟨(R u113 Z2537 113),(R Z7687 u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3763⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z5704 u112 112),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6836,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u127 Z2849 127),Z4178⟩,⟨⟨(R u15 Z727 15),Z6028,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u38 Z1930 38),(R Z7014 u118 118),(R u38 Z1930 38),(R u38 Z1930 38)⟩,Z3177,Z4534⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4888 u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 Z1161 88),Z6428,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u38 Z2353 38),Z7394,(R u38 Z2353 38),(R u38 Z2353 38)⟩,Z3496⟩,⟨⟨(R u79 Z328 79),(R (R Z5295 u84 84) u106 106),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1403,Z6706,Z1403,Z1403⟩,⟨(R (R Z2593 u82 82) u118 118),Z7727,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,Z3858⟩,⟨⟨(R u108 (R u76 Z609 76) 108),(R Z5820 u106 106),(R u108 (R u76 Z609 76) 108),(R u108 (R u76 Z609 76) 108)⟩,⟨(R u88 Z1647 88),Z6880,(R u88 Z1647 88),(R u88 Z1647 88)⟩,(R u113 Z2947 113),(R Z4242 u84 84)⟩,⟨⟨(R u79 Z754 79),Z6090,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u40 Z1978 40),Z7095,(R u40 Z1978 40),(R u40 Z1978 40)⟩,(R Z3228 u118 118),(R (R Z4652 u106 106) u107 107)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5103 u90 90),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1259 u17 17),(R Z6488 u118 118),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2384,(R Z7595 u118 118),Z2384,Z2384⟩,Z3614⟩,⟨⟨(R u88 Z393 88),(R (R Z5525 u90 90) u106 106),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1491,Z6735,Z1491,Z1491⟩,⟨Z2654,(R Z7766 u118 118),Z2654,Z2654⟩,(R Z3982 u84 84)⟩,⟨⟨(R u79 Z658 79),(R (R Z5852 u106 106) u124 124),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1736 u36 36),Z6931,(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R (R Z3013 u90 90) u124 124),(R Z4370 u90 90)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z6136,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u40 (R u38 Z2045 38) 40),Z7118,(R u40 (R u38 Z2045 38) 40),(R u40 (R u38 Z2045 38) 40)⟩,(R u127 Z3257 127),(R Z4710 u112 112)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R Z5177 u106 106),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R u18 Z1297 18),Z6548,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R u49 Z2514 49),Z7644,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3697⟩,⟨⟨Z459,(R Z5580 u90 90),Z459,Z459⟩,⟨Z1513,Z6778,Z1513,Z1513⟩,⟨(R u113 Z2744 113),Z7839,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z4040⟩,⟨⟨Z708,Z5982,Z708,Z708⟩,⟨(R (R u100 Z1867 100) u104 104),Z6986,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,(R Z3096 u44 44),(R Z4454 u112 112)⟩,⟨⟨(R Z966 u84 84),Z6252,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2142,Z7151,Z2142,Z2142⟩,(R u63 Z3273 63),(R Z4771 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4855 u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u86 Z1059 86),Z6334,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2331,Z7342,Z2331,Z2331⟩,Z3417⟩,⟨⟨(R Z268 u22 22),(R (R Z5254 u84 84) u112 112),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1382,Z6626,Z1382,Z1382⟩,⟨(R u49 Z2542 49),Z7694,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3773⟩,⟨⟨(R u76 Z594 76),(R Z5735 u106 106),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6840,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u40 Z2871 40),(R (R Z4198 u84 84) u90 90)⟩,⟨⟨(R u79 Z742 79),Z6040,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u38 Z1934 38),Z7026,(R u38 Z1934 38),(R u38 Z1934 38)⟩,Z3200,Z4544⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4900 u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z6444 u118 118),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u38 Z2357 38),Z7422,(R u38 Z2357 38),(R u38 Z2357 38)⟩,Z3524⟩,⟨⟨(R u79 Z340 79),(R (R Z5307 u84 84) u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1412,Z6715,Z1412,Z1412⟩,⟨(R u49 Z2598 49),Z7731,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3864⟩,⟨⟨Z618,(R Z5832 u112 112),Z618,Z618⟩,⟨Z1659,Z6885,Z1659,Z1659⟩,(R u113 Z2956 113),(R Z4316 u90 90)⟩,⟨⟨(R u15 Z761 15),Z6098,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z2024 u104 104),Z7099,(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u63 Z3238 63),(R Z4664 u106 106)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5114 u90 90),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1277,Z6496,Z1277,Z1277⟩,⟨(R (R Z2398 u102 102) u112 112),Z7622,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,Z3619⟩,⟨⟨(R u1 Z415 1),(R (R Z5535 u90 90) u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1495,Z6742,Z1495,Z1495⟩,⟨(R Z2671 u36 36),(R Z7792 u118 118),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z4002⟩,⟨⟨Z688,(R (R Z5869 u112 112) u124 124),Z688,Z688⟩,⟨(R u100 Z1797 100),Z6963,(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R (R (R Z3017 u90 90) u106 106) u124 124),(R (R Z4396 u90 90) u106 106)⟩,⟨⟨(R (R u18 (R Z889 u17 17) 18) u22 22),Z6148,(R (R u18 (R Z889 u17 17) 18) u22 22),(R (R u18 (R Z889 u17 17) 18) u22 22)⟩,⟨Z2084,(R Z7126 u118 118),Z2084,Z2084⟩,(R u127 Z3261 127),(R Z4718 u112 112)⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),(R Z5189 u112 112),(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨Z1301,(R Z6562 u118 118),Z1301,Z1301⟩,⟨(R u113 Z2525 113),(R Z7650 u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3719⟩,⟨⟨(R Z480 u12 12),(R (R Z5584 u90 90) u124 124),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R Z1526 u22 22),Z6814,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u38 Z2767 38),(R Z7851 u118 118),(R u38 Z2767 38),(R u38 Z2767 38)⟩,(R Z4122 u84 84)⟩,⟨⟨Z713,Z5992,Z713,Z713⟩,⟨Z1891,Z6991,Z1891,Z1891⟩,(R u63 Z3127 63),Z4466⟩,⟨⟨(R u18 Z973 18),Z6264,(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z2146,Z7169,Z2146,Z2146⟩,(R u127 Z3299 127),(R (R Z4777 u84 84) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4877 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 (R u86 Z1116 86) 88),Z6348,(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨Z2344,(R Z7351 u118 118),Z2344,Z2344⟩,Z3456⟩,⟨⟨Z284,(R (R Z5262 u84 84) u107 107),Z284,Z284⟩,⟨Z1392,(R Z6668 u118 118),Z1392,Z1392⟩,⟨(R u49 Z2547 49),Z7704,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3799⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R Z5743 u112 112),(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨Z1606,(R Z6846 u118 118),Z1606,Z1606⟩,(R (R Z2906 u104 104) u118 118),(R Z4208 u84 84)⟩,⟨⟨(R u79 Z746 79),Z6062,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u40 (R u38 Z1938 38) 40),Z7035,(R u40 (R u38 Z1938 38) 40),(R u40 (R u38 Z1938 38) 40)⟩,Z3213,(R Z4628 u107 107)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5060 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z6452,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2361,Z7485,Z2361,Z2361⟩,Z3559⟩,⟨⟨(R u79 Z346 79),(R Z5419 u90 90),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1452,Z6721,Z1452,Z1452⟩,⟨(R u113 Z2623 113),Z7747,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3874⟩,⟨⟨(R u15 Z622 15),(R (R Z5843 u106 106) u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6893,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2977,(R Z4342 u106 106)⟩,⟨⟨(R u15 Z768 15),Z6110,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2029,Z7106,Z2029,Z2029⟩,(R u127 Z3249 127),(R (R Z4680 u107 107) u112 112)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5141 u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1286 u90 90),Z6520,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7632 u118 118),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3635⟩,⟨⟨(R u65 Z440 65),(R (R Z5562 u90 90) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1500,Z6747,Z1500,Z1500⟩,⟨(R (R Z2695 u84 84) u124 124),(R Z7806 u118 118),(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,Z4018⟩,⟨⟨Z695,Z5956,Z695,Z695⟩,⟨(R u108 (R u100 Z1846 100) 108),Z6972,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,(R u63 Z3037 63),(R Z4410 u90 90)⟩,⟨⟨Z934,Z6166,Z934,Z934⟩,⟨Z2107,Z7133,Z2107,Z2107⟩,(R u63 Z3265 63),(R Z4730 u124 124)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5227 u84 84) u90 90),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u18 Z1306 18),Z6572,(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨(R u113 Z2529 113),(R Z7665 u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3737⟩,⟨⟨(R Z485 u12 12),(R Z5625 u106 106),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u86 Z1534 86),Z6821,(R u86 Z1534 86),(R u86 Z1534 86)⟩,(R u63 Z2815 63),Z4138⟩,⟨⟨Z717,Z6000,Z717,Z717⟩,⟨(R Z1920 u102 102),Z6998,(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u127 Z3152 127),(R Z4500 u112 112)⟩,⟨⟨(R u18 Z984 18),Z6282,(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z2156,Z7294,Z2156,Z2156⟩,Z3319,(R Z4783 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20747 ok20747)
