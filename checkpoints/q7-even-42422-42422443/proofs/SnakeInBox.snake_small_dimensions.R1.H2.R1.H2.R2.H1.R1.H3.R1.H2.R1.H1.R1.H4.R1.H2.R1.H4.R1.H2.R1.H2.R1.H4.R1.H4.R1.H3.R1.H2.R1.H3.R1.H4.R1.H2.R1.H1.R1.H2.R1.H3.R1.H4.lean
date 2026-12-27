import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s14632 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 860290894866645042) (lf 57349) (lf 57349)) (lf 837769598262853778) (lf 1990891) (lf 123158389325876)) (node (node (lf 11476885643) (lf 9002677715489687502856) (lf 11476885643) (lf 11476885643)) (lf 94905178124558541550665754) (lf 7852679219) (lf 95662612316206)) (node (node (lf 1253401) (lf 828760191729549348) (lf 1253401) (lf 1253401)) (lf 128106595147973) (lf 16980549821) (lf 1008923977697722454)) (node (node (lf 12953329817) (lf 9003002003250161090620) (lf 12953329817) (lf 12953329817)) (lf 5839151175) (lf 3227955) (lf 860288693830090772))) (node (node (node (lf 1597587) (lf 1004423675531460664) (lf 1597587) (lf 1597587)) (lf 33538930286613) (lf 1876165) (lf 1135014321366990912)) (node (node (lf 9731956871) (lf 7453250294686092181516) (lf 9731956871) (lf 9731956871)) (lf 8389140541) (lf 1135043461982863588) (lf 1116994970222805044)) (node (node (lf 1532059) (lf 990899676335603748) (lf 1532059) (lf 1532059)) (lf 1053955576127045770) (lf 2023647) (lf 105012487553032)) (node (lf 11745419399) (lf 8120967193) (lf 3178821) (lf 1099000914557960212))) (node (node (node (lf 13221601413) (lf 1004413780731969604) (lf 13221601413) (lf 13221601413)) (lf 135801968418983) (lf 1621361843598311524) (lf 864774695634239512)) (node (node (lf 10805715085) (lf 7748515293456293724172) (lf 10805715085) (lf 10805715085)) (lf 11806492703664705568800) (lf 8121131065) (lf 123151745384500)) (node (node (lf 990879889287708812) (lf 6936804531906789441586) (lf 990879889287708812) (lf 990879889287708812)) (lf 15034073288) (lf 3187075) (lf 1098983321566609416)) (node (lf 7181033515) (lf 68725987057741) (lf 3514795) (lf 122609640030244))) (node (node (node (lf 1188963496369373188) (lf 1004423676739420234) (lf 1188963496369373188) (lf 1188963496369373188)) (lf 66524816023605) (lf 1917156) (lf 9150449835259330035736)) (node (node (lf 1220629) (lf 7231952420594004721684) (lf 1220629) (lf 1220629)) (lf 1026930679425286276) (lf 8255135803) (lf 9150449851752004452406)) (node (node (lf 1826971) (lf 9002893914660080746552) (lf 1826971) (lf 1826971)) (lf 679957) (lf 3195173) (lf 1004413776973873164)) (node (lf 11745452175) (lf 12987084341976450695200) (lf 3219847) (lf 990896932522786854)))) (node (node (node (node (lf 548869) (lf 891817741525762098) (lf 548869) (lf 548869)) (lf 8929061901273685835922) (lf 1990819) (lf 1008913531129298998)) (node (node (lf 1155085) (lf 6789068428839538032652) (lf 1155085) (lf 1155085)) (lf 103916399583387) (lf 16443662515) (lf 1116988373152989230)) (node (node (lf 3825410057) (lf 1098976173398310948) (lf 3825410057) (lf 3825410057)) (lf 128106595147913) (lf 1056879) (lf 981902372551442508)) (node (node (lf 303139) (lf 9002956971651933814852) (lf 303139) (lf 303139)) (lf 999917328870719638) (lf 3277113) (lf 882810540257738772))) (node (node (node (lf 1409359877) (lf 882810542942093372) (lf 1409359877) (lf 1409359877)) (lf 64325255864341) (lf 7047274535) (lf 1008919579315667022)) (node (node (lf 13892706443) (lf 6936804511016068513804) (lf 13892706443) (lf 13892706443)) (lf 16980123837) (lf 138555110105316) (lf 1008911876090232884)) (node (node (lf 10403094669) (lf 990907372917112868) (lf 10403094669) (lf 10403094669)) (lf 42336231399437) (lf 8658067553) (lf 1004400582565707784)) (node (lf 1515687) (lf 9224371956933029675210) (lf 3162439) (lf 122606955348004))) (node (node (node (lf 2617319431) (lf 1044942878508122180) (lf 2617319431) (lf 2617319431)) (lf 9076653869361651925158) (lf 1117020816129425608) (lf 981868287690702872)) (node (node (lf 1204243) (lf 801722100888141844) (lf 1204243) (lf 1204243)) (lf 581699) (lf 136905775456441) (lf 1117005965339246644)) (node (node (lf 990895282853150860) (lf 8117414167024857743410) (lf 990895282853150860) (lf 990895282853150860)) (lf 123159128375440) (lf 3318163) (lf 105012755988492)) (node (lf 1053937981793255562) (lf 16980353243) (lf 3178857) (lf 134153237332004))) (node (node (node (lf 10268778629) (lf 1044957723190165586) (lf 10268778629) (lf 10268778629)) (lf 12953526455) (lf 1957999) (lf 963853888912982040)) (node (node (lf 83572884127876) (lf 7748515297854340235284) (lf 83572884127876) (lf 83572884127876)) (lf 12027736550504384708614) (lf 16980598971) (lf 1116992771199696950)) (node (node (lf 8191210140627507527822) (lf 9002956965054864048184) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 5570600981) (lf 3162407) (lf 1004423672578670604)) (node (lf 8781505959233624260750) (lf 942183) (lf 3383707) (lf 1099000915765919782)))) (node (node (node (node (lf 1138821) (lf 1004423675128807474) (lf 1138821) (lf 1138821)) (lf 64325255864371) (lf 7047258149) (lf 109964250579008)) (node (node (lf 79174300680324) (lf 882782497342259212) (lf 79174300680324) (lf 79174300680324)) (lf 9224227824150620029082) (lf 16846315699) (lf 7896134300734210031662)) (node (node (lf 720660063086346376) (lf 1044936275599491108) (lf 720660063086346376) (lf 720660063086346376)) (lf 1044945627757707400) (lf 2105591) (lf 123152819290188)) (node (lf 1368227) (lf 991319) (lf 3350935) (lf 1004413777510744084))) (node (node (node (lf 2483134469) (lf 945860937725395004) (lf 2483134469) (lf 2483134469)) (lf 64324987297813) (lf 15638257863) (lf 1117012567442522202)) (node (node (lf 1187857) (lf 8560117989505461846028) (lf 1187857) (lf 1187857)) (lf 516151) (lf 16712130775) (lf 113263120072756)) (node (node (lf 10805747853) (lf 6936804527508742930474) (lf 10805747853) (lf 10805747853)) (lf 12322920488879339945998) (lf 8657838145) (lf 882810539452432392)) (node (lf 15637880999) (lf 9224371956382669815962) (lf 3359055) (lf 122607894986788))) (node (node (node (lf 13355786375) (lf 945864786217418822) (lf 13355786375) (lf 13355786375)) (lf 1515577) (lf 2056427) (lf 900819991233216536)) (node (node (lf 10403094675) (lf 1098959680723779604) (lf 10403094675) (lf 10403094675)) (lf 1630403) (lf 141303956185273) (lf 119854284357684)) (node (node (lf 1319067) (lf 7748542335944778924082) (lf 1319067) (lf 1319067)) (lf 1089990970954113218) (lf 3293449) (lf 860280996711710732)) (node (lf 2885984269) (lf 778331) (lf 3375473) (lf 860290894061338662))) (node (node (node (lf 13490135177) (lf 1044957723861254236) (lf 13490135177) (lf 13490135177)) (lf 136901614297241) (lf 16040943823) (lf 8043744270026546003992)) (node (node (lf 12282175639) (lf 9002920916466635718676) (lf 12282175639) (lf 12282175639)) (lf 118210990497927) (lf 16980599029) (lf 1008908577555447866)) (node (node (lf 4362346513) (lf 7748515319844572790844) (lf 4362346513) (lf 4362346513)) (lf 761877) (lf 3195179) (lf 105013292859412)) (node (lf 1581201) (lf 1925349) (lf 83567984271384) (lf 882810541734133802)))) (node (node (node (node (lf 1204359) (lf 1004406083345154104) (lf 1204359) (lf 1204359)) (lf 29140480991253) (lf 1908965) (lf 963877535526600768)) (node (node (lf 3154255887) (lf 1044912086343516172) (lf 3154255887) (lf 3154255887)) (lf 4362575931) (lf 8121131061) (lf 981884780365135924)) (node (node (lf 828750302635262088) (lf 990895278289027108) (lf 828750302635262088) (lf 828750302635262088)) (lf 43435877294091) (lf 2056439) (lf 9150593984532266614870)) (node (lf 1368103) (lf 8120885273) (lf 3473729) (lf 1004423673115541524))) (node (node (node (lf 9463472261) (lf 1098983325056270396) (lf 9463472261) (lf 9463472261)) (lf 101717107957911) (lf 16577781927) (lf 1135043458626453624)) (node (node (lf 9731956873) (lf 7453331359479384997900) (lf 9731956873) (lf 9731956873)) (lf 1564855) (lf 9150697582724241866934) (lf 13422690356)) (node (node (lf 14832279693) (lf 9002839863767970807850) (lf 14832279693) (lf 14832279693)) (lf 15101190345) (lf 17249018081) (lf 945860934235734024)) (node (lf 1908873) (lf 6241869901) (lf 3318163) (lf 122608700391460))) (node (node (node (lf 13356032135) (lf 1098987173548294214) (lf 13356032135) (lf 13356032135)) (lf 35737953558553) (lf 16846250155) (lf 900825488791437336)) (node (node (lf 14161207443) (lf 6789203541226405904404) (lf 14161207443) (lf 14161207443)) (lf 11953940561512599404548) (lf 1121531563521933496) (lf 136347495825460)) (node (node (lf 1826977) (lf 9002857885863061717048) (lf 1826977) (lf 1826977)) (lf 8929206034056095482002) (lf 3522833) (lf 1004406080392364044)) (node (lf 164930770993164) (lf 1827035) (lf 3539313) (lf 891817740720455718))) (node (node (node (lf 9597722763) (lf 1099005867393450088) (lf 9597722763) (lf 9597722763)) (lf 16711622809) (lf 202318730371182) (lf 1008889886931681304)) (node (node (lf 12282159239) (lf 882796790993436708) (lf 12282159239) (lf 12282159239)) (lf 8486430125394151096454) (lf 17249050869) (lf 1008911876090331200)) (node (node (lf 1319057) (lf 7748542341442337062972) (lf 1319057) (lf 1319057)) (lf 7852499013) (lf 3408175) (lf 860280997248581652)) (node (lf 32439284424723) (lf 1925351) (lf 1116999920173121560) (lf 1044940128319766570))))) (node (node (node (node (node (lf 90117) (lf 1004406082942500914) (lf 90117) (lf 90117)) (lf 1089973376620322978) (lf 1925315) (lf 136347495333923)) (node (node (lf 13624369291) (lf 9002812823478508863496) (lf 13624369291) (lf 13624369291)) (lf 94905178124558541550600218) (lf 16577896691) (lf 927837185984856110)) (node (node (lf 31337759285257) (lf 846774590507466788) (lf 31337759285257) (lf 31337759285257)) (lf 110514274869385) (lf 139104664395965) (lf 1117010368754810966)) (node (node (lf 15100813465) (lf 9002902928456405270596) (lf 15100813465) (lf 15100813465)) (lf 135804116164807) (lf 3326259) (lf 1004403881905946644))) (node (node (node (lf 7158066364012550996100) (lf 1044940129259290680) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 64325524332597) (lf 16443547845) (lf 117661167542358)) (node (node (lf 11745239183) (lf 8117333081340843999244) (lf 11745239183) (lf 11745239183)) (lf 11658900736126696767540) (lf 138555110105330) (lf 109964048203828)) (node (node (lf 1794203) (lf 1044942872669356068) (lf 1794203) (lf 1794203)) (lf 1053962173196812426) (lf 2023615) (lf 122604673597448)) (node (lf 12282290311) (lf 51133398278219) (lf 3195205) (lf 105014500835364))) (node (node (node (lf 13221666949) (lf 1004418178778546244) (lf 13221666949) (lf 13221666949)) (lf 135801968418967) (lf 16712016103) (lf 109961363750936)) (node (node (lf 1187981) (lf 9002893890470824935436) (lf 1187981) (lf 1187981)) (lf 12953559225) (lf 8121032761) (lf 7516815412)) (node (node (lf 990895282853200020) (lf 9002839868166017318962) (lf 990895282853200020) (lf 990895282853200020)) (lf 123159128375440) (lf 3195139) (lf 1099000913752653832)) (node (lf 90068884532267569981440010) (lf 8389369933) (lf 3162467) (lf 120959097602084))) (node (node (node (lf 84122371432583) (lf 1099000918181838922) (lf 84122371432583) (lf 84122371432583)) (lf 66524279119897) (lf 2064618) (lf 963880281621315608)) (node (node (lf 10182836929063844724740) (lf 8117396136133673811988) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 125357547602052) (lf 16980599027) (lf 1117002670965456950)) (node (node (lf 1237135) (lf 9002902921859335503928) (lf 1237135) (lf 1237135)) (lf 6241804357) (lf 3260709) (lf 945860934504169484)) (node (lf 16040452267) (lf 1153045214564941984) (lf 3375485) (lf 1004423674323501094)))) (node (node (node (node (lf 155655) (lf 1004411580500721714) (lf 155655) (lf 155655)) (lf 33538930286643) (lf 8929278100447367282850) (lf 878307492936286266)) (node (node (lf 5167521805) (lf 9002677717688710758412) (lf 5167521805) (lf 5167521805)) (lf 138001260109995) (lf 16577880275) (lf 7600878309163263246382)) (node (node (lf 101715094462613) (lf 846777889042399268) (lf 101715094462613) (lf 101715094462613)) (lf 15638012101) (lf 1007727) (lf 1008923970718318668)) (node (node (lf 319523) (lf 9003002007648207601732) (lf 319523) (lf 319523)) (lf 1108007568553951382) (lf 3359035) (lf 1004410478975811604))) (node (node (node (lf 2483101701) (lf 1004410481660166204) (lf 2483101701) (lf 2483101701)) (lf 33538661720085) (lf 6912794663) (lf 1008923977362178134)) (node (node (lf 11745222791) (lf 7231952416195958210572) (lf 11745222791) (lf 11745222791)) (lf 138551351550138) (lf 7986667575) (lf 105560632983604)) (node (node (lf 12684845205) (lf 1098999263142838308) (lf 12684845205) (lf 12684845205)) (lf 51132458688525) (lf 8658067521) (lf 860288693024784392)) (node (lf 1368201) (lf 8191345281055680184474) (lf 3293511) (lf 105015306240036))) (node (node (node (lf 4764803079) (lf 1044957722250641476) (lf 4764803079) (lf 4764803079)) (lf 9076653869361651925142) (lf 1925227) (lf 1008889885857579032)) (node (node (lf 3422724115) (lf 828743699055018004) (lf 3422724115) (lf 3422724115)) (lf 614467) (lf 141303956283625) (lf 1008923970718318644)) (node (node (lf 270363) (lf 9002857882564526833714) (lf 270363) (lf 270363)) (lf 15034024080) (lf 3350935) (lf 122604942032908)) (node (lf 1053944578863022218) (lf 16980386013) (lf 3211625) (lf 134155384815652))) (node (node (node (lf 13490004101) (lf 1098993770618060882) (lf 13490004101) (lf 13490004101)) (lf 106115288719513) (lf 7584211023) (lf 1008889885857775640)) (node (node (lf 5838921751) (lf 8117450179329202356244) (lf 5838921751) (lf 5838921751)) (lf 118211393167559) (lf 16846119099) (lf 8043645209526441345082)) (node (node (lf 2214797329) (lf 9003056044246666379320) (lf 2214797329) (lf 2214797329)) (lf 7852417045) (lf 3309863) (lf 1044957718492545036)) (node (lf 1581231) (lf 942187) (lf 3539327) (lf 860285396771553322)))) (node (node (node (node (lf 1204357) (lf 1044940128856637490) (lf 1204357) (lf 1204357)) (lf 33538661834789) (lf 7852564549) (lf 105564055633984)) (node (node (lf 1171471) (lf 891789696731217932) (lf 1171471) (lf 1171471)) (lf 9224227824150619963546) (lf 16309182643) (lf 864791188308672564)) (node (node (lf 828750302635278484) (lf 1098979471933243428) (lf 828750302635278484) (lf 828750302635278484)) (lf 1663051) (lf 2105583) (lf 1117015860944044108)) (node (lf 1400995) (lf 712729) (lf 3375425) (lf 945860935041040404))) (node (node (node (lf 4630618117) (lf 1004418178241675324) (lf 4630618117) (lf 4630618117)) (lf 1499191) (lf 16040911047) (lf 123158389456992)) (node (node (lf 1224996691971784716) (lf 9002839847275296391180) (lf 1224996691971784716) (lf 1224996691971784716)) (lf 516143) (lf 16712130743) (lf 117661166649396)) (node (node (lf 12684894357) (lf 7231952432688632627242) (lf 12684894357) (lf 12684894357)) (lf 13893198023) (lf 17249050873) (lf 1004410478170505224)) (node (lf 15637733513) (lf 1810525) (lf 3408207) (lf 105015977410596))) (node (node (node (lf 11208351879) (lf 1004418178912763974) (lf 11208351879) (lf 11208351879)) (lf 35737953558581) (lf 1925323) (lf 819738700165857304)) (node (node (lf 12013707411) (lf 9002758786880050085908) (lf 12013707411) (lf 12013707411)) (lf 1663171) (lf 1153058410315284712) (lf 1117012562409111604)) (node (node (lf 1319063) (lf 9002920932959310135346) (lf 1319063) (lf 1319063)) (lf 981902380672499858) (lf 3326217) (lf 1004400582834143244)) (node (lf 4093992973) (lf 778327) (lf 3457393) (lf 1004406082137194534))) (node (node (node (lf 1138699) (lf 1098999268176199772) (lf 1138699) (lf 1138699)) (lf 12953526425) (lf 16040714415) (lf 8265105198911463276568)) (node (node (lf 14429659287) (lf 9002956945263654748180) (lf 14429659287) (lf 14429659287)) (lf 118211393151111) (lf 139105067245757) (lf 963880284305670208)) (node (node (lf 6509830161) (lf 8117450201319434911804) (lf 6509830161) (lf 6509830161)) (lf 958533) (lf 3244331) (lf 122605478903828)) (node (lf 12886327440) (lf 1990885) (lf 963859940656201752) (lf 891817740988891178)))) (node (node (node (node (lf 1597575) (lf 882810542673657912) (lf 1597575) (lf 1597575)) (lf 64324987412517) (lf 16443580645) (lf 981891934036115520)) (node (node (lf 5301739535) (lf 1098955282677268492) (lf 5301739535) (lf 5301739535)) (lf 68723839311931) (lf 8389566517) (lf 1008906378532012084)) (node (node (lf 6107389979) (lf 1098981670956531748) (lf 6107389979) (lf 6107389979)) (lf 58829979623499) (lf 2056431) (lf 1004379691844468744)) (node (lf 10847144907794593103878) (lf 991329) (lf 3506497) (lf 1044940126843371540))) (node (node (node (lf 10000343173) (lf 1099000917242314812) (lf 10000343173) (lf 10000343173)) (lf 135802102669491) (lf 15503777959) (lf 1116971880478572560)) (node (node (lf 1187983) (lf 7748479264659274694668) (lf 1187983) (lf 1187983)) (lf 1564847) (lf 2039929) (lf 136352864600116)) (node (node (lf 14832607381) (lf 8117414162626811232298) (lf 14832607381) (lf 14832607381)) (lf 13893181585) (lf 17249018049) (lf 1004418174752014344)) (node (lf 127555698213000) (lf 8389369947) (lf 3408225) (lf 108864469516324))) (node (node (node (lf 7305658333200028598407) (lf 1099000917913403462) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 66524816023607) (lf 15772246187) (lf 864774696439644184)) (node (node (lf 12013756563) (lf 6936777493816350752788) (lf 12013756563) (lf 12013756563)) (lf 125357748953282) (lf 1153058410315186360) (lf 1135043453861691444)) (node (node (lf 1269911) (lf 7453367412465659838520) (lf 1269911) (lf 1269911)) (lf 761939) (lf 3277077) (lf 882810539720867852)) (node (lf 1433647) (lf 1827031) (lf 3252619) (lf 909832139229970470))) (node (node (node (lf 11476770955) (lf 5460866824533992112136) (lf 11476770955) (lf 11476770955)) (lf 1116998273120780440) (lf 202318730371176) (lf 9150593950447406153752)) (node (node (lf 14429642887) (lf 828755793682972708) (lf 14429642887) (lf 14429642887)) (lf 8486466154191170060422) (lf 17249050845) (lf 1116998268757835840)) (node (node (lf 1581217) (lf 8117477222917199183932) (lf 1581217) (lf 1581217)) (lf 7852498965) (lf 3506479) (lf 1004396185324437524)) (node (lf 92484965266054652776169490) (lf 1990887) (lf 878307492130979886) (lf 1099000916034355242))))) (node (node (node (node (node (lf 155653) (lf 882810542271004722) (lf 155653) (lf 155653)) (lf 1089971177395601554) (lf 1925283) (lf 136347495456820)) (node (node (lf 13624500363) (lf 9002839845076273135624) (lf 13624500363) (lf 13624500363)) (lf 103916399648939) (lf 16846332147) (lf 981880382318608430)) (node (node (lf 1677893641) (lf 882803388063301668) (lf 1677893641) (lf 1677893641)) (lf 15638012103) (lf 16980353213) (lf 1117015866312949856)) (node (node (lf 15100813457) (lf 7748542345840383574084) (lf 15100813457) (lf 15100813457)) (lf 135804116066455) (lf 3424567) (lf 860290892853379092))) (node (node (node (lf 1089541) (lf 1098983324787834936) (lf 1089541) (lf 1089541)) (lf 31339638464533) (lf 1892455) (lf 123158725681248)) (node (node (lf 13892722831) (lf 6936777489418304241676) (lf 13892722831) (lf 13892722831)) (lf 12953559227) (lf 136355885498596) (lf 105558217064500)) (node (node (lf 14698111123) (lf 1098986069003108388) (lf 14698111123) (lf 14698111123)) (lf 8634058124478159274122) (lf 9445859000902036996286) (lf 860278797419986952)) (node (lf 15503646887) (lf 104576584825608357357895706) (lf 3293509) (lf 122606686879780))) (node (node (node (lf 882786900221427845) (lf 990899682979577924) (lf 882786900221427845) (lf 882786900221427845)) (lf 135801968320663) (lf 16712016101) (lf 83567984410648)) (node (node (lf 1187977) (lf 7748542315054057996300) (lf 1187977) (lf 1187977)) (lf 9445602264933595545760) (lf 136905775554793) (lf 136347495530548)) (node (node (lf 990895282853200012) (lf 7231970451485188653106) (lf 990895282853200012) (lf 990895282853200012)) (lf 13826064528) (lf 3219847) (lf 860268902083624972)) (node (lf 837765199679471754) (lf 139103322218715) (lf 3309923) (lf 122610311200804))) (node (node (node (lf 9731907719) (lf 1004423677276291154) (lf 9731907719) (lf 9731907719)) (lf 66524816023577) (lf 16913350884) (lf 1008916277895102488)) (node (node (lf 10268876947) (lf 9002839851673342902292) (lf 10268876947) (lf 10268876947)) (lf 1630279) (lf 16980599019) (lf 963870381587398710)) (node (node (lf 1564823) (lf 8117477220718175928376) (lf 1564823) (lf 1564823)) (lf 7852499027) (lf 3309861) (lf 1004418175020449804)) (node (lf 11745419407) (lf 942181) (lf 3391869) (lf 1044940128051331110)))) (node (node (node (node (lf 77978150488493595035746308) (lf 945860937054306354) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 31339638579237) (lf 7852597349) (lf 963877535123947578)) (node (node (lf 9731940491) (lf 828739301008506892) (lf 9731940491) (lf 9731940491)) (lf 138001260109979) (lf 16577880243) (lf 7600896323561772761134)) (node (node (lf 101715094446217) (lf 882806686598234148) (lf 101715094446217) (lf 101715094446217)) (lf 13490495625) (lf 115457138689183988937637950) (lf 1008926169741606988)) (node (node (lf 352291) (lf 9002956974950468698186) (lf 352291) (lf 352291)) (lf 1108007568553853078) (lf 3391803) (lf 891817739512496148))) (node (node (node (lf 4630585349) (lf 891817742196850748) (lf 4630585349) (lf 4630585349)) (lf 64325524299813) (lf 16040927463) (lf 1117010368419266646)) (node (node (lf 13892706439) (lf 7453313345080875483148) (lf 13892706439) (lf 13892706439)) (lf 532543) (lf 16712130803) (lf 1116998268757737524)) (node (node (lf 14832328853) (lf 9002812839971183280166) (lf 14832328853) (lf 14832328853)) (lf 51132458639373) (lf 8657969249) (lf 1004403881100640264)) (node (lf 1908903) (lf 9224371956933029675162) (lf 3342663) (lf 122607492284452))) (node (node (node (lf 4765048839) (lf 1098986074036666436) (lf 4765048839) (lf 4765048839)) (lf 9076653869361651826838) (lf 7181262891) (lf 1116976278525083672)) (node (node (lf 5570207763) (lf 846758097832935444) (lf 5570207763) (lf 5570207763)) (lf 680003) (lf 141303956283577) (lf 1117010363385823284)) (node (node (lf 270351) (lf 9002893911361545863218) (lf 270351) (lf 270351)) (lf 1728595) (lf 3178761) (lf 860278797688422412)) (node (lf 8633913991695749628042) (lf 138553499295962) (lf 3309929) (lf 860285396503117862))) (node (node (node (lf 10268844169) (lf 1099000918718709842) (lf 10268844169) (lf 10268844169)) (lf 12416639129) (lf 7584210991) (lf 1116976278525280280)) (node (node (lf 10268893331) (lf 9002893894868871446548) (lf 10268893331) (lf 10268893331)) (lf 127007486189767) (lf 2072701) (lf 8265006138411358617658)) (node (node (lf 4362346521) (lf 7305793462074738245692) (lf 4362346521) (lf 4362346521)) (lf 761925) (lf 3326247) (lf 1098983321835044876)) (node (lf 1433745) (lf 106994141370981130044981282) (lf 878307490117713936) (lf 860288695306485802)))) (node (node (node (node (lf 1597573) (lf 1098983324385181746) (lf 1597573) (lf 1597573)) (lf 33538661834773) (lf 7852564517) (lf 107215269232704)) (node (node (lf 1140973579) (lf 909804095509135372) (lf 1140973579) (lf 1140973579)) (lf 1548349) (lf 2007157) (lf 109963377033268)) (node (node (lf 828746454143238280) (lf 882808885621522468) (lf 828746454143238280) (lf 828746454143238280)) (lf 50033081294923) (lf 2105567) (lf 1135030259721961548)) (node (lf 1466531) (lf 8120967255) (lf 3408193) (lf 1004418175557320724))) (node (node (node (lf 2483200005) (lf 990896933999181884) (lf 2483200005) (lf 2483200005)) (lf 31339772796967) (lf 16040911015) (lf 1117015865977405536)) (node (node (lf 1224996691971768328) (lf 7231970430594467725324) (lf 1224996691971768328) (lf 1224996691971768328)) (lf 1581247) (lf 16577880279) (lf 119860189937716)) (node (node (lf 14832378005) (lf 8117396148228301717546) (lf 14832378005) (lf 14832378005)) (lf 16040714439) (lf 17249050849) (lf 891817738707189768)) (node (lf 1515657) (lf 6510321755) (lf 3490127) (lf 122608163455012))) (node (node (node (lf 11208417415) (lf 1004423676470984774) (lf 11208417415) (lf 11208417415)) (lf 31339772813337) (lf 1925291) (lf 9150404799263056248856)) (node (node (lf 14161191059) (lf 6789167512429386874900) (lf 14161191059) (lf 14161191059)) (lf 1728707) (lf 9445854497302812360888) (lf 123152819290164)) (node (node (lf 1319055) (lf 9003001997752602951730) (lf 1319055) (lf 1319055)) (lf 1089988771729391762) (lf 3375377) (lf 860288693293219852)) (node (lf 4093943821) (lf 778319) (lf 3482023) (lf 882810541465698342))) (node (node (node (lf 2885787659) (lf 1099000919389798492) (lf 2885787659) (lf 2885787659)) (lf 16711688377) (lf 1076488969238724782) (lf 963853890657894424)) (node (node (lf 12282159251) (lf 9003001981259928535060) (lf 12282159251) (lf 12282159251)) (lf 8486466157489772093634) (lf 16980599005) (lf 1008916280579457088)) (node (node (lf 6510092321) (lf 9002893916859104002108) (lf 6510092321) (lf 6510092321)) (lf 565269) (lf 3391789) (lf 860278798225293332)) (node (lf 1466419) (lf 1876163) (lf 963877532842246168) (lf 945860936517435434)))) (node (node (node (node (lf 1204363) (lf 945860937456959544) (lf 1204363) (lf 1204363)) (lf 64324987412501) (lf 15638241477) (lf 1008913531800387648)) (node (node (lf 5301985295) (lf 6789167508031340363788) (lf 5301985295) (lf 5301985295)) (lf 4094124085) (lf 139104933028083) (lf 1116992771199516724)) (node (node (lf 1269907) (lf 891820483057057828) (lf 1269907) (lf 1269907)) (lf 1053962173398212802) (lf 2056383) (lf 860268901815189512)) (node (lf 10847144912192639614982) (lf 794649) (lf 3522881) (lf 1044957719029415956))) (node (node (node (lf 13221568645) (lf 891820491177246788) (lf 13221568645) (lf 13221568645)) (lf 135802102669479) (lf 9076870068535266164902) (lf 783709903146827800)) (node (node (lf 9731940489) (lf 8117414146134136815628) (lf 9731940489) (lf 9731940489)) (lf 11806492703664705601592) (lf 8121131113) (lf 117653516156980)) (node (node (lf 14832607373) (lf 8117450191423830261802) (lf 14832607373) (lf 14832607373)) (lf 15101190289) (lf 17248821441) (lf 1004423672310235144)) (node (lf 1400875) (lf 6510321741) (lf 3473761) (lf 122608834625572))) (node (node (node (lf 1122313) (lf 1004418179181199434) (lf 1122313) (lf 1122313)) (lf 66524279136281) (lf 16913350884) (lf 7896071238244798824472)) (node (node (lf 14161240211) (lf 9002812830075578630164) (lf 14161240211) (lf 14161240211)) (lf 109964384813188) (lf 1153058410180968632) (lf 900825490804703286)) (node (node (lf 1269903) (lf 7748515317645549535288) (lf 1269903) (lf 1269903)) (lf 680005) (lf 3293461) (lf 1004410478438940684)) (node (lf 11142328850567594852366) (lf 1827023) (lf 3449251) (lf 945860936248999974))) (node (node (node (lf 13624254603) (lf 630578717038575624) (lf 13624254603) (lf 13624254603)) (lf 1531963) (lf 1990771) (lf 864786790262145070)) (node (node (lf 14429905047) (lf 882798990016725028) (lf 14429905047) (lf 14429905047)) (lf 8486466157489704943750) (lf 17249050813) (lf 8265105220901695832128)) (node (node (lf 1843361) (lf 9002920938456868274236) (lf 1843361) (lf 1843361)) (lf 7852302357) (lf 3162419) (lf 860285395295158292)) (node (lf 92487031319405306755432466) (lf 1892547) (lf 1008913530592428078) (lf 860288695843356722))))) (node (node (node (node (node (lf 286725) (lf 1004410480989077554) (lf 286725) (lf 286725)) (lf 1089973376418857106) (lf 1990851) (lf 138551552344116)) (node (node (lf 7453250302387237781643) (lf 666609713080860684) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 103916399648923) (lf 16443662547) (lf 1008901980485484590)) (node (node (lf 3825410069) (lf 990889780730806308) (lf 3825410069) (lf 3825410069)) (lf 13490512009) (lf 9445872513900345000124) (lf 1008919572671742028)) (node (node (lf 15101075617) (lf 8117513256112264724548) (lf 15101075617) (lf 15101075617)) (lf 1108007568553951430) (lf 3522871) (lf 1004406080929234964))) (node (node (node (lf 872488965) (lf 1099000916973879352) (lf 872488965) (lf 872488965)) (lf 64325255864357) (lf 7047274567) (lf 123158389325900)) (node (node (lf 11745222795) (lf 9002812825677532119052) (lf 11745222795) (lf 11745222795)) (lf 16980091067) (lf 138554908754148) (lf 981890277923356724)) (node (node (lf 14698373275) (lf 990902974870536228) (lf 14698373275) (lf 14698373275)) (lf 51132458688581) (lf 8658067569) (lf 860280996443275272)) (node (lf 8486322024707295297670) (lf 121510733439179) (lf 3342661) (lf 105014769303588))) (node (node (node (lf 1105927) (lf 1004423676336767044) (lf 1105927) (lf 1105927)) (lf 7010591510958326464662) (lf 16712016073) (lf 963853888912785432)) (node (node (lf 1319057) (lf 9002956940865608237068) (lf 1319057) (lf 1319057)) (lf 565315) (lf 136905775554745) (lf 981897974504865844)) (node (node (lf 990895282450497676) (lf 7453331380370105925682) (lf 990895282450497676) (lf 990895282450497676)) (lf 15034073232) (lf 3252619) (lf 1004384090159480844)) (node (lf 1053944579064422562) (lf 15101305051) (lf 3342691) (lf 127556167467044))) (node (node (node (lf 10268778631) (lf 1044950575089516626) (lf 10268778631) (lf 10268778631)) (lf 11511308765289750364184) (lf 2064612) (lf 1117002668952191000)) (node (node (lf 10268876933) (lf 9002857866071852417044) (lf 10268876933) (lf 10268876933)) (lf 12027736546106338197510) (lf 16980599003) (lf 1008906378532192310)) (node (node (lf 1826967) (lf 8117513249515194957880) (lf 1826967) (lf 1826967)) (lf 7852417093) (lf 3326245) (lf 990896930777956364)) (node (lf 16040452263) (lf 876647) (lf 3416479) (lf 1098983323579875366)))) (node (node (node (node (lf 1106053) (lf 1004418177570586674) (lf 1106053) (lf 1106053)) (lf 31339638579221) (lf 7047258181) (lf 1008913531397734458)) (node (node (lf 9731940485) (lf 846753699786424332) (lf 9731940485) (lf 9731940485)) (lf 7010609527555859234970) (lf 16846315731) (lf 1008901980485681198)) (node (node (lf 6789122479188201341064) (lf 990893079265738788) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 15638012041) (lf 2105595) (lf 1135026961187029068)) (node (node (lf 417827) (lf 9003002015344788996178) (lf 417827) (lf 417827)) (lf 794711) (lf 3178813) (lf 1004411578487455764))) (node (node (node (lf 1409392645) (lf 1004411581171810364) (lf 1409392645) (lf 1409392645)) (lf 64325524299797) (lf 16577798375) (lf 1008926176385433690)) (node (node (lf 13892968591) (lf 8117396131735627300876) (lf 13892968591) (lf 13892968591)) (lf 516155) (lf 16712130791) (lf 13422395444)) (node (node (lf 12684845197) (lf 9002812842170206535722) (lf 12684845197) (lf 12684845197)) (lf 1495245658989871116) (lf 8657969217) (lf 1004406080123928584)) (node (lf 12416508041) (lf 9224371956933029609626) (lf 3391821) (lf 105015708942372))) (node (node (node (lf 11208302727) (lf 1099000917779185732) (lf 11208302727) (lf 11208302727)) (lf 9076653868811560468630) (lf 1958123) (lf 7084369463003828371480)) (node (node (lf 10134659219) (lf 882786895388770324) (lf 10134659219) (lf 10134659219)) (lf 1614019) (lf 136905641238713) (lf 1008926169741606964)) (node (node (lf 221199) (lf 9002902918560800620594) (lf 221199) (lf 221199)) (lf 6107619411) (lf 3211529) (lf 1004393985764278284)) (node (lf 4093992997) (lf 794719) (lf 3285391) (lf 860288695038050342))) (node (node (node (lf 13490069641) (lf 1044956072647655516) (lf 13490069641) (lf 13490069641)) (lf 16711622839) (lf 7449731119) (lf 7896134288639582126104)) (node (node (lf 10268893319) (lf 9002902902068126203924) (lf 10268893319) (lf 10268893319)) (lf 113812943986823) (lf 14020102025499227422780) (lf 963872580610654266)) (node (node (lf 6509830169) (lf 7453367414664683094076) (lf 6509830169) (lf 6509830169)) (lf 958557) (lf 3162411) (lf 1099000914021089292)) (node (lf 12953444497) (lf 1892581) (lf 1008913528579162128) (lf 860290894329774122)))) (node (node (node (node (lf 1138823) (lf 1099000916571226162) (lf 1138823) (lf 1138823)) (lf 64325524299827) (lf 6778560549) (lf 927848738507571264)) (node (node (lf 1140973575) (lf 990868890009763852) (lf 1140973575) (lf 1140973575)) (lf 35738222026805) (lf 8389599349) (lf 100060658843700)) (node (node (lf 828750302635278472) (lf 909830483788398628) (lf 828750302635278472) (lf 828750302635278472)) (lf 58829174317131) (lf 2105535) (lf 1008923971792142422)) (node (lf 10773348927598900822020) (lf 6510272537) (lf 3440961) (lf 990896931314827284))) (node (node (node (lf 4630814725) (lf 1004423675799896124) (lf 4630814725) (lf 4630814725)) (lf 93696104730989123407855638) (lf 16577781959) (lf 1135030264486920288)) (node (node (lf 9731956877) (lf 7305757406889440149516) (lf 9731956877) (lf 9731956877)) (lf 1564859) (lf 16577650871) (lf 123158724870196)) (node (node (lf 12684796045) (lf 8560118005998136262698) (lf 12684796045) (lf 12684796045)) (lf 8781650092016033906830) (lf 17249050817) (lf 909832137216704520)) (node (lf 1908921) (lf 53332555817037) (lf 3391835) (lf 107764957872164))) (node (node (node (lf 13355901063) (lf 1044943978019749958) (lf 13355901063) (lf 13355901063)) (lf 66524279136309) (lf 16040943787) (lf 837753098675372056)) (node (node (lf 12013723795) (lf 9002776801278559600660) (lf 12013723795) (lf 12013723795)) (lf 1613893) (lf 1153058410315284664) (lf 1117015860944044084)) (node (node (lf 1564833) (lf 9003056040948131495986) (lf 1564833) (lf 1564833)) (lf 1089990970752647314) (lf 3490065) (lf 860290892316508172)) (node (lf 164930771042316) (lf 1843423) (lf 3506545) (lf 1004410480183771174))) (node (node (node (lf 5033271307) (lf 1099005865245966440) (lf 5033271307) (lf 5033271307)) (lf 136902151184537) (lf 202317723713640) (lf 9150548914451132366872)) (node (node (lf 14429642899) (lf 9003056024455457079316) (lf 14429642899) (lf 14429642899)) (lf 7896134315035445444742) (lf 16980598973) (lf 1117002671636545600)) (node (node (lf 1319065) (lf 7453376421863937851452) (lf 1319065) (lf 1319065)) (lf 958485) (lf 3359023) (lf 1004393986301149204)) (node (lf 32439284441139) (lf 1876131) (lf 1008913529116033048) (lf 1004423674591936554)))) (node (node (node (node (lf 1597579) (lf 990896933730746424) (lf 1597579) (lf 1597579)) (lf 33538930286629) (lf 2007269) (lf 107215269527616)) (node (node (lf 9731956875) (lf 7231889365801174908940) (lf 9731956875) (lf 9731956875)) (lf 4362575925) (lf 139104933028069) (lf 109963645501492)) (node (node (lf 1269899) (lf 909834881834975268) (lf 1269899) (lf 1269899)) (lf 981897982089117834) (lf 2023663) (lf 1004384089891045384)) (node (lf 12282355879) (lf 991257) (lf 3547567) (lf 1098983322371915796))) (node (node (node (lf 10000375941) (lf 1004411581708681284) (lf 10000375941) (lf 10000375941)) (lf 135802102669463) (lf 1908841) (lf 819738698689445912)) (node (node (lf 9731940489) (lf 9002857861673805905932) (lf 9731940489) (lf 9731940489)) (lf 11806492703664705601568) (lf 66528306077753) (lf 119852807847988)) (node (node (lf 846764701211852940) (lf 8117513241818613563434) (lf 846764701211852940) (lf 846764701211852940)) (lf 15101141137) (lf 3162371) (lf 1044940126038065160)) (node (lf 3959808043) (lf 8389402717) (lf 3490145) (lf 115461539381284))) (node (node (node (lf 1188959098322862084) (lf 990902981514461258) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 35737953542169) (lf 16913350884) (lf 8265006119719660945432)) (node (node (lf 14161436819) (lf 6936804515414115024916) (lf 14161436819) (lf 14161436819)) (lf 1026930679425286276) (lf 8389615675) (lf 864791189114060854)) (node (node (lf 1564827) (lf 8117450199120411656248) (lf 1564827) (lf 1564827)) (lf 958547) (lf 3178789) (lf 1004411577950584844)) (node (lf 11745452199) (lf 1843297) (lf 3187075) (lf 1004418176765280294))) (node (node (node (lf 11476787339) (lf 666607514057605128) (lf 11476787339) (lf 11476787339)) (lf 33539064487979) (lf 7852679251) (lf 109962840145966)) (node (node (lf 7896026202252887867526) (lf 990885382684229668) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 13490512069) (lf 16980549853) (lf 9150593972437638709312)) (node (node (lf 10805780625) (lf 8117513251714218213436) (lf 10805780625) (lf 10805780625)) (lf 1761367) (lf 3195187) (lf 1004400583371014164)) (node (lf 133603213631667) (lf 1892515) (lf 117660831105076) (lf 1004403883919212594))))))
set_option maxRecDepth 524288 in
private def p14632 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xace15682c083bb0acc0ee43cf879e0f82174c2c905d106760c5819c8337062c0cd41978312065a0fec18f03f90af615682bc85b30b1c16c42e785920b9a1d2c3d107490cc61ea83308b3b167c2ce45878b3e161a2acc59f0ab116462e085b48aaf17042ab45678b22159a2a9c5910aa5160e2c885828b8f17542e945c38bce17922dbc5e70b6d16be2f385ae8b1b179c2c645758bce15d22c5c5e90b1516262e7858887db177c1f6453f8bbe14fa286c5eb0a190fb62e183ec8b8b171c1f645438b8a0fb2006c543001914fe29f800c9247010c2b84281855e0a02141c2af05050b8e16782e285c30b3c17048cf856a233a43dc2cf10f516c61ed85b091f30adc47c455b85aa248a0b9c1730ab50c7e169831e8563124c158446785a6119a262c2d309890916164824485bf0b3c16f41e9857607a219bc3dd066d07160c981c48393064c0e441c78326071a1d4c3d907510b6e16782da864b0b4c192431d85a60c72254c1950951092615c8248849b0ae4126424f8572093a1a8c2d506a10a3e15b828e834f06440d341cb8326072a100c195040108160ca820486b30b541ac435385aa0d4a17dc2d105f50e361ed838c87170f6c1c542478572091a125c2b9049508260ca8208840706541014207832a081a0e6c19303990bf616882fc85f30b4417c42f585a20bd217bc2d105ed0c86169832086470b4c191435785aa0d5a1c3c3db070d0e261ed8388858b0ad416243e387ae0f8a1d8c3d907610eb61ec83ac87570f641d543af87b20eba055c2d10155247613889928c9f0b5448e45dd8326193a067c3db019d05260ca814881a30ae4068457f808215fa2b4c0430ad116162ee8584932b013c02c83108157016421d82fc814f02ac053802293270ae425980f1049523a61af837706e623a24c8c4e70792141a1aac2d506a90b8601e82e08ce70e7c1cd83910ce5256e0ef81c6924b23b41b0898886ab124c06f835483070f5c0c1853507c50a4615b829082a305440ad810e924703541ab491d87b20f6c1a84435887210d4292490585aa03541aa48f989d20a42467c5370589226e16a83549127109c02585cd888201842dcc5cd0aa316e42a84293856e0a4a376c2b709d20a4a349c1210289193e22d8085039518fe20784408bc30c4419a82fc8b970e641cb87048b7f193c2df85cb0d26099434e45cb84b2097435645bf8c9e193431f825b0c8116c6079838a8b4b05440ad81108b1f16e42d2458182a2056c08b455d8b7215722bec41f0a0212822bbc503094515ce15a853d030e0b122b7c46d056602640ee456d88da11e22adc3cf0a5a0f822a7c4cb0a6614922a4c2d107ba0f6c17e41198bbe15f208ac11502a60462158c0df06b108de15882368a8f070c2d14545805a0b6218fc07d063d15062f4857689cb060426ec0f3022d13664c885b089971394271840a898b01f4190446780fa0c8a1f2c3cf02ea0f941f083eb8b360f9e2e085be87cb05d4160426b81e20604135811685bf010c16f41498926037c1024147828e05440a442a38822065a122c42b009a0ba20fdc17f022d070e2f0854e817b137428884d8807300e405e809081a312dc07e824a819f12dc07e838a804f158c2e7855a800f13142658524800b01ec0ef81c88007034406781688003024c058809b01320004167802505c50006013802d005600a40128007000a000c3dc87b7119e02442318129026204dc09c807b00fa13b40b48915124223f448f844d08ce248c2b6846107f21004228844f0a9213e42928001048a152c0d48905121a082c13f83e707d6070c2a2856f0ae6172c2a085470b1e160415181fd03f60f9412d8440800300b401587b700ba23e40f4800103e624740dd827504d20e1425c4549805a00ac2a489208adb00b4015841f0a930dbc492446788c600b401587b70f72106423083f908a2113c23384f90a4a131422481ad060a23e4000891c88cf10640d6846308c2114422785070a2e14dc0f481f2804f00b40158027004a119c44882cf08420b7c2b482ff1136224c20684bd084e1524376456b87ba11cc19b42dd859e0b722a5c19512b500262a5856c8003002400380010856066c173856b0b5716e42d549918bd217422d4c5410b510b8e21082e28a9316ac22085490b99226607981688ddb0024000842705cd1bae2a285ca8bb70b3c1704571859e0b8a233c02d0056009c0128467112215c444c457f883a15c6167830b05bd15a6167842305c50fae2bf8571000e001400181fd07d6070a233c891083a22621f4c5df0ad10f9e1f483e7000e001400181fd038616042ed857288c7119c1f884628dc303e407a80228cab03bc0768022857f0ab415f44a981a60812251c4a907e6128a327c6550dc2098c12b864e8dc3195437082550cc11956130825304be195233bc39d07360e3c33b429d853e0a7437683b50dd525961ad836d12b9256e0698489040925060a9815b02892296452895f06522592452c32b065a256a43fc17701e2045a43ec15502ba051202ac87d10fe0152443c8a5111e086c45f487f90fe246c106894a90fb21f4111820b043e242243fc211044e240a02ac05510fb21f410b822d120121f6489821312850156485894104362562029c05300aa05a243dc04105c500be017887b004e00ac443487b805e21fc018887a805f00a4017803510f9) (ReplayFast.packedGroup 6 0x9429182af0b6e05941c686e5056e1bbc33481050ae2010c3be81f70d79009601282ae839b104414082a2831b012c030854d0b52109c03a82e9070221aa03ac40d097a224a012c5b702ca0adc15c8523057615c4007801100260094021803d0082069c1fc83fb084a07341c6889b00ea1d141b0876280eb148c0b2838d0b8216ec16485c700ea06340e887208b8f226c1b087f48b831fcc0e887ba8b7b074439345bb8ee207443bc418d80960adc15c82090b761e9c3d5818d019614fc082854d00c116ee02582b7057208240c485bb0b5214fc17480cd01960dfc44d880c8b771534045805e8b6f0ae415d85b3887601640d344c18b66130c26088768b67208c25e882488cf114c23345af8212018220ec41d12450b8618682e08b37108c43d4599883a0b6a2cac2b70572037c24982088b17114c22e4587856e0aec2c3456f856e0aec0ec45398912080a1d3c50502810abe3d182af0f9a0e9c10d87e704261f44248c2b7056a14a21d3c491036e1f9420885390faa00dc15185650b1e0b641ba835d06da0dcc3ba87dd0fc21f9c243855b074e1f6c19481390e9914e6248856f0a721f94208849105720ad401582a30aca15842a886eb0b1612ec13d81010b29162e22084270b151656030804b0b170bfc3ec42ab856e0ad4155458780f607122bac4bb04f515be0da87248a73124415a82b90a7209ec16d855d8a2e148c21184d28a731f94248810104f2000429c872500560a8c2b2855d0ade1f9c21184a50bb6121c02187dd0eea0334071456f8fca09e42acc4bd00011516213804b05d114e61708423097a1f9a248c7cf0a7215143ea8559000212443f281bb097e01c43f3842305c112460b28157092201c408b45598a7a111c248c41d02ca055c2484557884e18fa2aac2bb056a07ca2a2c5390f9e145c29185450fce135c26080008a8b1f3c2a2800109861f9420d84a5090e0d743ee454582ca055c08b85170a4606e426d45398f9e0ae415a85bf0a8a111c29c454585720ad43e785bf0a7b145c29184da8a730ae415a852b8d2a190c12c86a2855f0adc15c820302920abc24487dd0eea0dac3f345298a020aaa248c5db0922010c0874491883a0b821e1c4910785143622a845c86630274198450b813e028401145098a7213be0be83e289d319942e5870089570e6c33340dd81ba1c0c1d0866281bb0e541cb866681b3037406c8168812f0c3404b448d856e04840b4429382420a4a0f7c19f03d103ae07581ee88f704cc0014477855e015215fc283057e16342ca446980f60faa0bac17505b10fae22a81c886270a9c18943d3824223e21e7c2fb066d0eae024819c846f03ac11b42af81a60802150c0fd071908de1e982af095607dc11b85870a1907e616a82d3075507be255823682eb110437585a282e701041714097807a0b7204ac43705f5024e20d84a48003024c04b86d7012600040ba81f10d59000636286d90dae14b40498179018600041e785bd0b8e025423c416b823a047c011400180020ecc1db81f8812705cc31d800102d605cc36c80930a4e1b6c1e5852f0d5a05f41f540b5890e2412049c63b02e611dc23d863b0db21b1404581ef0d12024c15d817302fa0f5c00083e5054211a436d81eb0a6a1ab405a82990d42048447c84e9028605a428385250486152a23dc63b02e60f2c36d82a108ef026c36483390d750a8631d86d90d8a022c0f78689054207ac356446f8b6e16ca1f5c1eb07d505ae0b8816b0d5a1934139857287d707cc197c53d07c50c4e09086ec82e71b5c1a3834b07d602bc23986c50db20ef431d808b02e616ec2d7832f06260cdc175838f0d990fae36c863b00021a240f9817b07d61b6c467827308f50fae29683eb077e05ca1f5c46d0b7a171c23c42a18a560a8405a4093812602bc28483e487ab0c54198c46f06610f0e2468524878311bc0ee428188821bac2b041f98a8a05120f7c09908da0f920ecc455038d075e1ed8898816b05c404585c08167039c07280228003000431d81ef012f0cfc35d409588da07b434440018d8a1b6414a86050c060f0415482a70d5a1a8429781710116173c05985c10b36164c2ca85990d12024c0a78097012a026c2ab858b0aea171c36480b503ae076423c847708e600040de82a30a1607a42af8281033e14fc0fc869c87831b1436c82950db6149c1e086ad02e20f0a1e0c6d907aa1b6a0f7c2950dae07bc15486ad02ea0fac1de86c483df1b6c36b86d9052a1b141e081ef0d5a137e0ba83ea83df0f042968295054a1a8426f85290aaa13bc0a5863b0bc6162c0f7828287ab0a5415286a107aa07ac34445558a5a15640b940b3813206fc059856f0a8215521d2c4e1062a0e922ecc4eb0761170615f85c1016517562ce84788ba703c412645298a520f042ac83ce8ba3108416d45c382460eba2cfc46b06610f0e15f85950b32170c2e384790a160f0c277450988d61b221eac4df07aa11b40df85d10a82162c2cf81dc88f70e7432641ef837e07ba23bc47b0a1211da0f7c1ef0d11173e29782be8b83155c2cd43eb8a620afc1f583ce8b3b16742ec45b58a7e16822cfc14f05050f9e1e783e70bad15b60b181168ab313bc2e185ba8a8b048c36943e5816611e42ac85d887c323a449243d58a4e15b2156c2ad07c90f460c8895a85830b1c2a242a383120a8a002c1930009)) (q (ReplayFast.packedGroup 6 0x15a41d187c503a207543fb8657106d0e8e34f836d07451436280850c87470cac2f8808907ae05640b083d910860e8c38683bf0e1e14040a2469f908221842f8836310b91a7613c81168d2b1e642f8835b0f291a2606982068caf115420f850108bd0c7e1ec83dd063d0dae2cd815902c215a409f43258a060f3217bc3db07ba0bda171c32510d2180c2f8879d05c621e2192c3250ed6195c43c817306d5195e1bd835b10e10c96192837b10e2195c42585f106c621a217bc05106060bda32bc37b011205640b0845b8ad205021bdc4ff0cad0c9643c832510e20d9430188690c7a0dae1b3884a86cb02240ac81610bbe04fa171c3db07b20df41b5884b10d20b8c0098352864b21e419288790c060d94434432586f61e72042c3d907ba021422d83248caf0f5c1ec83cc8c9b0f6c1ec85e88c87122425343c1813a0f0231ec42112451816302863b86ba180c3b2460586ea1d1a1ccc3990d950d661ed83d90192033406587650ea6124c1ac460387b60f6406a45f1890e193a06ac0d506a517a616a82b08bcf1d7c055874e8bcb0f641ee831d88a60c722efc3d707b214141e645c580a20bda2e0c535079613ba2ddc26d04990abe20782ae8b6f09f40e542f988620be22cac2850bb9163e22a846087d7077c1f5432188a60c82173c42700960b9a2c5c4290755160e2c1875702760db43b34559882e00dc0cb451d8ab214743ad878906e204f4422451d8ab214741ba87448a3b0db41ba851c8ab3156441483750f09161e27f841f094d156629c85590b07073c2b787508ab314e42ac81cf0b0e1fc22b3c10500c1157e20f858a8ab3073c1ba85870ef114e63db853906ea1dc229cc7490f6e0db429c453d83fa160c2e2453982721f0a294c01d0026024228ec13d0f2d13161b9835d10d5130600b8199037512fe0248060892b030c2aa43ad8eb607443f842af89861102108c567032d005e15781ad002d06be36e825d0ded04063d585950f7d02d601685a70b46154c375806104ba18fa012c5510401005e0128017016a104420787b6816b212420b87c6802f009400b82ae80e70fbc1fc8460809f114c262401780e6145c2918017009e02d408084db0f6e05940ab81af0a520442080c01700e61edc02785b7020206bc29487210ee20c4408286428203005c039804f0a7a02d60398001083e1edc3e380b50ee214a426187ae816b0da425284870f7d013e3e387c90202156200bc0730b6e145c2918017009e215c42c84d30ab1013e02780b506e621da080c5170a4606a426a40b5816a06bc08084bb006e177c0cb4101806e0ae415a827b000204040cb85650aa2080425e87408403012c03040b58a2e148c26a84c10001013e28b8523109221341088731035e206c26a84bf0001005e03985b70b820dd403985b70bca005c02e804f04021e6c0b28523071a0c443598381016a219a100c04b006e107c15c82b50402065c27f85650ac2154437580610aae040425d827b094a16fc243881f06c62072027c05d092a17a403985b70ade1fcc2db804f092220b2027c2b704fe0c4434f40178b6e013c00b8538809f06ac39f40178bca16ec01b82c7083e062428e815f05720aec0cb855f0aca15842d4858f0dd60b642ab84bb0946129427f83fb08fa100424381a707da0eb40238017009e0b9c19183170e6d17962db85c1907a21242e08211884e0ae415a802b0096065c2b285610aa21bac0308441020212ec2df827b10350806213841f032e158437584410976117420084a080e7080403987b7100a17941098219041a213441487891036107c280860480e7080403987ab04221f2410b87b3055614141bc87c28aeb04042ba421180e608043d582110f5e14a43b8821509221eca294c41f0c0a13fc1b687c284230adc15a821104161f2429487b280e7179c2f4821304320834039841f0be20aac301460585720aec25384a307f6069c13c8019801e0064074460386ba129c24388308be3140427f836d106901ce01b85b710b221dc41c879f104a109c0d78741009601cc16c813b026e21cc196876c8bd7140425345e98402205415b82b50ade1fac0e785291001179e100821b044e06a43fe45e58f6e086c40245df8ac21bac2ab45cb8096040c0304201856e0ae415d820304020fec00c81a68b8306ac39845bb8b6e0ae415d8425084e069c02787348acf15942c782d88a7306ac39a4281826e1d6a039c2b9056a169c2d185530ace1bac03082a30882040413184bb04f62092012c421055e009429185b702ca0e3415c82bb0ae2003c0098043007a069c38e83fb11360d8439c4025804a0abc0398280831b19b403ac5c10dd101ce49182db061616dc03a80730b2a16ec082818d0b2a0d84428418d8b2a0adc15c838110ce14e40c645bb8f260e043c6407380e601d601580290ee101ce2db82db061601742dd85cb07020dfc039879b0ee2104403a810903521e0203ac391112501ce02582c9056e0ae415d82b5020a196c32b863d0ca617c403081c30ac201d440980cb001a06fc03981c50ff101d603a85df0f921efc243889b0bc7004c2b845df85720ad420882a3112609840fb84bb04f61ff22e5c78d0f76202408282190c89171e2af81968b83096412e86fa85030abc02e85bb056e0ae415d82810ae2003c00981a707f608222ddc16502ae248c08842818572) (q (ReplayFast.packedGroup 6 0x38e1dd834f131d009e01a8197004e038a141c48706a109ce23585d481db065407680f10da5077602182dc837f114422f414f84e606040a6c2a9119d043e0d5810e82970a640df852f08da052c0ee814d029e0afa0a5c5790a8216342c982830296173a198c3c1066216442bd402f805e0b8a2eac52f0baa0af2151c02b05450ebe27383ae8cc312dc33043d3854e0f4a2f0c68b0bc1172e2e5839b0cc91b6e17582a087c30f84474837506ba23ca108c417006e084233ac6e5039e075444f459d8db6223a296c38f0ce90f9e29683e708f10ace2ce82b28ddf10cc19a847488af115c2f5459d8b3a1a32372c8fd03a6224236dc9150652245a36cc4210bd519961c8870089271c041c9866481bf124c06f46c58d8a1c4a327c64f073e1b62362c39f0cd518ee20b863a895712ac3628664856714bc15946d98736197a329c25b04ca194a348c42903991a3629784788d170b44167831081d71a4434580eb0d191b4e10284070ca9021e0ad8163010e1952366c04d0339037e06f835685e70bcc02d46c5873e1b12177c2ef00b50ffe1ff840508e91b1e15080dc89d306141f1445787de115a06ec0dd09d117862f084330621115e1f884748393115c0e440eb83ee03aa040c08102d11b161ce87048d7701b4078826d03f51a861fd840108e91a5612f80008493113c22f41918322065412445eb889e11822e1c2d505a20e1a237c07f0391046e08d846f0139126e24d8000875f0f242e141c7850a071a1d4c0fd049d070e00e811f0bd500360e1800c824b0ebc1d48125113519de00180fe8cc303f4126428781b60a1a327c661073a1bfa31dc04905f10a1e143820689570e7425545bb8b72017a2a3c19f04990c260cf85ba85f300b42a340518612014417c454780be151c16045b780f602421eac179027d05d62078174865f19cc19743a5806a16da157c429055d027604e83d48237046c1d24605882e18122f9c0f90be516ee07885ba8c0b00dc16c45f5881e0b02150c4b7054110be216842f0a4917ce0d1824c8bd703a40a045838b061d6a2f3c3c3040d178e1ee80a502d114c62f985f508150cbe33b867b0cee0e4c38c42ad8a620ab20c3c187065d177e03d81ca88b714cc26942e586c20ddc1ba82e5109d0806118821d0f5900be100802f02b20584192845a8b3700c407081408403166c017c43f005e032401882010c7610fc01780c90c06080421f80c902720d741b688648b971c0c1c78704840300bc10042e58be2210a100c363087e03243dc860310860e04208836304020b941eb83db087e06ac399831100561c041ce839b1125128624484a08b6f08940cb435383be0712100c3530fae08043a785b706da1f8a2dbc43f027200bc064435384021d3c020857107e6108c32787e906be1f7a100c43f006200be017820106ea0ddc427420186c200bc2f88375108500be21082e106c60f6c1ec887b005e178c1a9402f805e0d8439d402f81c200bc10082e986c21f02100c04b0afa10440828201112615342d4839105d1155e01485ca8a7b0f6c1ee86c486c716dc21f80310a7a03241ed83dd0c06155c2ef80ab0bce20fc1b1813910a9179e21f80310a7a0324301855707ba0f6c2ef80ab0ad21a841b38173107d177e21f80c90c06155c2ef835f0d41177e21f80c90c06155c018853d0b361f5c1b181390fc516de1bb83610bbd063e08c818f07da07f422585b68bbf1a842f885568afb109c214857d0d4217c42ef855706ba1aea2bec427085210fc1af83770afa155a2efc427085210fc2f8855706c200c42cd853c8afb180c064455787b60f743ef80ab10a514f61ed83dd0bcd11f6069803f01d1119e03d81c8800b1154002444d883e17aa13fc03104fe0e8e158831a87430e84106821f10050e8640c82130ffd0e661eb83db06d70dac1cc864a86d70e541d08646863718143ae427f8ad2032601882e30e8e1dcc13f80c8862f107c252427f882205cc3c5803704fe168c375841f0d2a113423e858f0ef618fc25d81cf0afa1e1a158c3d707ba0e8a13fc3d908ce1e4416c832706f61e62064c7a100621d1c17185570f1603241f983670c9e1e52064c773006e1e841b583d908ce1e44165841103121a541ed844d05b20c9c1b387990f2a177c16a82b106a61e1c3bf80c9045a0c5c29e827f0d990c5e1ec83dd06360c5c363444d87b2119c3c882cb0822062434a85a107da1134366c58f0ef5155e01881730e8d0e8e061834686d70f6c1ec847f09021e542f4877e806317940184365821a03a2019c13b0f6900c61b283a30c7a0dac018803286d704ec369836b0c061f043da81d30f52155c1b387ca8aaf115427f841f08bd0dae1bd81d50da60b8c31e86cd0c060dac2ab86d7827620ea2abc2e30276168c37583db07ba12f42ab882f01561f4c214863e8da718f43dc81d5027620aa366c411081e1ee2019c0330f711b2622a81ca86d70dac42e836710c50d0e06283428d8b1e9405587bc8b0f12242c3436b86520b621b2c36507450c961eb83d9064a0daa35ec3d707ba0d021d1c08902b205841d181408d2b0f6c1ee8429084e1ddc055878e87470e8c34a860306b60dbc43646bb87b60f7421484270fae02ac41f46ad8c06210a350c3db07ba1fa4055885a8d2b0e8c34a469f8e7a0bdc42a46958c0621941af88748caf140441b43a38d2a) (ReplayFast.packedGroup 6 0xe7c316418f875a0dcc1ae896881db0e740764171873618b2045c3df080e0fd420183fd01320e742984015802a022c2768171037a02641c8863503ee13fc2828583031e11e42c882170c0107de0fa891d0c120b4c16a83cd0936183c0fb8600837b0e3c045417189da05c40454181872215aa045c08b09da0b4416a838902b60b4c2e185190762151429d83cd066217dc076c39b0bf1022e04584ed0c55022e20383f508060ff41ce839b0a6218b4010c623003f01c42af401b865225f200ac1bd078e022c08c83b3080e0fd420183fd0b8218ac1ce839b0a6218b40c0801b09be100c1fe83f5080e1704315839d0a620e6c3168181003614cc0bb8021003e00542ff82970c1a0f4c10280ed096609c415981170366136a045c4ed011605c61c7862681330e3c1c985f6811706f427682d305aa11e4045838f07260e441e686350c6e17dc24d81810c1e0a6c00d408b87220b4c0de84ed075e0e3c1c986250c6a18bc2fb834f0302006c31982cf062a18a419d85ef02e20b4c1d7862f062a18a428685fd013211b4297808b07c90b3e16782d305aa25444c288c506e6161c2c844ed8b82046223cc47909da0ca42934591859e0b4c16a898d065226222c1c2cf05a20d741af83811305063e16782d5031e23041af88c28ad70e4c2fc4527859e0b4416a8971070225b2276c2d105aa22dc1c088ba88f30b4416982d512ee0e044bc43c7837a0b4416a85450712054c0ad8021002a03a409f43318a760e7c1ce85c10c690b1e25984d684fb244c49c81d1116506f616782d5037a04ec1f041bd880e0fd4170411b82c2149205ac0b50be9026e21586cc8037149c010801b003e0054308833b04fa026c30d84790c4213b40ad82c70c3a0b4416a838f078d026e16386170c3a11e4310809b0bf60edc18a811b0c160c4c0de8330858f0b1c293c09b03e513b616982d50b2511e6276811887cf11b41f342c7867e184204dc1ed01350b0616382c0829b05ec0a6409b83d6026a1e3c3890c31026e2b586150a1a185c30f846b0bda149c04d85d708f1026e04d85910b3e0c5430d83c703f1149e29385c10c4115ae28683468abf111c345454585a20b5407983888a7712c42e1450d88e60b4416980af066d13ae0ad8153028507e609181f889b3030c00f801501211206057856a88bb05dc246443b887608b4160443b8876234410b88c888770854117890887f313ec27a852487e30cb4194885e87db113c228852487ab14cc26d43d1873a1c5a1e1c1770532044a1d6c95d06be25821b2c8ed06de23aa01dc03b06c90ea622a85de86a712dc1d44349809216ba18fc43b035203440d343018b72110217ac48b06ad0096012856485c3140c25342c7843608b411888da85830b0410c822b12950b06473821311b90ace25983d4850b096415941818a760602140c3f10802129a104c3c3041102761f783fb094d020626c809c80fb048c1d783c9028601f40a2407f838a01fc040427d8c2a184c011425784ae1a54336425784c20994322421188a60c8a0fec5830e91067633b8168831f0d741b988c68233100c1fa845c819705ac09f40bf80e20452042c085017e1472042c085017e0a0441440bf8f6e02242b783ac810b1edc0e7856f0fe100e601c87c4809b0e042a24039831204640fe8847058e00dc20b80390e7a013443082b10ed209f401880770652032c16085b5009200bc0d687e2809b046404287f709d6157a01cc3dd007221541ed83070b8900e60c78119017e00bc02682e30afa07f442384170072181410885a10b460fa4375819d0882095c0da88208073021443083290ed201ec01c40bf861e0f5c1ee827d0ed202fc1a4427d8232106c13e41fd8232108c0fe876904fb07440ea87f70a1a20da0fec1190be22194211816707b605641ec831f008221842ed82e10ad20bfc39e87990222215408281fd070219c418a866883fb1cf42f8886501c2059c1ed815907ba04141c081110cdd046608c818f8fee07442d2411990ea021443085cf0ba6063c3b480770bba115411880350196120420a81890b8e021443082cb023214fc0fe83d10fc60134024869e83fb09f414281fd1021063e43a85d30462032c2e7808510c20b2c240841500f6181c180881107da04640c781fd084a0bd413e83530fc50fb61188035082a171a180c07b046200d404288610596120420a8189050a072c0e2844b07f2077c3f182f507da171a17ac3db07ba15f421582e310aa0c0417a460790ea174c2eec37d108d174e2e785d305c6176620c858e8ba71e6421f8031026e1da22e7c83703aa1696158876889d7073c32b40cb819a032c2754481890211fc275c8110c9a219223ec3d302421a4c23e8142858b10c417a427781e605dc08840df81a2037c0674127824e13ac148418184ee060416242db88460b6a24cc2d3083e12622c9c4e70761126e09385d88933114c20543ab8962134a03ec07d007e02420fdc07d0121018e03181fa816b10a402485a1016a0fa41d54497857212cc292405380a6069a247c48f0c721264303448f892e126a245c48f09161492242c485090614922c6c4cf0aed15ee20c844887ab09c42e943a782f20e9c1ea4579893a116a2a0c1410112147211bc253046d0f0621b8524857f16940a0429981ce039415d80a702d2047c05941978bba07a2087c1a9021d)))) (q (q (ReplayFast.packedGroup 6 0x324004818983621dda004c04b0b5a00242d58189059210ac2a1819b0896076c0e081c70ef5083e107800d0f960d7c3e0410983620b8a083c0e100be00e40b38159019a04ec08840cd836a00ca006c5f10212003401787c106d21ee203bc72306c60cc2017c05f064a00e2006c00d05960c24171841101c2017c01c85030276041c21184a709120854394400d85960c2401782e304fe042401a81890be20f641ee831d06360c643998843108204141b182cd019a01dc00682e88597107c18c81070596201c24480e100be0b8401c42cb81c2017c01c830905c600bc208857d0a0604ec2f881070aee108c17b84bb094e110424485c9101e0b2c2d482b086330b5c17281088613038402f80390b1a00ca13fc05f007204f4070410981c2017c01c8503027600cc08380c908161dfa070c033036a0424019810700be00e4070872f0e461ca411584890e3e04e438d840300610386084810700be00e407085870f59038618482e30212104410a80e104fd085617183630afa059c1eb83db02b2032408883310ce60c02084c1090f9620ec10a81cf0bb21fea10ac22b0f42017c01c8031069d042610a8109061306dc01942e9805612fa084c7b50462042210ac215045a0ba41b387b885d308b4117877302e61d2c20e8030842b083c3e0886d045a20ca107c34d0be2180c15440338066083c4138215103208b43d842158066083c10a8826839700740e5421580be00e43d8823102761e0a107c033020e1ffc02f85870071041e0198107042a084c3d881b703eb017c01c80c900620c62083c107043203840fa82010be20ba2083c1f50066017c01c810703661e0c064858d0401082e18282c48367017c09d8038820f041c084c78700be00e401881390eb1041e01981b7103100ce08380330711041e128852102ce041c1268359035a00ba083c359005e106c02f80390be209440b383db02b20f7410583090226140c1d080ab0366041c3ca87730f1e1c7c106838102120e8c3bf410786b200bc10583a10366017c01c82510612140c0ac81670226106c2f883db044a083c3e0853d0f5a041c1c083a38942111c33143a18eee08943d2435984a2017c01c835906120e2428183a1044a0834064877f0836190a1d0c25106b20c2402f80390712140c3b9820f0f5a122428a852109460f9426d438987121f2c11487728713089411387a086b30944290816703320934105803380be00e41ac87cb044600ca1acc05f0072089c10f86d6869f04e43b7431982721d2a105c25100be00e42a5813b07421eb410587b486130c2418c8783043e1e1a18cc22504562062184c7b10ee608843da42e787b60f7421882fc858b0f6c1ee82c485971e3c10c880a85630e0412242a987b20f6c10085e905961e52083c105020e1cb212bc0310ec9058601a81cc8297095c37d865b04c61a9202fc14b00be0f5c1ec831905621c320a5c2e700be05840a5805f07b60f641da838f0e1108de1c7839d0cd1052e1eb87110df2052c1eb866b07b60e4c385414b8a5e0f5c1ee870708d60f6438683db0e16148430186c1069e0a7c41982a70de2138411b814b0dce0c24347416187ae017c15483d90e1a0584158c3bb0e290aa602f83d9063205861d9815902c20aa4158814486330efc1da870e85cf0ecc0b0815905620502165c86d04621f02100c2010f421dcc10d877e8403080440b82190f95062e20083f308c1017e0c585e5081a017c18586bc83170f5c1ee8341064e0cac0c582b10eb9062e185805f8bca0e2419583a30bca0e24195805f07ae0f741a082ff05621d7a02fc5e507120cac1eb83dd00be0d0418682b10e35017e2f2838906560b8c219802f04fe00a40c5804b05960f5c1ee83470162017c2a685a905ce0c6429f82b106b110ce219863d019110ce070805d02ce14541eb83db02b214842698111065d1036420832d05621d821c4c3b302b20584158859b0ec10d8e024804b06c50e1e20684110f9503de1c380f70711102e20d84cf0941101e11888d88807133c04943fd888215d403043f582be055c2a043e58836129a1efc6b3071e1ada1e3c16b02810f0e48d821d12050f060568022876305dc0ad813f059f023404782ce870f0e1c15084b504090eb6210836f88a61182198c0290acd0c7e21983c0862b06b40f44015802a0f0a065c015019505ae00a816a8533005414c4087802a021a177c0150a1502ce00a80b285ab00542a742d3802a132a168c0150dc10b3e00a86548047005401142b3802a102a14dc36b0001046e0af811a81db0dbc0764297852a10ea02cc059063d03be20883a480c703bc0314291895a15e2053c01503f2029a147c0ad05dd09c617e831083f310141fb846083ef260448c821b129106f6273850683030744453417187ee1024253411985220a3c22c846681db0dcc1af898681c70dbc1b6835b1311020623680810d19026628d85068117229445740218a32141a00fc8b5064e22e200ac015003e151429d80ec802b0b4416a801f0712054c00a85c30a220f8c2a2853b0bee0e7c31a401f8132022c01080150a120e3c00f86248133022c04c838f002a07e420383f505aa12941c886350c62060c31c848f01c50266045801502e218ac0c181188117005420383f508060ff404580990a6218ac28481bc8133060400a85090131005626c8014837b) (q (ReplayFast.packedGroup 6 0x47c059421385da0d1a0fbc1470d261a220e5c1f7042e24ac10989548107114c04141af835e0812004c00905650546095815082d3116414581cb02d101fe237807e836314ac0d8865904aa1b72093c127079903ee07d80ad05e5097e132825f04c2197a12fc26304be1bfa132c0010d520994325426184c219ea023c1b1008d0dd6258807686e31b141ce839b0cd905660ac8350820f041c000436b80020e6c1cf864a86d313fc2314187830e15ca1b3c5c108c5061e014818686cb17841a6831080af015c18842cf83f20b3a1b1c15702ca045a1b0c1550ad9065e2398481015e065a1afc58f0bd607a21acc473015e07a21a7c38b065d0d36028800909710d0e0e988fa84bb0974459432585d60d1a165c41f031612920e4c1e3039108c6118890a852f035c103428985120b2a040c6b50d5e1a8c33f86b901021ac2104c297041108de11b870b072619aa191c6c903d1054e0ad815282cf148c28b84d2825f081c350816681af035c097432185fa118a18cc4b309a5022e452808b06320c9c456431f883e06cc278845e835f036c06b81af04050c7629984d4863713cc180405f83f2017a18cc8a511550c562998506861f0f240a34309861214b433c430987260f42180c5190a1e134a17ec41f09f20bde0d98460850b0a1417b89210656224217bc3270652225a142c895123e0cb4493415382a604fa0b6c16d0509032e0fc80ca82c305dc0b042f583f20ec2173c473062903260cc80c8850b11b414242bf854e11f2116c177057d08ae115822d11c90a261b6828885970b2c1b2428986e60a2210bc22d042e241a168c24b03220b42129c1f901660b020d8c52b04a6097c328412f81b600e2089c1f905dd033606681b0811b12c41ea4023811a023c01140938226024a064c017019102de09780b685cb225c0e988fe85c707540e788a284b715bc12d42e186aa0f8216ac8a91216074449842b7927622f40e8891883fb07f428e425b8f661d5c0e887ee84b30074190403b800600ea107c9331156074448641af856e00e202bc05701e60bf20c6c18d0cce194412d865881ff12c407f418d835e096413286e280eb063403a86530cb501d61078074859b10642304287850e00e2144c2cb11e901fe144807e810f114c043421d87de014a0a4c9131202087446540f7829203da018c031073a0e4c37e425d897a22c2107c20f04ba1b7a165c37506ee0dc44c54299898e1334028413388aa0aca070c0e1026604ac14c4289851200e2023c0470de90b2627b84fd00a10b1647c86c8812b015c04a42c182ee04fa0e2c46509c60aca08cc5070a3210f4169407b80f604640e2414382ba05540a142a9896e06ca14cc0ff0071075e0bb81d68463256411888de85030cdc1a3427f88421182114c2291235095e06481a68183034c01140b7818202dc01c421582be055c0a0402f805e000204ac3850129020e0418322841f096413286e884170ae4078803884130b041e188cc8403007407441f5825200e20edc839043620020e6c2790229071e0b580388383107c140845e8013002418f41b380120fb20d8c00905e90676004845c833700241fc4015801200520c4c009033901fe004807e82d3002410441678012179a0b0c00905310566004848a8227002424240538012014a086c009092d0426004842e81c3002423d40d980121232066c00901b10326004843480bf002416a40078012001a001c009000501460048524807300240b440338796060a018c65f071e1972014c50508c500260c4802900120b5c02f803902720b94064402980120b5c070835d05ca17c412b4009801200a41eb83dd061a0d0a017c6b7072a1aca004c0e100be00e40b38159005e00c43ae8009006604e40894033801200bc014810d05ca1e2a004c02907ae0f6c01980dd061e0f6c1eb802f0f72017c01c80310eba04e43c5800905c615f41b58160806700bc02f803900621d7401981390f16133c0664033805e17c44218029001214541ed852107ba0e6400084db00a220fc1c08647061e00ca018c1090062062600483d707b60f7c1878028821300bc17240cd805e0b8c2be8009097605843dc4029805203340c4874302121c8c00484bb099e0b8c2be81cd02c200dc38f863d0e6506260c483770e3d0626301835f0e75033635e80cd02130024000800907ae0f6c083c39b07221b2a066c4470199038617280e1109e1e841ae860310d90386172837306be1ab43c540cd8976002428a852105c6134c2be85f1019a1f041b081f4819b00ac0e6407789260e3c1ce8662808f1bcc1cb8658806700241eb83db0d660e5c35b402982ce14541eb83db02b2148408b832f09ae017c1bd8038801b0fec2524009801a033400480e100ee011c01987cb0f7a1c8c3b98029020a082c171857d070e12f42e6403381c2002408383d707b600cc08482c5088e0cba084c00d021101de0708009019a003403b803305ce04263c7823110b500ce083803280ef1f2c3de87730a920b9c21282e3070e12f4180807681c306cc0704009801a038402f8039001204ec1544009820e0024019c00d0a2a0f5c1ed852109a60cba004c0e100be00e409d8009056203341078033021208c40c44109801a00cc3a187e9009a0422004c0e100be00e409d820f019a0034100800906c21e82004c0e1006608c420a847f0e3e) (ReplayFast.packedGroup 6 0x18e1a9829a80b708e406b812f03fe0a1a02bc00d04c60ab4320867d02de0f9a029c33b04e100be2dd8440801b014c017806d001a005c0cc805b0375014e036800d036e0d8a017c0c3001a00bc029817f02be051431e808508c6062c1e4855b0989014e0068491001a00bc09d863d010a0db41b98872805f00340b2817f00da0442006c17f001a023c0178052801b015c029800d0176039c0db8063010e04d2031c1f901ce05fc03180a680af05fc00681b700da054405d80530072039c0434053801a06dc0368114801b01b4006402f81ca02fa006c0c300ae02cc0ee805702fe00bc029805b00c6045c26e82fb012a0274006405b84f20b2a029c02f01660394073809f00b6160443f817f03da06ec02983ef07f6003421c8138813f057404f80a1014602941b082ef04a60fdc20483ff02e2129418d8298805f1aec0f6802f0b6606ec05980e701ca02ec0bf810b01aa00e409180e30316156a017c057016602ec02d802f017a05fc26e806303da1aec08c890501c500be35d80bd02fe07b4031812509ba0d9c09d80bd022603c4017411387a6049a02dc0e501ce05fc08581a901aa00e4095805a81ab044c09a40b382fe04440ac82f480af02cc0bf833b01aa046c05e856900ae0c441f783fb086e04e208dc279016503560e680b2817f0b3c08981f4816705fc05984dd067607b405f80e7037602ac43f83110b02047a05fc0bf016709b40bf81610216030c05d81a9026a00e4095812301660bfc02d40b382fe02cc18882f101aa046c071416182fe044417a80c302b300a4116408783f2021a08fc17f023e15c209cc0bd07aa129a04ec3d5013904ce29a84e8819313f427b82c903ce0322006c3ef001904c602981ba810f10640434125823212a208dc4a30316046a090c5190a1e0c7a08fc21d037504661fd83f30892069a087c6ab055a1b52007c42108c217ac03982dd08a6003c1e7408788c2163c04340f78842163a038c2a101ed00260da81f9036e1554038841f038213e4278810f098e12740048310821f0b2c038c1b708c601c4087811906720c0422d829101c612c412c4119821e01c423181b706220c0422d829101c612c41a8812506660d1a087c4630796062c231850500e209d40f9853304f209bc2aa81a902320d1c28f84b106b20f240ac83e1040212a409682c480e3118c2aa81b700c2043c1368183000a062c27e84f700e1043e2318061000a13f4277810f0415046e03984b905f900260d980088233066c2398346821f0b0c00240618a0a0012005c55100160182083c447017903c623b821e81d302bc17340c1832a030206dc193026501e60e48078819714dc08c40a981960b9415b40a782d6051204cc54702c607ba048c1a906b207ca041c2d503aa0d0a03ec1d50cea073c19388a080f305a4028407186220d1c19a82eb069900fe102820301b61bb2019c535078a06f2002c18b08c601f40028139007e00840fd85b7075e0c4c038803302e6156c2d8814f020e1a2401f809100f204c409c80890152072c085829d03ea076c29c407180fa001401f852901d1001603e85290316118c002803300e209dc0838209043e09b4102400588c61704002820906d5001603e85290316118c1028207062611a42c785b7000a0784210841900d606ec11c80d902fa0c44192832e80fb01f404180e501ce05dc0c5846303f2053c0f980a701e20f4c0878941013205140b0811f03420c8a087c07d0106039c07280a70576118c019818b025a04d40eb810b0152041a078c689095203c40ce4083847601f40a9819d0582047c364817708c600cc0a7810f04aa07ca03ec463024205ec0a6826903d601f40db81b50b82020a065c2e3056d020e231817b019621f404c814501060d1c19b82eb065d032e231818b019614dc15a863d09ea046c1888213064a12e2090c4630b820484105c27b068e1b6c197412183e6032c0c584630242250401085470952078e02a836a8243032c23183c904020844197834705d61202069c19f0cc1032e231814707960c3c11d80d3024209ec0bd813f035206d404180cb084217ac14040cb82a60114065828f068d048623181470796087c1b540d381a609a415c8463028e0c3c11d818b03e606a41af84210242078c0cd84b7051904860a383cb04a9034e2318153047605340f9819f048e19841af842105c102a60bb81f900aa087c34480d30952039c090820b01520d1a10fc227043e088411488cc8443088c11088d0844f08c41158913045e232a10fc225043e089c47341a7834e06ea02bc057022d0bce18581ba82db191434b86a50d0205b436142ed8da21a9c34c864902da1a12140c2810695016e059887d00b50a0617f8280819705ec06542b392e60ca44bd40b383f202cc116428d86a20f82132c26f034d08ee0ae8155027d046e145831081db08e411d80ed023600e200dc59d110e0994194801b0436251a064c0c900a102a605483c0851706cc37780508133144c04c40218a22008212cc35111360964092401b803622fa09ac135025a00e2100c01104010326064847484cb24544a2821b12e9098e354869b0d0e192c0b686d481db00e4146829681c7038c076426186560cb44b74217842e1afc1da86c081db03b44c5835d131d09561ac8346849f25040fb824e8427084c1884217877a0ee436740b3828a))) (q (ReplayFast.packedGroup 6 0x14dc27e853509f200140f6807a80d701cc22382cd08a210642f5818b00a212e4035803b088e06e403d84e506e101ee0f98071801a0dc201dc187007501ae0d68447083217ac2c781ed01d207a40aa8065868e0f8c030c36900c1016e12d853903a61e9a02cc44f08e9006e00d8910806f00dc061888b11a2000c02d403780ca00dc4408059010100de01b808080cb234421081731116016e0e8858f11ad00de01b88ed060623bc03285c90b520fa40da81ab11ca234c12282b101360dfc02d88f280cb06e447b803711da0c0c477842711a2104422084c3036a239201bc1ab05ae01bc00488d300ca222c0dc88f708522344472803709861a440ba821f041a0744194800b11ae16544784065837223dc469842900d6234416b806f0012239401b81fb11e2130c3488175043e0c9c09e88f480b70d5411a800a80b31e7c02e8059020e0014014828880b3018c004405580e20d52029c4510389013e20f81bf04920a64251402783e60b0c0dd400b80a62534027895700aa002c4968909009e255c0dc8883006e009c2b285510691013e01385610dd615942a8800b125a242402d842905d20e7c31f4027809e255c4848027114e10640e8858f125d009e0278957121215fc4a68417004e252c09b88dd074a01560db8942809f002c484843f00a625342ac8065114e015444180271296013c0dd40279212073c013892e809f030c09e82c300b225541938953009e009c0484055836a24244a1805501de04dc46e406580a6253448481d5129600a44aa832d006e002c496841105b2168c375805900b7220c0da82af12850166484803708220b642d186eb0b4e154c2d083e9001624b42148049016a162c4a1823305860ff2029c90902e6229c0e880f7125d009e1d483d308c5002e00581ad12ad002e01381df125e24240c080270352250c0d5888303be24bc484800b11ba073c09b894a8017242408182250015009e013806500a6009c46e81ad12ae24240d4894301de040c11285650ac615442c48557129e16cc02c82330c8e0e441334027804e229c48481d1125e0fac1008027114e016c48481d512960a9400681f280b724240e881d9125d009e02d802703520152013c90900b6252c013812900f6073c497403589660c72013c1ab110606b44ab88dd0016040c0d489428017242401a84110546009c005856480cb06a40d5811480b706a44a181ad12ae24240d58883026e23740778225020615942b185510b12155c4a785b30466130c13340538356220a022c0df065d00ee19f81f2807307cc0f281ba806307cc13a814c8037074449b40198572059c13d40038006118a007c0bd0955000e00c8003013e05e40068421083e10641fb85c100360fd40628045078e003c05e81bb132a12aa00dc5c10032000c050809f02f2003420f841907e6006c0ad815f02460314095802108b6016c0f681f700aa092c2df80308037006400180a1013e05e4006841f0832051427e801b0072014c18c805b017200ea029c00d04f6116c258806300ca02e40c44039813e00340508003003205e40a2801b054e0fcc34485c10842107c20c80bd02f200341f7809501a202ec062803901f2014c06e409582f20fbc06281ed0261006e20f84190572059c2b785bf04f6025200cc0c3013d000e04f80c3013e02ec23183c9013e003405183a70402084420c841f0b820fcc2ad80a509ea00a40508179084200e4001819b08b6072414986890035000e20c841f0b820f241f9855b014a000c1008211003213d427d84210a3e0274053801b8c9e0dac1b8829f0035029e12184a8814b148c0b28167069d028e23183c90842107c1f9812d023a0d5c1f040a183e2027e210809f0012020204fc09f029a118a04fc41f083202f421083f308c617041a58347000a13dc27e809f03760c442aa81f303420bac0cf8364813f118c20f8419017a17041a58005054e0d1c04f81ab032e07ca04fc3070695027608680fe812b1d543d781d10fd9021e4b2895f06ba259a040c3670695018e007805b0102018c13780bb08c614cc0bc800d010e04b400c83ab0311021e23183010629018e02d808108c613f41d5800f00b60034137806280630034018816d04c60edc1764081888a132426882f680c7006405d80e080b706dc0f88367001e01cc0c584630186003413d806302f206a405d8081026a18f407c80fd0472016c06e40818042093a031c00d04f60d9c007846309fa13dc05d81ed018e04ac01c823f05920a2c22b833b0d8d016e006827b06a6014a02bc0fd065d00ce028823d04ad003e00780330176030c063818b010e0a5a019c00f006600341048057001e0824019825103e207b406180310766051a02bc26f0352018a018c057021d003e06380bb0352030c0f68033001a118c0fc84fd006209bc007833b00b5003e23184fd001a0d040078045074e05ac07d80dc80ef0d4c06e400f84fe0aa4007403188c607e40d481f1018607b40198251001a09ec03b833b08ae0b24258833b08c60a5400682a7061200c429782bd04e617542cb846d0b0a03ac3414077801a118c1a085d1008a0e9c0b580fb00ed00ce0c2833f067a0254231818b0a6a00cc0f6845703e202ec04e80ed010102762318033031606140d780818412020204ac463005213f4274405b80b60d4c197408782a60362036c00d0955) (q (ReplayFast.packedGroup 6 0x2600c800908c6163c1a280170121006600585d0802f17040f8834a8017002c0044013883601f401f8447094613e4016400980120046008806f003e001c00b40018046020c01280130002006413e8081010d00660098001041e008c012801903a20de449a4019804a243c0098001041e118c28080268003108400082de8027004c2318501003209f2013c37904f9004e107801300d20df413e40238046009600a84628047227401188af06da22aa011c463111a073c454850111660066005837703ba004a00ac4ff004a02f40fc80230b8212ac2e581770032137407980670029009601184fb09ea010c20c84490b820d2c012800d06ea0142012c0370695008623184b300f600d200dc461068e114c240401180de0cec231801b060a004401283d48023002c23180c300061184229802300420034008402186ce01c200dc023001601bc18884470006118422984630076003406180118022022a005c06b0db20eb4001802306ce0004005834705021b64231807304fe114417f83ad090202b400d84050316025c1858091004e09d425280ca8037099401984f909fa0012005c00104fe11440c586d9012e000c00f805d09490006185809708c61b641d6836700020a040a6803880030c2c04b817305e6062c231806b0db2003406380bb005e14040328107005218f4008800b0042000425e801b04b900be063846302e6008c0178007001a0d9c08381e2805f062c0fb4029848206ba012c1bb03da0092011c023001a05e4017800300520da402784630bd626440838011017601d4018863d031d00c600983e106ee0082017c02300de0da400f402386ce0d1c23183690046000c23085eb08a6041c0048281015e00c2012c0ab070600ba011c06108c500862e8830b061a0bfc4b588851226004c082896300960cc4012854d001616a4026805512d1004e465802100262222010c023004204f4061803d06d202f40024023804204f4061803d06d2111c00240218042222400988ca8043238c0b9836d11c1004e0e8806b11a90046128814d0b82004402c81f301a60cba008c00704a2170402c802100b6170400884b7065d004615381790b8206442f980230022011409580930026015c125824d0092081c2008088808b05e42e0814102460112010c251029a170412f814b077a05e402c806300420afc0c585f300f2050c275807f049501e603582010126023c054406384a201642e0805b87920112011c06301ea008a02cc251029a16fa020c1b5003d00fe289851f00b60b3201bc037085a07b402c403788e20b3200ec01d09120c5a00ec5010912131c299826f040a00fc00e8078800f13c427c80070082107c2f54019801a053c0f940078906107c252853309e20254003850103f2127c02e808d093a01042578499075e0a0c06d8313029a13fc2e0801902e600dc04c809b06ba25fa04dc35d127e073c494409992e624840e7893c806f085c14e836d06b625c200cc1f9008212bc24c80db028e250443e8569006e006411b4095893e17aa008c011038500de0bb80370d3a1292003c0070059024e06082d080fb17ac039807d000e15ea040c487089901a628081c0809f13ec231403d8186020201bc1f900d2019c01e402b834a068c16980328017052401580370432002a015c21b080d0096151802b0049005e00b804e8067005c0194089802e032203cc01700f1021600b834c80ff005c14b407d802e048202fc01700bd01ee00b832080eb005c0664065802e0b22031c017016d017600b829880b7005c0d94051802e066a024c0170bc5010e00b8108800f005c0034041802e014201ec01702ee071a017c5b3019e02aa016c0170125007e00b806280330a14054807d00f6007a00bc0170332010400c805b037500660248019005e0b740164019805a010c01e804102ca055c15a81110031012601782db005901060168599005f00b400b819905760c34185802f00820cfc0134041812a148c01682ff02ca0e341858049008200b4197855d0ae1012604a8523005a0bfc0b2838d0616012419781670ad20852024c049005e0254291802d05fe05941c6830b0a06059c1974049855600be016817302ae057c09f863d005b01fc024802d005e05940ab82bb036a1c8403285bc8093016c024402d80fe01d400b808500ba00bc0cc82b9056a022404c80b1001a00b425d827b0375026603a802f00ba005c0cc82bb004d02263e3808901621552044c0170c760cb4014886e805f15bc017405b818a1552017c02f00fd012603a84c0805f022404c805a805b0124016840f085200ba03fc49503f901d60db807f010a005c15c82b50f5e06e4390809d06c601d42a6818d0b520fa418287bb01360ac411a8100813b01fc0db87af05720ad42238095036101fe24a81fd00fe125404cc1d504b50256006855480ff125404281b90aaa02c403f8721083200a41b78285012a12443e44095802e012420982f880ff06e424a8555016202140b2815705761064032802906de07f400b81d107e218ec393407b84c20aca03ac02d069101ae001858e80cb11542b7807e8077111c0dc803b056a0ae400b85550162003403a872b0f5e18ec18580848077111c20c85eb0b1e01ac01d81ed01d207bc04c81550a22019201dc06b088e06e401d807b03e609ac1b8407b888e01c2035c44700d6) (ReplayFast.packedGroup 3 0x1b38463000e0024005806b0006041c00284fd029a002c03980110bd6062c006800f000202bc0f782eb01090006000801a802307e4029400580020012007c00103e50036000834680170d2c000c0110012002c00680130002070400740018026030c004801503e201ac008800b001a00840468000802700542318533001210640098011006e030c0f8806b0016003422182c700be12c4000c04700010056008806d001700242318015026500260058008800f001c231400980120d2c020841f002200240f681f1001a07e4231807b0bd613e400e84c704f600ac03b40098006002400b84630a6a13fc27440178082)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14632 : (runProg 6 (evenMask 217) (s14632,get4 s14632 0) p14632).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  intro h22 h36 h42 h44 h78 h82 h84 h86 h88 h90 h102 h104 h106 h118
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u120 := (R u118 (R u104 (R u88 Z2901 88) 104) 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s14632 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z6406,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1282 u90 90),(R u113 Z2534 113),(R Z4408 u90 90)⟩,⟨⟨(R u65 Z237 65),Z6747,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1470,(R u49 Z2921 49),(R (R Z5422 u90 90) u102 102)⟩,⟨⟨Z565,(R Z7215 u82 82),Z565,Z565⟩,Z1847,(R u118 Z3221 118),(R Z5775 u36 36)⟩,⟨⟨(R u79 Z790 79),Z7729,(R u79 Z790 79),(R u79 Z790 79)⟩,(R u44 Z2191 44),Z3557,Z6122⟩⟩,⟨⟨⟨(R u65 Z32 65),Z6480,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1300,(R u118 (R u113 Z2573 113) 118),Z4552⟩,⟨⟨(R u79 Z331 79),Z6938,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u22 Z1515 22),(R Z3013 u90 90),(R Z5530 u90 90)⟩,⟨⟨(R u79 (R u78 Z647 78) 79),(R Z7253 u82 82),(R u79 (R u78 Z647 78) 79),(R u79 (R u78 Z647 78) 79)⟩,(R Z1920 u102 102),(R u127 Z3258 127),(R Z5962 u82 82)⟩,⟨(R u84 Z949 84),(R u44 Z2261 44),Z3632,Z6168⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6540,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1382,(R (R Z2671 u20 20) u36 36),(R Z4968 u90 90)⟩,⟨⟨(R u88 Z393 88),Z6995,(R u88 Z393 88),(R u88 Z393 88)⟩,(R Z1631 u24 24),(R u44 Z3087 44),(R (R Z5555 u90 90) u102 102)⟩,⟨⟨(R u78 Z719 78),Z7567,(R u78 Z719 78),(R u78 Z719 78)⟩,(R (R u104 (R Z2077 u102 102) 104) u120 120),Z3318,Z6026⟩,⟨(R u22 Z1027 22),Z2362,Z3763,(R Z6212 u82 82)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z6616,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,Z1407,(R (R u118 (R (R Z2802 u86 86) u102 102) 118) u120 120),Z5010⟩,⟨⟨Z459,Z7108,Z459,Z459⟩,(R Z1762 u106 106),(R u63 Z3140 63),Z5606⟩,⟨⟨(R u79 Z750 79),Z7651,(R u79 Z750 79),(R u79 Z750 79)⟩,(R u44 (R u42 Z2140 42) 44),Z3489,Z6072⟩,⟨(R u88 Z1158 88),(R Z2478 u40 40),Z3868,Z6278⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z6414,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1287,(R u113 Z2538 113),Z4456⟩,⟨⟨Z247,Z6889,Z247,Z247⟩,Z1481,(R u113 Z2947 113),(R Z5429 u90 90)⟩,⟨⟨(R u44 Z585 44),(R Z7226 u82 82),(R u44 Z585 44),(R u44 Z585 44)⟩,Z1854,(R u63 Z3234 63),(R Z5802 u102 102)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z7758,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,(R Z2237 u108 108),Z3585,Z6130⟩⟩,⟨⟨⟨(R u1 Z37 1),Z6494,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1304,(R u49 Z2598 49),Z4636⟩,⟨⟨(R u79 Z341 79),Z6971,(R u79 Z341 79),(R u79 Z341 79)⟩,(R u78 Z1542 78),(R (R Z3017 u90 90) u106 106),(R Z5538 u90 90)⟩,⟨⟨(R u78 Z702 78),(R Z7279 u82 82),(R u78 Z702 78),(R u78 Z702 78)⟩,Z1931,(R u63 Z3267 63),Z5980⟩,⟨(R u88 (R u84 Z1001 84) 88),Z2342,Z3642,(R Z6176 u82 82)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6558,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1389,(R Z2694 u120 120),(R Z4974 u90 90)⟩,⟨⟨Z406,(R Z7040 u82 82),Z406,Z406⟩,(R u49 (R u1 Z1675 1) 49),Z3106,(R Z5564 u90 90)⟩,⟨⟨(R u78 Z723 78),Z7584,(R u78 Z723 78),(R u78 Z723 78)⟩,(R (R u104 Z2081 104) u120 120),Z3326,(R Z6034 u82 82)⟩,⟨(R Z1072 u86 86),(R u78 Z2384 78),Z3793,(R Z6230 u82 82)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z6664,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u84 Z1425 84),Z2806,(R Z5023 u102 102)⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z7131,(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,(R Z1789 u36 36),(R u127 Z3154 127),(R Z5623 u102 102)⟩,⟨⟨(R u79 Z757 79),Z7677,(R u79 Z757 79),(R u79 Z757 79)⟩,(R u42 Z2145 42),Z3498,Z6088⟩,⟨Z1181,(R u49 Z2515 49),Z3881,Z6292⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6436,(R u65 Z20 65),(R u65 Z20 65)⟩,Z1292,(R u49 Z2545 49),(R Z4516 u36 36)⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z6907 u82 82),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,Z1496,(R u113 Z2956 113),Z5482⟩,⟨⟨(R Z613 u108 108),(R Z7235 u82 82),(R Z613 u108 108),(R Z613 u108 108)⟩,(R Z1868 u108 108),(R u127 Z3249 127),(R (R Z5811 u102 102) u120 120)⟩,⟨(R u113 (R u65 Z853 65) 113),(R u44 (R u42 Z2245 42) 44),Z3613,Z6140⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6510,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1308,(R u113 Z2623 113),Z4704⟩,⟨⟨Z353,Z6979,Z353,Z353⟩,(R u63 (R u15 Z1572 15) 63),(R u127 Z3050 127),(R (R Z5543 u36 36) u90 90)⟩,⟨⟨(R u78 Z708 78),Z7423,(R u78 Z708 78),(R u78 Z708 78)⟩,(R Z2001 u40 40),(R u63 Z3274 63),Z5990⟩,⟨(R u84 Z1005 84),Z2347,Z3680,(R Z6188 u82 82)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6578,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1394,(R u118 (R u113 Z2731 113) 118),(R Z4981 u36 36)⟩,⟨⟨(R u65 Z437 65),(R Z7052 u82 82),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u113 (R u65 Z1701 65) 113),Z3115,(R (R Z5578 u90 90) u120 120)⟩,⟨⟨(R u79 Z742 79),Z7606,(R u79 Z742 79),(R u79 Z742 79)⟩,(R Z2130 u106 106),Z3357,Z6042⟩,⟨(R u22 Z1082 22),(R u63 (R u15 Z2417 15) 63),Z3826,Z6250⟩⟩,⟨⟨⟨(R u84 Z187 84),Z6692,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1430,(R u127 Z2846 127),Z5042⟩,⟨⟨(R u79 Z544 79),Z7151,(R u79 Z544 79),(R u79 Z544 79)⟩,Z1800,(R u118 Z3208 118),(R Z5676 u102 102)⟩,⟨⟨(R u15 Z766 15),Z7691,(R u15 Z766 15),(R u15 Z766 15)⟩,(R u44 (R u42 Z2149 42) 44),Z3519,(R Z6102 u82 82)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R u113 Z2526 113),(R Z4085 u102 102),Z6310⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6452,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1296,(R u118 (R u113 Z2568 113) 118),Z4532⟩,⟨⟨(R u15 Z308 15),(R Z6914 u82 82),(R u15 Z308 15),(R u15 Z308 15)⟩,(R u22 Z1502 22),(R u42 Z2981 42),(R Z5516 u90 90)⟩,⟨⟨(R Z617 u108 108),(R Z7244 u82 82),(R Z617 u108 108),(R Z617 u108 108)⟩,Z1875,(R u127 Z3253 127),Z5858⟩,⟨Z917,(R u44 Z2252 44),Z3617,Z6156⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6530,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1370,(R u113 Z2635 113),Z4732⟩,⟨⟨(R u104 Z386 104),Z6984,(R u104 Z386 104),(R u104 Z386 104)⟩,(R u127 (R u79 Z1598 79) 127),Z3068,(R (R (R Z5548 u36 36) u90 90) u120 120)⟩,⟨⟨(R u78 Z715 78),Z7433,(R u78 Z715 78),(R u78 Z715 78)⟩,(R u104 Z2061 104),(R u127 Z3296 127),Z6006⟩,⟨(R u88 (R u84 Z1015 84) 88),(R u42 Z2353 42),Z3756,(R Z6196 u82 82)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6598,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1400,(R u113 Z2744 113),(R Z5002 u36 36)⟩,⟨⟨(R u65 Z447 65),Z7095,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1735 u36 36),(R Z3121 u108 108),(R (R Z5584 u90 90) u120 120)⟩,⟨⟨(R u79 Z746 79),Z7642,(R u79 Z746 79),(R u79 Z746 79)⟩,Z2135,Z3399,Z6060⟩,⟨(R (R (R u22 Z1102 22) u24 24) u54 54),(R u127 (R u79 Z2443 79) 127),Z3832,Z6258⟩⟩,⟨⟨⟨(R u65 Z221 65),Z6708,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u84 Z1440 84),(R (R (R Z2883 u24 24) u40 40) u54 54),(R Z5051 u120 120)⟩,⟨⟨(R u79 Z555 79),(R Z7178 u82 82),(R u79 Z555 79),(R u79 Z555 79)⟩,Z1814,(R u118 Z3214 118),(R Z5721 u102 102)⟩,⟨⟨(R u79 (R u78 Z786 78) 79),Z7706,(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,(R u42 Z2153 42),Z3538,Z6110⟩,⟨Z1247,(R u113 Z2530 113),Z4116,Z6338⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z6408,(R u1 Z4 1),(R u1 Z4 1)⟩,(R Z1283 u90 90),(R u113 Z2535 113),(R Z4413 u90 90)⟩,⟨⟨(R u65 Z238 65),Z6817,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1471,(R u113 Z2940 113),(R Z5423 u90 90)⟩,⟨⟨Z579,(R Z7216 u82 82),Z579,Z579⟩,Z1848,Z3222,(R Z5777 u36 36)⟩,⟨⟨(R u79 Z791 79),Z7740,(R u79 Z791 79),(R u79 Z791 79)⟩,Z2229,Z3561,Z6124⟩⟩,⟨⟨⟨(R u65 Z34 65),Z6482,(R u65 Z34 65),(R u65 Z34 65)⟩,Z1301,(R u113 Z2575 113),(R Z4568 u36 36)⟩,⟨⟨(R u79 Z334 79),Z6942,(R u79 Z334 79),(R u79 Z334 79)⟩,(R Z1523 u14 14),(R (R Z3014 u90 90) u106 106),(R (R Z5532 u36 36) u90 90)⟩,⟨⟨(R u79 (R u78 Z648 78) 79),(R Z7254 u82 82),(R u79 (R u78 Z648 78) 79),(R u79 (R u78 Z648 78) 79)⟩,(R Z1922 u102 102),(R u127 Z3259 127),(R Z5964 u82 82)⟩,⟨(R u84 Z951 84),Z2300,Z3633,(R Z6170 u82 82)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6548,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1383,(R u84 Z2682 84),(R (R Z4969 u36 36) u90 90)⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z7000,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,(R u88 Z1643 88),(R u44 Z3091 44),(R (R (R Z5556 u90 90) u102 102) u120 120)⟩,⟨⟨(R u78 Z720 78),Z7577,(R u78 Z720 78),(R u78 Z720 78)⟩,(R u104 (R Z2078 u102 102) 104),Z3319,Z6028⟩,⟨Z1049,(R u42 Z2365 42),Z3765,(R Z6218 u82 82)⟩⟩,⟨⟨⟨Z172,Z6628,Z172,Z172⟩,Z1410,(R (R u118 (R (R Z2803 u86 86) u102 102) 118) u120 120),(R Z5015 u36 36)⟩,⟨⟨(R Z480 u14 14),Z7114,(R Z480 u14 14),(R Z480 u14 14)⟩,(R (R Z1763 u102 102) u106 106),(R u127 Z3151 127),(R Z5615 u36 36)⟩,⟨⟨(R u79 Z751 79),Z7659,(R u79 Z751 79),(R u79 Z751 79)⟩,(R u42 Z2141 42),Z3493,Z6078⟩,⟨(R u88 Z1159 88),(R Z2503 u108 108),Z3873,Z6280⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z6416,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1289,(R u113 Z2540 113),Z4472⟩,⟨⟨(R u22 Z263 22),Z6900,(R u22 Z263 22),(R u22 Z263 22)⟩,Z1491,(R u113 Z2952 113),Z5435⟩,⟨⟨Z594,(R Z7227 u82 82),Z594,Z594⟩,(R u104 Z1856 104),(R u63 Z3238 63),(R Z5803 u102 102)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z7765,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,(R Z2238 u108 108),Z3589,Z6132⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6496,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1305,(R u49 Z2610 49),Z4680⟩,⟨⟨(R u79 Z343 79),Z6972,(R u79 Z343 79),(R u79 Z343 79)⟩,(R (R Z1548 u86 86) u90 90),(R u63 Z3037 63),(R (R Z5539 u90 90) u120 120)⟩,⟨⟨(R u78 Z703 78),(R Z7289 u82 82),(R u78 Z703 78),(R u78 Z703 78)⟩,Z1933,(R u63 Z3268 63),Z5982⟩,⟨(R u88 (R u84 Z1002 84) 88),Z2343,Z3649,(R Z6182 u82 82)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6560,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1390,Z2700,(R Z4975 u90 90)⟩,⟨⟨(R u1 Z414 1),(R Z7041 u82 82),(R u1 Z414 1),(R u1 Z414 1)⟩,(R u49 (R u1 Z1678 1) 49),Z3108,(R Z5573 u90 90)⟩,⟨⟨(R u15 Z726 15),Z7587,(R u15 Z726 15),(R u15 Z726 15)⟩,(R (R u104 (R Z2082 u102 102) 104) u120 120),Z3328,(R Z6036 u82 82)⟩,⟨(R Z1074 u86 86),(R u78 Z2390 78),Z3794,(R Z6232 u82 82)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z6670,(R u84 Z183 84),(R u84 Z183 84)⟩,Z1426,(R u63 Z2814 63),(R Z5025 u102 102)⟩,⟨⟨(R u15 Z531 15),Z7133,(R u15 Z531 15),(R u15 Z531 15)⟩,Z1796,(R u127 Z3166 127),Z5658⟩,⟨⟨(R u15 Z763 15),Z7686,(R u15 Z763 15),(R u15 Z763 15)⟩,(R u42 Z2146 42),Z3505,Z6092⟩,⟨(R u88 (R u84 Z1213 84) 88),(R u49 Z2518 49),Z3886,Z6298⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6438,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1293,(R u49 Z2549 49),(R Z4518 u102 102)⟩,⟨⟨Z300,(R Z6908 u82 82),Z300,Z300⟩,Z1497,(R u113 Z2958 113),(R Z5510 u90 90)⟩,⟨⟨(R Z614 u108 108),(R Z7237 u82 82),(R Z614 u108 108),(R Z614 u108 108)⟩,Z1871,(R u127 Z3250 127),(R Z5812 u102 102)⟩,⟨(R u113 (R u65 Z856 65) 113),(R u44 (R u42 Z2246 42) 44),Z3614,Z6146⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6512,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1341,(R u113 Z2632 113),(R Z4712 u120 120)⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z6981,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,(R u63 (R u15 Z1573 15) 63),(R u127 Z3051 127),(R (R Z5545 u36 36) u90 90)⟩,⟨⟨(R u78 Z709 78),Z7424,(R u78 Z709 78),(R u78 Z709 78)⟩,(R u104 Z2004 104),(R u127 Z3291 127),Z5992⟩,⟨(R u84 Z1006 84),Z2348,Z3682,(R Z6190 u82 82)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6580,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1395,(R u118 (R u113 Z2732 113) 118),(R Z4982 u102 102)⟩,⟨⟨(R u65 Z440 65),Z7067,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u113 (R u65 Z1704 65) 113),(R Z3118 u108 108),(R Z5579 u90 90)⟩,⟨⟨(R u79 Z743 79),Z7611,(R u79 Z743 79),(R u79 Z743 79)⟩,(R Z2131 u106 106),Z3359,Z6052⟩,⟨(R u22 Z1084 22),(R u63 (R u15 Z2420 15) 63),Z3829,Z6252⟩⟩,⟨⟨⟨Z194,Z6698,Z194,Z194⟩,(R u84 Z1437 84),(R u127 Z2852 127),Z5043⟩,⟨⟨(R u79 Z545 79),Z7162,(R u79 Z545 79),(R u79 Z545 79)⟩,Z1809,Z3210,(R Z5711 u36 36)⟩,⟨⟨(R u15 Z767 15),Z7693,(R u15 Z767 15),(R u15 Z767 15)⟩,(R u44 (R u42 Z2150 42) 44),Z3521,(R Z6104 u82 82)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u120 120),(R u113 Z2527 113),Z4098,Z6314⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z6454,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1297,(R u113 Z2569 113),Z4536⟩,⟨⟨(R u15 Z309 15),(R Z6916 u82 82),(R u15 Z309 15),(R u15 Z309 15)⟩,Z1504,(R u42 Z2984 42),(R Z5517 u90 90)⟩,⟨⟨(R u15 Z634 15),(R Z7247 u82 82),(R u15 Z634 15),(R u15 Z634 15)⟩,Z1879,(R u127 Z3254 127),Z5956⟩,⟨(R Z940 u20 20),(R u44 (R u42 Z2254 42) 44),Z3618,Z6158⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6532,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1371,(R u113 Z2636 113),(R Z4824 u90 90)⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z6986,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,(R u127 (R u79 Z1599 79) 127),Z3071,(R (R Z5549 u36 36) u90 90)⟩,⟨⟨(R u78 Z716 78),Z7440,(R u78 Z716 78),(R u78 Z716 78)⟩,(R u104 Z2063 104),(R u127 Z3297 127),Z6008⟩,⟨(R u84 (R Z1020 u82 82) 84),(R u42 Z2354 42),Z3759,(R Z6198 u82 82)⟩⟩,⟨⟨⟨Z139,Z6600,Z139,Z139⟩,Z1401,(R u113 Z2745 113),(R Z5003 u102 102)⟩,⟨⟨(R u65 Z449 65),Z7096,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1759 u102 102) u106 106),(R Z3122 u108 108),(R Z5586 u90 90)⟩,⟨⟨(R u79 Z747 79),Z7644,(R u79 Z747 79),(R u79 Z747 79)⟩,(R u44 (R u42 Z2137 42) 44),Z3417,Z6062⟩,⟨Z1129,(R u127 (R u79 Z2446 79) 127),Z3854,Z6262⟩⟩,⟨⟨⟨(R u65 Z226 65),Z6713,(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z1443 u90 90),(R (R (R Z2885 u24 24) u40 40) u54 54),Z5052⟩,⟨⟨(R u79 Z556 79),(R Z7190 u82 82),(R u79 Z556 79),(R u79 Z556 79)⟩,Z1815,(R u118 Z3217 118),(R Z5723 u102 102)⟩,⟨⟨(R u79 (R u78 Z787 78) 79),Z7708,(R u79 (R u78 Z787 78) 79),(R u79 (R u78 Z787 78) 79)⟩,(R u42 Z2155 42),Z3542,Z6112⟩,⟨Z1256,(R u113 Z2531 113),Z4328,Z6348⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z6410,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1285 u90 90),(R u113 Z2536 113),(R Z4415 u90 90)⟩,⟨⟨(R u65 Z239 65),Z6828,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1478,(R u113 Z2943 113),(R Z5426 u90 90)⟩,⟨⟨(R u44 Z580 44),(R Z7217 u82 82),(R u44 Z580 44),(R u44 Z580 44)⟩,(R u104 Z1850 104),(R u118 Z3223 118),(R Z5784 u36 36)⟩,⟨⟨(R u79 Z793 79),Z7742,(R u79 Z793 79),(R u79 Z793 79)⟩,Z2235,Z3575,Z6126⟩⟩,⟨⟨⟨Z35,Z6490,Z35,Z35⟩,Z1302,Z2594,(R Z4576 u36 36)⟩,⟨⟨(R u79 Z335 79),Z6960,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u78 Z1529 78),(R (R Z3015 u90 90) u106 106),(R (R Z5533 u90 90) u102 102)⟩,⟨⟨(R u79 Z657 79),(R Z7256 u82 82),(R u79 Z657 79),(R u79 Z657 79)⟩,Z1923,(R u127 Z3263 127),Z5966⟩,⟨(R u84 Z952 84),Z2319,Z3639,(R Z6172 u82 82)⟩⟩,⟨⟨⟨(R Z87 u82 82),Z6554,(R Z87 u82 82),(R Z87 u82 82)⟩,Z1387,(R u84 Z2688 84),(R (R Z4970 u90 90) u102 102)⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z7010,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,Z1655,Z3099,(R (R Z5557 u90 90) u102 102)⟩,⟨⟨(R u78 Z721 78),Z7578,(R u78 Z721 78),(R u78 Z721 78)⟩,(R (R u104 (R Z2079 u102 102) 104) u120 120),Z3320,Z6030⟩,⟨(R Z1070 u86 86),Z2377,Z3773,(R Z6220 u82 82)⟩⟩,⟨⟨⟨(R u84 Z173 84),Z6660,(R u84 Z173 84),(R u84 Z173 84)⟩,Z1413,(R u118 (R (R Z2804 u86 86) u102 102) 118),(R Z5017 u36 36)⟩,⟨⟨(R u78 Z486 78),Z7117,(R u78 Z486 78),(R u78 Z486 78)⟩,Z1765,(R u127 Z3152 127),(R Z5619 u102 102)⟩,⟨⟨(R u79 Z752 79),Z7663,(R u79 Z752 79),(R u79 Z752 79)⟩,(R u42 Z2142 42),Z3495,Z6080⟩,⟨(R u88 Z1161 88),(R u49 Z2511 49),Z3874,Z6282⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z6426,(R u1 Z18 1),(R u1 Z18 1)⟩,Z1290,(R u49 Z2543 49),Z4492⟩,⟨⟨(R u78 Z275 78),(R Z6905 u82 82),(R u78 Z275 78),(R u78 Z275 78)⟩,Z1492,(R u113 Z2953 113),Z5446⟩,⟨⟨Z605,(R Z7228 u82 82),Z605,Z605⟩,(R u104 Z1857 104),(R u63 Z3247 63),(R Z5807 u102 102)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z7807,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,(R Z2240 u108 108),Z3591,Z6134⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6498,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1306,(R u113 Z2621 113),Z4688⟩,⟨⟨(R u79 Z344 79),Z6974,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u63 (R u15 Z1563 15) 63),(R u127 Z3045 127),(R Z5540 u90 90)⟩,⟨⟨(R u78 Z704 78),Z7331,(R u78 Z704 78),(R u78 Z704 78)⟩,Z1942,(R u63 Z3272 63),Z5984⟩,⟨(R u88 (R u84 Z1003 84) 88),Z2344,Z3651,(R Z6184 u82 82)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6566,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1392,(R u49 Z2719 49),(R Z4977 u90 90)⟩,⟨⟨(R u1 Z415 1),(R Z7042 u82 82),(R u1 Z415 1),(R u1 Z415 1)⟩,(R u49 (R u1 Z1679 1) 49),Z3110,(R Z5575 u90 90)⟩,⟨⟨(R u15 Z728 15),Z7596,(R u15 Z728 15),(R u15 Z728 15)⟩,Z2083,Z3351,Z6038⟩,⟨Z1075,(R (R Z2395 u102 102) u106 106),Z3799,Z6242⟩⟩,⟨⟨⟨(R u84 Z184 84),Z6672,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u84 Z1428 84),(R u63 Z2815 63),(R Z5027 u102 102)⟩,⟨⟨(R u79 Z539 79),Z7136,(R u79 Z539 79),(R u79 Z539 79)⟩,Z1797,Z3177,Z5659⟩,⟨⟨(R u15 Z764 15),Z7688,(R u15 Z764 15),(R u15 Z764 15)⟩,(R u44 (R u42 Z2147 42) 44),Z3506,Z6098⟩,⟨(R u88 (R u84 Z1214 84) 88),(R u49 Z2524 49),Z4008,Z6302⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6446,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1294,(R u49 Z2550 49),(R Z4520 u102 102)⟩,⟨⟨(R u15 Z302 15),(R Z6909 u82 82),(R u15 Z302 15),(R u15 Z302 15)⟩,Z1500,Z2965,(R (R Z5511 u36 36) u90 90)⟩,⟨⟨(R Z615 u108 108),(R Z7238 u82 82),(R Z615 u108 108),(R Z615 u108 108)⟩,Z1873,(R u127 Z3251 127),(R Z5813 u102 102)⟩,⟨(R u113 (R u65 Z857 65) 113),(R u44 Z2248 44),Z3615,Z6148⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6518,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1343,(R u113 Z2633 113),Z4716⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z6982,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,(R u127 (R u79 Z1589 79) 127),(R u127 Z3056 127),(R (R Z5546 u36 36) u90 90)⟩,⟨⟨(R u78 Z710 78),Z7430,(R u78 Z710 78),(R u78 Z710 78)⟩,(R u104 Z2009 104),(R u127 Z3293 127),Z5994⟩,⟨(R u88 (R u84 Z1013 84) 88),(R u42 Z2349 42),Z3686,(R Z6192 u82 82)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6588,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1397,(R u118 (R u113 Z2733 113) 118),Z4989⟩,⟨⟨(R u65 Z441 65),Z7070,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u113 (R u65 Z1705 65) 113),Z3119,(R (R Z5581 u90 90) u120 120)⟩,⟨⟨(R u79 Z744 79),Z7629,(R u79 Z744 79),(R u79 Z744 79)⟩,(R Z2133 u106 106),Z3392,Z6054⟩,⟨(R u22 Z1093 22),(R u63 (R u15 Z2421 15) 63),Z3830,Z6254⟩⟩,⟨⟨⟨(R u1 Z200 1),Z6700,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u84 Z1438 84),(R Z2855 u120 120),(R Z5044 u120 120)⟩,⟨⟨(R u79 Z550 79),Z7169,(R u79 Z550 79),(R u79 Z550 79)⟩,Z1812,(R u118 Z3211 118),(R Z5713 u36 36)⟩,⟨⟨(R u15 Z768 15),Z7696,(R u15 Z768 15),(R u15 Z768 15)⟩,(R u44 (R u42 Z2151 42) 44),Z3528,Z6106⟩,⟨Z1235,(R u113 Z2528 113),Z4100,Z6326⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6470,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1298,(R u113 Z2570 113),Z4540⟩,⟨⟨(R u15 Z320 15),Z6934,(R u15 Z320 15),(R u15 Z320 15)⟩,(R u22 Z1505 22),Z2992,(R Z5519 u90 90)⟩,⟨⟨(R u79 (R u78 Z645 78) 79),(R Z7248 u82 82),(R u79 (R u78 Z645 78) 79),(R u79 (R u78 Z645 78) 79)⟩,(R Z1918 u102 102),(R u127 Z3256 127),Z5958⟩,⟨(R Z941 u20 20),(R u44 (R u42 Z2255 42) 44),Z3619,Z6160⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6534,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1376,Z2645,(R Z4957 u102 102)⟩,⟨⟨(R u88 Z391 88),Z6988,(R u88 Z391 88),(R u88 Z391 88)⟩,(R Z1628 u24 24),(R u44 Z3085 44),(R (R Z5553 u90 90) u102 102)⟩,⟨⟨(R u78 Z717 78),Z7449,(R u78 Z717 78),(R u78 Z717 78)⟩,(R u104 Z2065 104),(R u127 Z3300 127),Z6016⟩,⟨Z1023,(R u42 Z2359 42),Z3761,(R Z6200 u82 82)⟩⟩,⟨⟨⟨Z141,Z6608,Z141,Z141⟩,Z1404,(R (R u118 (R Z2800 u102 102) 118) u120 120),Z5006⟩,⟨⟨(R u65 Z450 65),Z7106,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1760 u102 102) u106 106),(R Z3123 u108 108),(R Z5598 u36 36)⟩,⟨⟨(R u79 Z748 79),Z7646,(R u79 Z748 79),(R u79 Z748 79)⟩,(R u44 (R u42 Z2138 42) 44),Z3418,Z6064⟩,⟨(R Z1153 u24 24),(R u127 (R u79 Z2447 79) 127),Z3861,Z6270⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z6714 u82 82),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1447,Z2912,(R Z5420 u90 90)⟩,⟨⟨(R u79 Z557 79),(R Z7192 u82 82),(R u79 Z557 79),(R u79 Z557 79)⟩,Z1817,(R u118 Z3218 118),Z5739⟩,⟨⟨(R u79 (R u78 Z788 78) 79),Z7711,(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,(R u42 Z2156 42),Z3553,Z6118⟩,⟨Z1260,(R u113 Z2532 113),Z4356,Z6402⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z6412,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z1286 u90 90),(R u113 Z2537 113),(R Z4420 u90 90)⟩,⟨⟨Z244,(R Z6884 u82 82),Z244,Z244⟩,Z1479,(R u113 Z2946 113),(R Z5427 u90 90)⟩,⟨⟨(R u44 Z581 44),(R Z7223 u82 82),(R u44 Z581 44),(R u44 Z581 44)⟩,(R u104 Z1851 104),Z3226,(R Z5792 u102 102)⟩,⟨⟨(R u79 Z794 79),Z7755,(R u79 Z794 79),(R u79 Z794 79)⟩,(R Z2236 u108 108),Z3579,Z6128⟩⟩,⟨⟨⟨(R u1 Z36 1),Z6492,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1303,(R u49 Z2597 49),(R Z4608 u102 102)⟩,⟨⟨(R u79 Z340 79),Z6970,(R u79 Z340 79),(R u79 Z340 79)⟩,(R u78 Z1536 78),(R (R Z3016 u90 90) u106 106),(R Z5537 u90 90)⟩,⟨⟨(R u79 Z660 79),(R Z7268 u82 82),(R u79 Z660 79),(R u79 Z660 79)⟩,Z1929,(R u63 Z3266 63),Z5970⟩,⟨Z969,Z2326,Z3641,(R Z6174 u82 82)⟩⟩,⟨⟨⟨Z88,Z6556,Z88,Z88⟩,Z1388,(R u84 Z2693 84),(R Z4973 u90 90)⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z7026,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,(R u49 (R u1 Z1669 1) 49),Z3101,(R Z5561 u90 90)⟩,⟨⟨(R u78 Z722 78),Z7580,(R u78 Z722 78),(R u78 Z722 78)⟩,(R (R u104 (R Z2080 u102 102) 104) u120 120),Z3322,Z6032⟩,⟨(R Z1071 u86 86),(R u78 Z2378 78),Z3774,(R Z6222 u82 82)⟩⟩,⟨⟨⟨(R u84 Z175 84),Z6662,(R u84 Z175 84),(R u84 Z175 84)⟩,(R Z1418 u20 20),(R (R u118 (R (R Z2805 u86 86) u102 102) 118) u120 120),(R Z5019 u36 36)⟩,⟨⟨(R u78 Z496 78),Z7127,(R u78 Z496 78),(R u78 Z496 78)⟩,(R Z1788 u36 36),(R u127 Z3153 127),(R Z5621 u102 102)⟩,⟨⟨(R u79 Z753 79),Z7674,(R u79 Z753 79),(R u79 Z753 79)⟩,(R u42 Z2144 42),Z3496,Z6086⟩,⟨(R u88 Z1162 88),(R u49 Z2514 49),Z3875,Z6290⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6428,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1291,(R u49 Z2544 49),Z4500⟩,⟨⟨(R u78 Z284 78),(R Z6906 u82 82),(R u78 Z284 78),(R u78 Z284 78)⟩,Z1494,(R u113 Z2955 113),(R Z5477 u102 102)⟩,⟨⟨Z612,(R Z7234 u82 82),Z612,Z612⟩,(R u104 Z1863 104),(R u127 Z3248 127),(R Z5810 u102 102)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z7839,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,(R u44 (R u42 Z2243 42) 44),Z3598,Z6136⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6500,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1307,(R u113 Z2622 113),Z4696⟩,⟨⟨(R u79 Z346 79),Z6978,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u63 (R u15 Z1569 15) 63),(R u127 Z3049 127),(R (R (R Z5542 u36 36) u90 90) u102 102)⟩,⟨⟨(R u78 Z705 78),Z7422,(R u78 Z705 78),(R u78 Z705 78)⟩,(R (R Z1948 u40 40) u54 54),(R u63 Z3273 63),Z5988⟩,⟨(R u84 Z1004 84),Z2345,Z3672,(R Z6186 u82 82)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6568,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1393,(R u118 (R u113 Z2727 113) 118),Z4980⟩,⟨⟨(R u65 Z434 65),(R Z7043 u82 82),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u113 (R u65 Z1695 65) 113),Z3112,(R Z5577 u90 90)⟩,⟨⟨(R u15 Z732 15),Z7604,(R u15 Z732 15),(R u15 Z732 15)⟩,(R u42 Z2084 42),Z3352,Z6040⟩,⟨(R u22 Z1081 22),(R u63 (R u15 Z2411 15) 63),Z3823,Z6246⟩⟩,⟨⟨⟨(R u84 Z186 84),Z6690,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u84 Z1429 84),(R u63 Z2826 63),Z5030⟩,⟨⟨(R u79 Z543 79),Z7144,(R u79 Z543 79),(R u79 Z543 79)⟩,Z1798,(R Z3201 u54 54),(R Z5674 u102 102)⟩,⟨⟨(R u15 Z765 15),Z7689,(R u15 Z765 15),(R u15 Z765 15)⟩,(R u44 (R u42 Z2148 42) 44),Z3517,Z6100⟩,⟨(R u88 Z1216 88),(R u113 Z2525 113),Z4036,Z6306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6448,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1295,(R u49 Z2551 49),Z4524⟩,⟨⟨(R u15 Z305 15),(R Z6913 u82 82),(R u15 Z305 15),(R u15 Z305 15)⟩,Z1501,(R u42 Z2977 42),(R (R Z5512 u90 90) u102 102)⟩,⟨⟨(R Z616 u108 108),(R Z7240 u82 82),(R Z616 u108 108),(R Z616 u108 108)⟩,Z1874,(R u127 Z3252 127),(R Z5857 u120 120)⟩,⟨(R Z888 u20 20),(R u44 Z2249 44),Z3616,Z6154⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6520,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1364,(R u113 Z2634 113),Z4720⟩,⟨⟨(R u88 Z382 88),Z6983,(R u88 Z382 88),(R u88 Z382 88)⟩,(R u127 (R u79 Z1595 79) 127),(R u127 Z3063 127),(R (R Z5547 u36 36) u90 90)⟩,⟨⟨(R u78 Z714 78),Z7431,(R u78 Z714 78),(R u78 Z714 78)⟩,Z2029,(R u127 Z3294 127),Z5998⟩,⟨(R u88 (R u84 Z1014 84) 88),Z2350,Z3735,(R Z6194 u82 82)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6590,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1398,(R u113 Z2739 113),(R Z4993 u102 102)⟩,⟨⟨(R u65 Z446 65),Z7081,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1712,(R Z3120 u108 108),(R Z5582 u90 90)⟩,⟨⟨(R u79 Z745 79),Z7631,(R u79 Z745 79),(R u79 Z745 79)⟩,(R Z2134 u106 106),Z3397,Z6058⟩,⟨(R (R (R u22 Z1100 22) u24 24) u54 54),(R u127 (R u79 Z2437 79) 127),Z3831,Z6256⟩⟩,⟨⟨⟨(R u1 Z201 1),Z6706,(R u1 Z201 1),(R u1 Z201 1)⟩,Z1439,(R (R (R Z2882 u24 24) u40 40) u54 54),Z5045⟩,⟨⟨(R u79 Z551 79),Z7171,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1813,(R u118 Z3212 118),(R Z5715 u36 36)⟩,⟨⟨(R u79 (R u78 Z785 78) 79),Z7697,(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,(R u44 (R u42 Z2152 42) 44),Z3536,Z6108⟩,⟨Z1236,(R u113 Z2529 113),Z4108,Z6336⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z6478,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1299,(R u118 (R u113 Z2572 113) 118),(R Z4544 u120 120)⟩,⟨⟨(R u79 Z328 79),Z6936,(R u79 Z328 79),(R u79 Z328 79)⟩,(R u22 Z1511 22),Z3002,(R (R Z5522 u36 36) u90 90)⟩,⟨⟨(R u79 (R u78 Z646 78) 79),(R Z7249 u82 82),(R u79 (R u78 Z646 78) 79),(R u79 (R u78 Z646 78) 79)⟩,(R Z1919 u102 102),(R u127 Z3257 127),Z5960⟩,⟨(R u84 Z948 84),(R u44 (R u42 Z2258 42) 44),Z3620,Z6166⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6536,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1377,Z2647,(R Z4966 u90 90)⟩,⟨⟨(R u104 Z392 104),Z6991,(R u104 Z392 104),(R u104 Z392 104)⟩,(R Z1630 u24 24),Z3086,(R (R Z5554 u90 90) u102 102)⟩,⟨⟨(R u78 Z718 78),Z7475,(R u78 Z718 78),(R u78 Z718 78)⟩,(R u104 Z2074 104),Z3317,Z6018⟩,⟨(R u22 Z1025 22),(R u42 Z2360 42),Z3762,(R Z6210 u82 82)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z6614,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,Z1406,(R (R u118 (R Z2801 u86 86) 118) u120 120),Z5008⟩,⟨⟨(R u65 Z452 65),Z7107,(R u65 Z452 65),(R u65 Z452 65)⟩,(R Z1761 u102 102),(R u63 Z3128 63),(R Z5599 u102 102)⟩,⟨⟨(R u79 Z749 79),Z7648,(R u79 Z749 79),(R u79 Z749 79)⟩,(R u44 (R u42 Z2139 42) 44),Z3488,Z6068⟩,⟨(R u88 Z1156 88),Z2454,Z3866,Z6272⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z6731 u82 82),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1452,(R u49 Z2920 49),(R (R Z5421 u36 36) u90 90)⟩,⟨⟨Z562,(R Z7198 u82 82),Z562,Z562⟩,(R u104 Z1845 104),(R u118 Z3220 118),Z5748⟩,⟨⟨(R u79 Z789 79),Z7719,(R u79 Z789 79),(R u79 Z789 79)⟩,Z2189,Z3555,Z6120⟩,⟨Z1274,(R u113 Z2533 113),(R Z4400 u90 90),Z6404⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14632 ok14632)
