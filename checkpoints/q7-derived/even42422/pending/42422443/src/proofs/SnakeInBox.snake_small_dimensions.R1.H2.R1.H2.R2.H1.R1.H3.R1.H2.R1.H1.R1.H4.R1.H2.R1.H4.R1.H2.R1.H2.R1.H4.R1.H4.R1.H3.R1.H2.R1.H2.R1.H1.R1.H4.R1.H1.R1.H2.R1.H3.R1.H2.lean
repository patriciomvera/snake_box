import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s27125 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473761) (lf 57349) (lf 57349)) (node (lf 1368227) (lf 117658213859356) (lf 1368227) (lf 1368227)) (node (lf 120960239354052) (lf 990866691188293640) (lf 120960239354052) (lf 120960239354052)) (node (lf 7449731119) (lf 945870283775557712) (lf 7449731119) (lf 7449731119))) (node (node (lf 9731907719) (lf 864780749122306076) (lf 9731907719) (lf 9731907719)) (node (lf 7449468971) (lf 8855256906177794457646) (lf 7449468971) (lf 7449468971)) (node (lf 51132995624981) (lf 909817291058266148) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577650871) (lf 738671709728833556) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161191059) (lf 981891934036115520) (lf 14161191059) (lf 14161191059)) (node (lf 4362543159) (lf 9298167921729048674362) (lf 4362543159) (lf 4362543159)) (node (lf 121510733439179) (lf 1004413778987139114) (lf 121510733439179) (lf 121510733439179)) (node (lf 8658067577) (lf 909817291930681380) (lf 8658067577) (lf 8658067577))) (node (node (lf 12550627467) (lf 7084333429808762830864) (lf 12550627467) (lf 12550627467)) (node (lf 532543) (lf 8043744299713359953998) (lf 532543) (lf 532543)) (node (lf 942181) (lf 891816086688284732) (lf 942181) (lf 942181)) (node (lf 3424565) (lf 7969876248729490063420) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1335431) (lf 3244397) (lf 1335431) (lf 1335431)) (node (lf 15503515783) (lf 9298122869240100470812) (lf 15503515783) (lf 15503515783)) (node (lf 131405532684431) (lf 1004396185324437524) (lf 131405532684431) (lf 131405532684431)) (node (lf 8657969261) (lf 990907373118521426) (lf 8657969261) (lf 8657969261))) (node (node (lf 1187979) (lf 819749701120606252) (lf 1187979) (lf 1187979)) (node (lf 7583686673) (lf 123156980039726) (lf 7583686673) (lf 7583686673)) (node (lf 121510599237781) (lf 122606553202724) (lf 121510599237781) (lf 121510599237781)) (node (lf 8389615675) (lf 7305757411287486660628) (lf 8389615675) (lf 8389615675))) (node (node (lf 14295408773) (lf 16644595832) (lf 14295408773) (lf 14295408773)) (node (lf 32439015923739) (lf 8043735284817523802176) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332555767837) (lf 1004406082942500914) (lf 53332555767837) (lf 53332555767837)) (node (lf 17249018049) (lf 7674728331454972461094) (lf 17249018049) (lf 17249018049))) (node (node (lf 12684861589) (lf 105562780467216) (lf 12684861589) (lf 12684861589)) (node (lf 565315) (lf 8265123247394833252438) (lf 565315) (lf 565315)) (node (lf 1925283) (lf 1004411581708681284) (lf 1925283) (lf 1925283)) (node (lf 3547567) (lf 103361341620284) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000343173) (lf 3416479) (lf 10000343173) (lf 10000343173)) (node (lf 90068884532267570048622626) (lf 7822257251347178405932) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 132505178595473) (lf 1004413777510744084) (lf 132505178595473) (lf 132505178595473)) (node (lf 1990867) (lf 122610311299164) (lf 1990867) (lf 1990867))) (node (node (lf 3154255887) (lf 1080971124630487086) (lf 3154255887) (lf 3154255887)) (node (lf 1089973376418857106) (lf 116560447045686) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 135804116164807) (lf 882796792805621798) (lf 135804116164807) (lf 135804116164807)) (node (lf 14020102025499227553852) (lf 6936723459416915230756) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 12416376981) (lf 1008923975214694486) (lf 12416376981) (lf 12416376981)) (node (lf 35738222026797) (lf 116562057658446) (lf 35738222026797) (lf 35738222026797)) (node (lf 139103322218653) (lf 1004423675128807474) (lf 139103322218653) (lf 139103322218653)) (node (lf 3375377) (lf 7305739413381651562546) (lf 3375377) (lf 3375377))) (node (node (lf 1564833) (lf 138548129792016) (lf 1564833) (lf 1564833)) (node (lf 12027736550504854511682) (lf 860268901815189512) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7047274567) (lf 107764958199876) (lf 7047274567) (lf 7047274567)) (node (lf 3260747) (lf 8117540281008563880010) (lf 3260747) (lf 3260747)))) (node (node (node (lf 9597689991) (lf 10939924496) (lf 9597689991) (lf 9597689991)) (node (lf 3020251173) (lf 8043735273822407524396) (lf 3020251173) (lf 3020251173)) (node (lf 120410953392339) (lf 1004393987374891044) (lf 120410953392339) (lf 120410953392339)) (node (lf 138555110080724) (lf 6936804508817045258248) (lf 138555110080724) (lf 138555110080724))) (node (node (lf 5435957257) (lf 13087752250) (lf 5435957257) (lf 5435957257)) (node (lf 30239992635415) (lf 8265006138411358617658) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564384981) (lf 105014501376038) (lf 14564384981) (lf 14564384981)) (node (lf 2105591) (lf 7231970443788607258660) (lf 2105591) (lf 2105591))) (node (node (lf 972878685320429716) (lf 1117024662070427760) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 68723570745373) (lf 136353804124246) (lf 68723570745373) (lf 68723570745373)) (node (lf 106390194929471084095537232) (lf 1004417078461595704) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3195173) (lf 7969840217733447778360) (lf 3195173) (lf 3195173))) (node (node (lf 6509830161) (lf 7822203199355556839452) (lf 6509830161) (lf 6509830161)) (node (lf 12175328513094792527882) (lf 846751503112175624) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7181262891) (lf 122608834936902) (lf 7181262891) (lf 7181262891)) (lf 3342675)))) (node (node (node (node (lf 548869) (lf 3162467) (lf 548869) (lf 548869)) (node (lf 10773348923200854310916) (lf 136349911810076) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 61028197556295) (lf 122604674154504) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194287) (lf 972891875097378896) (lf 16175194287) (lf 16175194287))) (node (node (lf 1187977) (lf 927848736091652124) (lf 1187977) (lf 1187977)) (node (lf 131403384971431) (lf 8043618181331607306286) (lf 131403384971431) (lf 131403384971431)) (node (lf 48933972254741) (lf 1004417077119418404) (lf 48933972254741) (lf 48933972254741)) (node (lf 66527500640313) (lf 6789167512429386874900) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14161240211) (lf 1116998271643877440) (lf 14161240211) (lf 14161240211)) (node (lf 12953526455) (lf 117660629778496) (lf 12953526455) (lf 12953526455)) (node (lf 8191345281055680184474) (lf 990896932791222314) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8658034801) (lf 7969939285930133831716) (lf 8658034801) (lf 8658034801))) (node (node (lf 51129237069845) (lf 7084369458605781860368) (lf 51129237069845) (lf 51129237069845)) (node (lf 1581247) (lf 8043744303011894837332) (lf 1581247) (lf 1581247)) (node (lf 106994141370981130044981282) (lf 1004417078730031164) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3506487) (lf 7969885255928744820796) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1597579) (lf 3482023) (lf 1597579) (lf 1597579)) (node (lf 11208532105) (lf 9298167905236374257692) (lf 11208532105) (lf 11208532105)) (node (lf 8781650092566125265038) (lf 860288693830090772) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 17181843694) (lf 115455969452114) (lf 17181843694) (lf 17181843694))) (node (node (lf 10537279621) (lf 878307491996762156) (lf 10537279621) (lf 10537279621)) (node (lf 7583834129) (lf 8855364992568851546158) (lf 7583834129) (lf 7583834129)) (node (lf 14832803989) (lf 860280998456541222) (lf 14832803989) (lf 14832803989)) (node (lf 16980599019) (lf 7969840197942238478356) (lf 16980599019) (lf 16980599019))) (node (node (lf 3691175943) (lf 981897979403911246) (lf 3691175943) (lf 3691175943)) (node (lf 94905178124558541550665754) (lf 8043744292016778559552) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101305051) (lf 891817741525762098) (lf 15101305051) (lf 15101305051)) (node (lf 3162371) (lf 7969840210036866383914) (lf 3162371) (lf 3162371))) (node (node (lf 8117414157133615939732) (lf 8043645186436697161744) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1614019) (lf 8855446079352376918102) (lf 1614019) (lf 1614019)) (node (lf 1876069) (lf 936856487451033668) (lf 1876069) (lf 1876069)) (node (lf 3260741) (lf 7748569367438147846212) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1351813) (lf 3383707) (lf 1351813) (lf 1351813)) (node (lf 96218878664843) (lf 8265006130714777223212) (lf 96218878664843) (lf 96218878664843)) (node (lf 132506252353681) (lf 1004418175557320724) (lf 132506252353681) (lf 132506252353681)) (node (lf 16846315731) (lf 7248609375) (lf 16846315731) (lf 16846315731))) (node (node (lf 5301985295) (lf 13087719478) (lf 5301985295) (lf 5301985295)) (node (lf 3825623061) (lf 138550679928886) (lf 3825623061) (lf 3825623061)) (node (lf 9076798002144061472918) (lf 909818390569893926) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980598973) (lf 7231889378995314442276) (lf 16980598973) (lf 16980598973))) (node (node (lf 14564139159) (lf 1135024764781297750) (lf 14564139159) (lf 14564139159)) (node (lf 4094124061) (lf 131955220676686) (lf 4094124061) (lf 4094124061)) (node (lf 9298167940976811344028) (lf 105015306715186) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 3227925) (lf 7674728338052042227762) (lf 3227925) (lf 3227925))) (node (node (lf 1564827) (lf 8265096187314162008080) (lf 1564827) (lf 1564827)) (node (lf 98531217821735768159698950) (lf 738665112055087112) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911015) (lf 909835982755938374) (lf 16040911015) (lf 16040911015)) (lf 3457359))) (node (node (node (lf 11208351879) (lf 963859940119330832) (lf 11208351879) (lf 11208351879)) (node (lf 59927477723179) (lf 9298113870836938735660) (lf 59927477723179) (lf 59927477723179)) (node (lf 120410953375891) (lf 1004400584444756004) (lf 120410953375891) (lf 120410953375891)) (node (lf 2023543) (lf 7674728314962298044424) (lf 2023543) (lf 2023543))) (node (node (lf 14026940559) (lf 981886984287633466) (lf 14026940559) (lf 14026940559)) (node (lf 93696104730989123407757334) (lf 116560715481146) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 136904298930389) (lf 91266713640998) (lf 136904298930389) (lf 136904298930389)) (node (lf 2056439) (lf 7969840206738331500580) (lf 2056439) (lf 2056439))) (node (node (lf 1269787) (lf 6420169578360718196752) (lf 1269787) (lf 1269787)) (node (lf 103916399599773) (lf 136354072559706) (lf 103916399599773) (lf 103916399599773)) (node (lf 106390194929471083827036192) (lf 972878680957845560) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3162407) (lf 7969876246530466807864) (lf 3162407) (lf 3162407))) (node (node (lf 15100813469) (lf 7822239228152575868956) (lf 15100813469) (lf 15100813469)) (node (lf 15772278987) (lf 1004410478170505224) (lf 15772278987) (lf 15772278987)) (node (lf 16846250155) (lf 945866978798223434) (lf 16846250155) (lf 16846250155)) (lf 3490135)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178857) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 8855364982673246896156) (lf 1368103) (lf 1368103)) (node (lf 100949364644899552838074382) (lf 860277698713649172) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040911023) (lf 114362027933776) (lf 16040911023) (lf 16040911023))) (node (node (lf 1269899) (lf 981874339434151964) (lf 1269899) (lf 1269899)) (node (lf 1071961176664260750) (lf 7600923345159537033262) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 119311307530389) (lf 972882533879054372) (lf 119311307530389) (lf 119311307530389)) (node (lf 16712130777) (lf 7305739396888977145876) (lf 16712130777) (lf 16712130777))) (node (node (lf 1946329107) (lf 14228676692) (lf 1946329107) (lf 1946329107)) (node (lf 16711622839) (lf 136352327729216) (lf 16711622839) (lf 16711622839)) (node (lf 1810525) (lf 105014769844266) (lf 1810525) (lf 1810525)) (node (lf 8657969217) (lf 972867686713983012) (lf 8657969217) (lf 8657969217))) (node (node (lf 10478164982626875818004) (lf 8855256889685120040976) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1581121) (lf 8265123246295321624660) (lf 1581121) (lf 1581121)) (node (lf 1876163) (lf 1004421476776607804) (lf 1876163) (lf 1876163)) (node (lf 3440955) (lf 7969930291925018607676) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1089541) (lf 3424633) (lf 1089541) (lf 1089541)) (node (lf 12349391012) (lf 7084333445201925619756) (lf 12349391012) (lf 12349391012)) (node (lf 53331750412305) (lf 846758100181942292) (lf 53331750412305) (lf 53331750412305)) (node (lf 17181843664) (lf 1004423677678944344) (lf 17181843664) (lf 17181843664))) (node (node (lf 1286289) (lf 1008900885470511148) (lf 1286289) (lf 1286289)) (node (lf 3959873587) (lf 9298239972726016966702) (lf 3959873587) (lf 3959873587)) (node (lf 48934106587207) (lf 801731999512805414) (lf 48934106587207) (lf 48934106587207)) (node (lf 16846315707) (lf 7674728321559367811092) (lf 16846315707) (lf 16846315707))) (node (node (lf 1499287) (lf 963886879429279828) (lf 1499287) (lf 1499287)) (node (lf 103916399583387) (lf 8855419045659984740416) (lf 103916399583387) (lf 103916399583387)) (node (lf 121510733455517) (lf 936853737799548978) (lf 121510733455517) (lf 121510733455517)) (node (lf 3285391) (lf 882798992701292586) (lf 3285391) (lf 3285391))) (node (node (lf 221207) (lf 9298023783451228373008) (lf 221207) (lf 221207)) (node (lf 1613893) (lf 8855446081551400173658) (lf 1613893) (lf 1613893)) (node (lf 7315693637) (lf 1004418178778546244) (lf 7315693637) (lf 7315693637)) (node (lf 3211591) (lf 936856481880997956) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221798021) (lf 734172510832263184) (lf 13221798021) (lf 13221798021)) (node (lf 102816082649227) (lf 116559775957036) (lf 102816082649227) (lf 102816082649227)) (node (lf 63227757764691) (lf 990873288258060308) (lf 63227757764691) (lf 63227757764691)) (node (lf 16712098005) (lf 6272631650169745866760) (lf 16712098005) (lf 16712098005))) (node (node (lf 13892722831) (lf 1080963977066709046) (lf 13892722831) (lf 13892722831)) (node (lf 4094107685) (lf 8265105215404137693238) (lf 4094107685) (lf 4094107685)) (node (lf 66526426882133) (lf 1004417077253636134) (lf 66526426882133) (lf 66526426882133)) (node (lf 1153060609606779068) (lf 765702103586127908) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 12416360585) (lf 1117012567442522202) (lf 12416360585) (lf 12416360585)) (node (lf 4362575917) (lf 119860995244116) (lf 4362575917) (lf 4362575917)) (node (lf 778327) (lf 882810542673657912) (lf 778327) (lf 778327)) (node (lf 3391773) (lf 7969930286427460468786) (lf 3391773) (lf 3391773))) (node (node (lf 1826967) (lf 9150548910053085855760) (lf 1826967) (lf 1826967)) (node (lf 963883583311200390) (lf 1004393985495842824) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1108016365720617126) (lf 1004417079401119814) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3244369))) (node (node (node (lf 13356032135) (lf 1080971122617221136) (lf 13356032135) (lf 13356032135)) (node (lf 59927477723173) (lf 8265123224305089069100) (lf 59927477723173) (lf 59927477723173)) (node (lf 8929188018558074372242) (lf 1004406082002976804) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16712130803) (lf 909801898767892488) (lf 16712130803) (lf 16712130803))) (node (node (lf 936836693155233928) (lf 1135009371618508858) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 100617327796375) (lf 138550948364346) (lf 100617327796375) (lf 100617327796375)) (node (lf 1117015867454570708) (lf 1004403883382341674) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 2023663) (lf 7305793448880598712356) (lf 2023663) (lf 2023663))) (node (node (lf 3959644179) (lf 9297861653864642740240) (lf 3959644179) (lf 3959644179)) (node (lf 139101174472877) (lf 138553498501216) (lf 139101174472877) (lf 139101174472877)) (node (lf 141302345441489) (lf 105015709335608) (lf 141302345441489) (lf 141302345441489)) (node (lf 3162411) (lf 7748569360841078079544) (lf 3162411) (lf 3162411))) (node (node (lf 12953329809) (lf 7822257242551085383708) (lf 12953329809) (lf 12953329809)) (node (lf 14832771275) (lf 909832137216704520) (lf 14832771275) (lf 14832771275)) (node (lf 13429788193594314408036) (lf 990902975072010314) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3359067)))) (node (node (node (node (lf 1335429) (lf 3309929) (lf 1335429) (lf 1335429)) (node (lf 11745419399) (lf 9150539909450900865052) (lf 11745419399) (lf 11745419399)) (node (lf 131405666967695) (lf 747678908379611156) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129856946281) (lf 114356457824336) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11476885643) (lf 1080971123422527516) (lf 11476885643) (lf 11476885643)) (node (lf 3154485265) (lf 9298023799943902789678) (lf 3154485265) (lf 3154485265)) (node (lf 117112149942421) (lf 990882084351082532) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056315) (lf 8117396136133673811988) (lf 2056315) (lf 2056315))) (node (node (lf 10537312403) (lf 14631329882) (lf 10537312403) (lf 10537312403)) (node (lf 16711688377) (lf 8043708263219759530048) (lf 16711688377) (lf 16711688377)) (node (lf 68725718605909) (lf 828760194346844210) (lf 68725718605909) (lf 68725718605909)) (node (lf 17249050849) (lf 7674647266661679644710) (lf 17249050849) (lf 17249050849))) (node (node (lf 10537361557) (lf 7822257235954015617040) (lf 10537361557) (lf 10537361557)) (node (lf 1153027620231151800) (lf 9150593983432754987092) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892547) (lf 103361341546556) (lf 1892547) (lf 1892547)) (node (lf 3408193) (lf 945859283089244220) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2483200005) (lf 3187075) (lf 2483200005) (lf 2483200005)) (node (lf 12349374600) (lf 7084369473998944649260) (lf 12349374600) (lf 12349374600)) (node (lf 1513271052884099088) (lf 1004410478975811604) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 7718199347) (lf 118760074477656) (lf 7718199347) (lf 7718199347))) (node (node (lf 1417349) (lf 1116999921515298860) (lf 1417349) (lf 1417349)) (node (lf 133603213598867) (lf 7822284278442500816950) (lf 133603213598867) (lf 133603213598867)) (node (lf 103367511432038939215151126) (lf 860290894061338662) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2072701) (lf 7969930269934786052116) (lf 2072701) (lf 2072701))) (node (node (lf 12282159239) (lf 1080980469741125716) (lf 12282159239) (lf 12282159239)) (node (lf 9224227824150619963546) (lf 9150593972437638709312) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15101305045) (lf 972882534818578482) (lf 15101305045) (lf 15101305045)) (node (lf 3211529) (lf 936842188229836842) (lf 3211529) (lf 3211529))) (node (node (lf 86441664369572614215221262) (lf 119856431841296) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 11953940565910645915652) (lf 105013293342740) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1876133) (lf 1004423676336767044) (lf 1876133) (lf 1876133)) (node (lf 3342663) (lf 909835983359918150) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2617319431) (lf 819744752043212816) (lf 2617319431) (lf 2617319431)) (node (lf 8633859947400709554314) (lf 131952938975276) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 102157552558725185994768402) (lf 105013293449236) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16711983317) (lf 738665112927502344) (lf 16711983317) (lf 16711983317))) (node (node (lf 13892706439) (lf 1135014320695902262) (lf 13892706439) (lf 13892706439)) (node (lf 1387141674337452068) (lf 105565599039546) (lf 1387141674337452068) (lf 1387141674337452068)) (node (lf 1549304248486510676) (lf 972868785353195558) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 1007711) (lf 7674674287159932289060) (lf 1007711) (lf 1007711))) (node (node (lf 14564139169) (lf 1080987068958376032) (lf 14564139169) (lf 14564139169)) (node (lf 68723839311901) (lf 138552693194836) (lf 68723839311901) (lf 68723839311901)) (node (lf 1827031) (lf 1004411580903374904) (lf 1827031) (lf 1827031)) (node (lf 3359007) (lf 8117540267814424346674) (lf 3359007) (lf 3359007))) (node (node (lf 2214830097) (lf 9298239956233342550032) (lf 2214830097) (lf 2214830097)) (node (lf 1663051) (lf 801715506838388744) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 1004423676470984774) (lf 1925227) (lf 1925227)) (lf 3195219))) (node (node (node (lf 1188959098322862084) (lf 819744752848519196) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12684992677) (lf 9298167914032467279916) (lf 12684992677) (lf 12684992677)) (node (lf 51133264076883) (lf 891817740586237988) (lf 51133264076883) (lf 51133264076883)) (node (lf 16577880279) (lf 6936714443421567451156) (lf 16577880279) (lf 16577880279))) (node (node (lf 5570453523) (lf 12885450816) (lf 5570453523) (lf 5570453523)) (node (lf 9076653869361651925142) (lf 8043744288718243676218) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 67626206978123) (lf 1004410480452206634) (lf 67626206978123) (lf 67626206978123)) (node (lf 1958079) (lf 882795694166409252) (lf 1958079) (lf 1958079))) (node (node (lf 12550643867) (lf 7822194185559232315408) (lf 12550643867) (lf 12550643867)) (node (lf 1135012671898730668) (lf 7896161339924160348238) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 9445746397716005126304) (lf 122607895412792) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3359023) (lf 972878681561825336) (lf 3359023) (lf 3359023))) (node (node (lf 319523) (lf 7822284264148849655836) (lf 319523) (lf 319523)) (node (lf 14832771269) (lf 1004418174752014344) (lf 14832771269) (lf 14832771269)) (node (lf 13429788191944845590572) (lf 122609103339594) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3318163))))) (node (node (node (node (node (lf 90117) (lf 3490145) (lf 90117) (lf 90117)) (node (lf 1400995) (lf 119857237147676) (lf 1400995) (lf 1400995)) (node (lf 1695823) (lf 1004423672310235144) (lf 1695823) (lf 1695823)) (node (lf 16175194347) (lf 945870277333106768) (lf 16175194347) (lf 16175194347))) (node (node (lf 1122439) (lf 878307490923020316) (lf 1122439) (lf 1122439)) (node (lf 3154436111) (lf 9150404811357684154414) (lf 3154436111) (lf 3154436111)) (node (lf 46734814781461) (lf 1004413778584485924) (lf 46734814781461) (lf 46734814781461)) (node (lf 9150697582724241866934) (lf 738671709997269012) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12013723795) (lf 1008911880586788928) (lf 12013723795) (lf 12013723795)) (node (lf 8120639543) (lf 9298239979323086733370) (lf 8120639543) (lf 8120639543)) (node (lf 138003542139091) (lf 936842187357421610) (lf 138003542139091) (lf 138003542139091)) (node (lf 8658067569) (lf 7969930278730879074340) (lf 8658067569) (lf 8658067569))) (node (node (lf 14698111115) (lf 95667175669776) (lf 14698111115) (lf 14698111115)) (node (lf 516155) (lf 8265105228598277226574) (lf 516155) (lf 516155)) (node (lf 876647) (lf 1004411581171810364) (lf 876647) (lf 876647)) (node (lf 3359031) (lf 8117450201319434911804) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597575) (lf 3309933) (lf 1597575) (lf 1597575)) (node (lf 100617059360903) (lf 8265123215508996046876) (lf 100617059360903) (lf 100617059360903)) (node (lf 8781650092566125297862) (lf 860285395295158292) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7584194641) (lf 1004423677276291154) (lf 7584194641) (lf 7584194641))) (node (node (lf 11611119755) (lf 837764099630121004) (lf 11611119755) (lf 11611119755)) (node (lf 4362444817) (lf 131953073193006) (lf 4362444817) (lf 4362444817)) (node (lf 14564368581) (lf 105014367191076) (lf 14564368581) (lf 14564368581)) (node (lf 8255332443) (lf 7453331363877431509012) (lf 8255332443) (lf 8255332443))) (node (node (lf 954848892909928580) (lf 16913031292) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 67623924949035) (lf 8265096213702441074752) (lf 67623924949035) (lf 67623924949035)) (node (lf 68725987057693) (lf 882810542271004722) (lf 68725987057693) (lf 68725987057693)) (node (lf 17248952545) (lf 6936777505910978658346) (lf 17248952545) (lf 17248952545))) (node (node (lf 14832345237) (lf 7600923328666862616592) (lf 14832345237) (lf 14832345237)) (node (lf 581699) (lf 8855419057754612645974) (lf 581699) (lf 581699)) (node (lf 1990851) (lf 909834889686761540) (lf 1990851) (lf 1990851)) (node (lf 3178821) (lf 7674737355146901635140) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11074084997) (lf 3506557) (lf 11074084997) (lf 11074084997)) (node (lf 90068884478223274941366282) (lf 105564659515436) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16175079633) (lf 936830092729516052) (lf 16175079633) (lf 16175079633)) (node (lf 1990835) (lf 120953527591004) (lf 1990835) (lf 1990835))) (node (node (lf 5301739535) (lf 1116999921649516590) (lf 5301739535) (lf 5301739535)) (node (lf 8929061901273685835922) (lf 123157516910646) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9076798002144061571270) (lf 1004410480183771174) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 14020102025499227422780) (lf 7231871364596804927524) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 14563860629) (lf 1008923977362178134) (lf 14563860629) (lf 14563860629)) (node (lf 35738222026781) (lf 117661569302606) (lf 35738222026781) (lf 35738222026781)) (node (lf 16980353237) (lf 105015306682418) (lf 16980353237) (lf 16980353237)) (node (lf 3457297) (lf 7674674294856513683506) (lf 3457297) (lf 3457297))) (node (node (lf 1826977) (lf 7896134284241535614992) (lf 1826977) (lf 1826977)) (node (lf 12027664488512300269574) (lf 666607518017028104) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7047274535) (lf 107759388057668) (lf 7047274535) (lf 7047274535)) (node (lf 3293515) (lf 114356457898064) (lf 3293515) (lf 3293515)))) (node (node (node (lf 10134560903) (lf 13087408144) (lf 10134560903) (lf 10134560903)) (node (lf 4094009387) (lf 8265096202707324796972) (lf 4094009387) (lf 4094009387)) (node (lf 133605092925651) (lf 860280998322323492) (lf 133605092925651) (lf 133605092925651)) (node (lf 136355684057300) (lf 7969822176946659196936) (lf 136355684057300) (lf 136355684057300))) (node (node (lf 5436088337) (lf 927843788759089210) (lf 5436088337) (lf 5436088337)) (node (lf 65424633258023) (lf 8855301948771138011194) (lf 65424633258023) (lf 65424633258023)) (node (lf 136904298930391) (lf 91266445205542) (lf 136904298930391) (lf 136904298930391)) (node (lf 2105583) (lf 7305757420083579682852) (lf 2105583) (lf 2105583))) (node (node (lf 972878684649324680) (lf 1135039058432458864) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 106115557187757) (lf 138552827412566) (lf 106115557187757) (lf 106115557187757)) (node (lf 106389051217826615441096736) (lf 945857083193573432) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3227941) (lf 846777891995222072) (lf 3227941) (lf 3227941))) (node (node (lf 6510092321) (lf 9297942725255005323292) (lf 6510092321) (lf 6510092321)) (node (lf 12175328519691862294538) (lf 1004406080123928584) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040943819) (lf 936859785985917002) (lf 16040943819) (lf 16040943819)) (lf 3424597)))) (node (node (node (node (lf 90119) (lf 3195235) (lf 90119) (lf 90119)) (node (lf 11611185285) (lf 138548935098396) (lf 11611185285) (lf 11611185285)) (node (lf 43435743043599) (lf 105012488142856) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040943823) (lf 1004421478118785104) (lf 16040943823) (lf 16040943823))) (node (node (lf 5033385995) (lf 954852741669879836) (lf 5033385995) (lf 5033385995)) (node (lf 131403384938639) (lf 8264979110216524578862) (lf 131403384938639) (lf 131403384938639)) (node (lf 51132995510293) (lf 945860936114782244) (lf 51132995510293) (lf 51132995510293)) (node (lf 13872528070710259417176) (lf 6936741465019331723284) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 14161436819) (lf 1116999922857476160) (lf 14161436819) (lf 14161436819)) (node (lf 12953526455) (lf 119859653066816) (lf 12953526455) (lf 12953526455)) (node (lf 9224371956933029675162) (lf 1004423674591936554) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8658034785) (lf 8117513238520078680100) (lf 8658034785) (lf 8658034785))) (node (node (lf 51129505521685) (lf 100065222246416) (lf 51129505521685) (lf 51129505521685)) (node (lf 1564859) (lf 8265105231896812109908) (lf 1564859) (lf 1564859)) (node (lf 1892581) (lf 1004418178241675324) (lf 1892581) (lf 1892581)) (node (lf 3522871) (lf 891816087560699964) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1335443) (lf 3424627) (lf 1335443) (lf 1335443)) (node (lf 12416508041) (lf 9298239962830412316700) (lf 12416508041) (lf 12416508041)) (node (lf 8781650092016033906830) (lf 828743701672427540) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175186128) (lf 122609640243282) (lf 16175186128) (lf 16175186128))) (node (node (lf 11611021445) (lf 11544059948) (lf 11611021445) (lf 11611021445)) (node (lf 1369155863667130412) (lf 8855419035764380090414) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 14295802005) (lf 765703202493775910) (lf 14295802005) (lf 14295802005)) (node (lf 16980599003) (lf 8117414150532183326740) (lf 16980599003) (lf 16980599003))) (node (node (lf 5838921751) (lf 1008919577168183374) (lf 5838921751) (lf 5838921751)) (node (lf 94905178124558541550600218) (lf 8265105220901695832128) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139103322218715) (lf 1004411580500721714) (lf 139103322218715) (lf 139103322218715)) (node (lf 3187075) (lf 846770195682263082) (lf 3187075) (lf 3187075))) (node (node (lf 270363) (lf 8265006115321614434320) (lf 270363) (lf 270363)) (node (lf 1630403) (lf 9150593984532266614870) (lf 1630403) (lf 1630403)) (node (lf 7315726437) (lf 936856481008582724) (lf 7315726437) (lf 7315726437)) (node (lf 3293509) (lf 7969930296323065118788) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1613957) (lf 3408255) (lf 1613957) (lf 1613957)) (node (lf 129204361732267) (lf 8855301941074556616748) (lf 129204361732267) (lf 129204361732267)) (node (lf 1080987069898670224) (lf 972882532805312532) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16846315699) (lf 14966161512) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731956875) (lf 927841589735833654) (lf 9731956875) (lf 9731956875)) (node (lf 4094058533) (lf 8043735279319965663286) (lf 4094058533) (lf 4094058533)) (node (lf 9076798001593970114710) (lf 1004413778718703654) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249050845) (lf 7305676355290286866468) (lf 17249050845) (lf 17249050845))) (node (node (lf 10805747849) (lf 1008926176385433690) (lf 10805747849) (lf 10805747849)) (node (lf 8389107771) (lf 136353267253326) (lf 8389107771) (lf 8389107771)) (node (lf 1826911) (lf 97863783407666) (lf 1826911) (lf 1826911)) (node (lf 3277077) (lf 7969876243231931924530) (lf 3277077) (lf 3277077))) (node (node (lf 1826971) (lf 9298113855443775946768) (lf 1826971) (lf 1826971)) (node (lf 127008023109831) (lf 1004392885984198664) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577781959) (lf 1004413780866187334) (lf 16577781959) (lf 16577781959)) (lf 3490127))) (node (node (node (lf 13355835527) (lf 981874338628845584) (lf 13355835527) (lf 13355835527)) (node (lf 4094009381) (lf 8265105209906579554348) (lf 4094009381) (lf 4094009381)) (node (lf 133605092909203) (lf 860288694903832612) (lf 133605092909203) (lf 133605092909203)) (node (lf 8121147479) (lf 882780300735184904) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805715081) (lf 981891933633462330) (lf 10805715081) (lf 10805715081)) (node (lf 93696104730988573316399126) (lf 123157785346106) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 15101272277) (lf 122606687453222) (lf 15101272277) (lf 15101272277)) (node (lf 2056431) (lf 8117414159328276348964) (lf 2056431) (lf 2056431))) (node (node (lf 1946378259) (lf 7084252365015470014480) (lf 1946378259) (lf 1946378259)) (node (lf 139100906021037) (lf 138553095848026) (lf 139100906021037) (lf 139100906021037)) (node (lf 123709890961617) (lf 1004421476508172344) (lf 123709890961617) (lf 123709890961617)) (node (lf 3211559) (lf 7674737348549831868472) (lf 3211559) (lf 3211559))) (node (node (lf 1319057) (lf 7896026204447548293148) (lf 1319057) (lf 1319057)) (node (lf 129207314800843) (lf 891817738707189768) (lf 129207314800843) (lf 129207314800843)) (node (lf 15772246187) (lf 1004418179181199434) (lf 15772246187) (lf 15772246187)) (lf 3178841)))) (node (node (node (node (lf 1106053) (lf 3211625) (lf 1106053) (lf 1106053)) (node (lf 10847144907794593103878) (lf 7896161312436369653788) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114912858300615) (lf 738671709124853780) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040714415) (lf 114356189388880) (lf 16040714415) (lf 16040714415))) (node (node (lf 1400971) (lf 981891931620196380) (lf 1400971) (lf 1400971)) (node (lf 1071961176664227982) (lf 7896071250339426730030) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14832804051) (lf 972867685841567780) (lf 14832804051) (lf 14832804051)) (node (lf 17249018073) (lf 7453313349478921994260) (lf 17249018073) (lf 17249018073))) (node (node (lf 1946329093) (lf 14362001443) (lf 1946329093) (lf 1946329093)) (node (lf 16711622839) (lf 138551351017536) (lf 16711622839) (lf 16711622839)) (node (lf 53332555817045) (lf 93465736896554) (lf 53332555817045) (lf 53332555817045)) (node (lf 8657838145) (lf 90167202086948) (lf 8657838145) (lf 8657838145))) (node (node (lf 85837127663781805736280084) (lf 9150404794865009737744) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4362575929) (lf 8855419056655101018196) (lf 4362575929) (lf 4362575929)) (node (lf 1876131) (lf 1004423675799896124) (lf 1876131) (lf 1876131)) (node (lf 3522875) (lf 8117504244514963456060) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1409359877) (lf 3449251) (lf 1409359877) (lf 1409359877)) (node (lf 11141415048) (lf 95669054717996) (lf 11141415048) (lf 11141415048)) (node (lf 62127843434513) (lf 1004406080929234964) (lf 62127843434513) (lf 62127843434513)) (node (lf 1990771) (lf 118760074444888) (lf 1990771) (lf 1990771))) (node (node (lf 1417361) (lf 1008913530458210348) (lf 1417361) (lf 1417361)) (node (lf 102816619585683) (lf 102266795671606) (lf 102816619585683) (lf 102816619585683)) (node (lf 65426781003847) (lf 1004400584578973734) (lf 65426781003847) (lf 65426781003847)) (node (lf 16846250203) (lf 7969876226739257507860) (lf 16846250203) (lf 16846250203))) (node (node (lf 1761431) (lf 963886881576763476) (lf 1761431) (lf 1761431)) (node (lf 7010609527555859234970) (lf 9150566950839874437184) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16980353243) (lf 936846585403932722) (lf 16980353243) (lf 16980353243)) (node (lf 3318163) (lf 891806191687614506) (lf 3318163) (lf 3318163))) (node (node (lf 778267) (lf 113259361976336) (lf 778267) (lf 778267)) (node (lf 1459221260487139394) (lf 9298167939321234718810) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 7315693605) (lf 972885278027612228) (lf 7315693605) (lf 7315693605)) (node (lf 3227975) (lf 7969939303522319876164) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1105927) (lf 774708755769425936) (lf 1105927) (lf 1105927)) (node (lf 129205167022219) (lf 117659287601196) (lf 129205167022219) (lf 129205167022219)) (node (lf 63228026216531) (lf 1004423673115541524) (lf 63228026216531) (lf 63228026216531)) (node (lf 16980533461) (lf 6936714436824497684488) (lf 16980533461) (lf 16980533461))) (node (node (lf 11745222795) (lf 1080971125167358006) (lf 11745222795) (lf 11745222795)) (node (lf 4094107669) (lf 8855446061760190873654) (lf 4094107669) (lf 4094107669)) (node (lf 66526963769431) (lf 945847187588923430) (lf 66526963769431) (lf 66526963769431)) (node (lf 1056863) (lf 765702103854563364) (lf 1056863) (lf 1056863))) (node (node (lf 14563844233) (lf 1135026963804553306) (lf 14563844233) (lf 14563844233)) (node (lf 4362575901) (lf 123159530176596) (lf 4362575901) (lf 4362575901)) (node (lf 778319) (lf 882806688410271800) (lf 778319) (lf 778319)) (node (lf 3440925) (lf 936846586007912498) (lf 3440925) (lf 3440925))) (node (node (lf 1564815) (lf 8265123208911926280208) (lf 1564815) (lf 1564815)) (node (lf 1035941177349128326) (lf 860280996443275272) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13282196226605860044900) (lf 1004418178912763974) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3293521))) (node (node (node (lf 7305658333200028598407) (lf 1134996725959720976) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 103915460059301) (lf 9298140892434703007788) (lf 103915460059301) (lf 103915460059301)) (node (lf 8929206032956583854226) (lf 882810541331480612) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16712130791) (lf 936823496263729160) (lf 16712130791) (lf 16712130791))) (node (node (lf 1204243) (lf 1135014320964337722) (lf 1204243) (lf 1204243)) (node (lf 135801968418983) (lf 8265069188806141919290) (lf 135801968418983) (lf 135801968418983)) (node (lf 1794139) (lf 1004406082405629994) (lf 1794139) (lf 1794139)) (node (lf 2023647) (lf 7674728330355460833316) (lf 2023647) (lf 2023647))) (node (node (lf 6107389979) (lf 6420241635954756255760) (lf 6107389979) (lf 6107389979)) (node (lf 139101174472861) (lf 136355548954736) (lf 139101174472861) (lf 139101174472861)) (node (lf 9445746397716005191888) (lf 101162049855544) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3195179) (lf 7969930289725995352120) (lf 3195179) (lf 3195179))) (node (node (lf 15100813457) (lf 8855274910680699322396) (lf 15100813457) (lf 15100813457)) (node (lf 1712331) (lf 909801897895477256) (lf 1712331) (lf 1712331)) (node (lf 110016824881924623630630956) (lf 1004423676739420234) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3391835)))) (node (node (node (node (lf 1597573) (lf 3342697) (lf 1597573) (lf 1597573)) (node (lf 15503581351) (lf 9298113862040845713436) (lf 15503581351) (lf 15503581351)) (node (lf 131405532717255) (lf 1004393986301149204) (lf 131405532717255) (lf 131405532717255)) (node (lf 70926084186217) (lf 122609506025552) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 13624500363) (lf 1116999920441557020) (lf 13624500363) (lf 13624500363)) (node (lf 7583686701) (lf 116559910174766) (lf 7583686701) (lf 7583686701)) (node (lf 14295916693) (lf 1004423674189283364) (lf 14295916693) (lf 14295916693)) (node (lf 8389615731) (lf 828743702276407316) (lf 8389615731) (lf 8389615731))) (node (node (lf 14295408787) (lf 15033720928) (lf 14295408787) (lf 14295408787)) (node (lf 2039993) (lf 8265069192104676802624) (lf 2039993) (lf 2039993)) (node (lf 51133398294557) (lf 1004403883919212594) (lf 51133398294557) (lf 51133398294557)) (node (lf 17249050817) (lf 7969822193439333613606) (lf 17249050817) (lf 17249050817))) (node (node (lf 12684861595) (lf 7896044212248988041232) (lf 12684861595) (lf 12684861595)) (node (lf 9445602264933595545760) (lf 9298167936022699835476) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1892515) (lf 122608163848252) (lf 1892515) (lf 1892515)) (node (lf 3440961) (lf 8117540273311982485564) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630683653) (lf 3219847) (lf 4630683653) (lf 4630683653)) (node (lf 1400875) (lf 100067101294636) (lf 1400875) (lf 1400875)) (node (lf 15101206735) (lf 891794096455729172) (lf 15101206735) (lf 15101206735)) (node (lf 13651140118578511626290) (lf 118754504335448) (lf 13651140118578511626290) (lf 13651140118578511626290))) (node (node (lf 1417373) (lf 1135014320024813612) (lf 1417373) (lf 1417373)) (node (lf 837769598262853778) (lf 7896071254737473241142) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 103367511432038939215052822) (lf 846767995786592294) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 70926889492573) (lf 936830093333495828) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 14429642887) (lf 1080980471888609364) (lf 14429642887) (lf 14429642887)) (node (lf 9224227823600260169882) (lf 9298167925027583557696) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139103322218709) (lf 972875382422962226) (lf 139103322218709) (lf 139103322218709)) (node (lf 3260681) (lf 972870985248866346) (lf 3260681) (lf 3260681))) (node (node (lf 1319067) (lf 123154966773776) (lf 1319067) (lf 1319067)) (node (lf 11953940565910645915652) (lf 122606687084582) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15369543845) (lf 107764958167108) (lf 15369543845) (lf 15369543845)) (node (lf 3162443) (lf 909835983628353606) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4764803079) (lf 837759150552727568) (lf 4764803079) (lf 4764803079)) (node (lf 8633913990596238000266) (lf 136350985551916) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 102158438002440724053245970) (lf 81371108990996) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16980418773) (lf 747672312182259720) (lf 16980418773) (lf 16980418773))) (node (node (lf 13892968591) (lf 864793393975787578) (lf 13892968591) (lf 13892968591)) (node (lf 1387141674337452052) (lf 7822284280641524072506) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 1549304248956297302) (lf 1004421475300212774) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 974943) (lf 7969822192339821985828) (lf 974943) (lf 974943))) (node (node (lf 14564139145) (lf 1117015865977405536) (lf 14564139145) (lf 14564139145)) (node (lf 4094009373) (lf 119861129461846) (lf 4094009373) (lf 4094009373)) (node (lf 1827023) (lf 909828286174543928) (lf 1827023) (lf 1827023)) (node (lf 3440927) (lf 7231970454783723536440) (lf 3440927) (lf 3440927))) (node (node (lf 4362346525) (lf 94568469331996) (lf 4362346525) (lf 4362346525)) (node (lf 50033081278475) (lf 1004400582565707784) (lf 50033081278475) (lf 50033081278475)) (node (lf 7449976939) (lf 108864469794886) (lf 7449976939) (lf 7449976939)) (lf 3227987))) (node (node (node (lf 145136138895364) (lf 878301993364799516) (lf 145136138895364) (lf 145136138895364)) (node (lf 103365704237220) (lf 7084369475098456277038) (lf 103365704237220) (lf 103365704237220)) (node (lf 48933972369477) (lf 891802892548751396) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577880247) (lf 7305649324896429572116) (lf 16577880247) (lf 16577880247))) (node (node (lf 10134659219) (lf 13087801408) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651826838) (lf 8265105217603160948794) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 51133398212635) (lf 891817740988891178) (lf 51133398212635) (lf 51133398212635)) (node (lf 1827007) (lf 891802893152731172) (lf 1827007) (lf 1827007))) (node (node (lf 14698127515) (lf 8264916043329066860560) (lf 14698127515) (lf 14698127515)) (node (lf 1135012671898730652) (lf 8043735292514105196622) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 9445746397715736690848) (lf 882810542942093372) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3178801) (lf 972878681830260792) (lf 3178801) (lf 3178801))) (node (node (lf 352291) (lf 8855301932278463594524) (lf 352291) (lf 352291)) (node (lf 1712325) (lf 972882532000006152) (lf 1712325) (lf 1712325)) (node (lf 13429788193594314358828) (lf 111063493083210) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3375457))))) (node (node (node (node (node (lf 155653) (lf 3514795) (lf 155653) (lf 155653)) (node (lf 1466531) (lf 123155772080156) (lf 1466531) (lf 1466531)) (node (lf 44535523139655) (lf 105012488110088) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175194343) (lf 1004418179583852624) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731907717) (lf 10940022812) (lf 9731907717) (lf 9731907717)) (node (lf 91277957943849737030778894) (lf 102266258800686) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 51133264076869) (lf 936853736860024868) (lf 51133264076869) (lf 51133264076869)) (node (lf 2039929) (lf 6789149498030877360148) (lf 2039929) (lf 2039929))) (node (node (lf 14161207443) (lf 1008911876090257472) (lf 14161207443) (lf 14161207443)) (node (lf 66524816023607) (lf 113262583201856) (lf 66524816023607) (lf 66524816023607)) (node (lf 121510733439131) (lf 945849386612178986) (lf 121510733439131) (lf 121510733439131)) (node (lf 8658067553) (lf 936838889426518052) (lf 8658067553) (lf 8658067553))) (node (node (lf 14698373275) (lf 7895990169053459496976) (lf 14698373275) (lf 14698373275)) (node (lf 516151) (lf 8855401038958056620110) (lf 516151) (lf 516151)) (node (lf 942183) (lf 1004413780195098684) (lf 942183) (lf 942183)) (node (lf 3408183) (lf 882808888305942588) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1204363) (lf 3342701) (lf 1204363) (lf 1204363)) (node (lf 8486322024707295297670) (lf 9298140883638609985564) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8191291231262545068174) (lf 801722103908155412) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7584161873) (lf 115455701016658) (lf 7584161873) (lf 7584161873))) (node (node (lf 1286283) (lf 878304193461829676) (lf 1286283) (lf 1286283)) (node (lf 7583834157) (lf 136351119769646) (lf 7583834157) (lf 7583834157)) (node (lf 14564368533) (lf 90167202013220) (lf 14564368533) (lf 14564368533)) (node (lf 8255135803) (lf 7674692292762348781588) (lf 8255135803) (lf 8255135803))) (node (node (lf 1237015) (lf 954876381639639118) (lf 1237015) (lf 1237015)) (node (lf 94902964506261946789871642) (lf 9150539929242110165056) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 68725718556701) (lf 882803389875388466) (lf 68725718556701) (lf 68725718556701)) (node (lf 17248952513) (lf 7969822195638356869162) (lf 17248952513) (lf 17248952513))) (node (node (lf 121508719730837) (lf 7822284257551779889168) (lf 121508719730837) (lf 121508719730837)) (node (lf 614467) (lf 9150566962934502342742) (lf 614467) (lf 614467)) (node (lf 1990819) (lf 909834883244310596) (lf 1990819) (lf 1990819)) (node (lf 3195205) (lf 7674755369545411149892) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221568645) (lf 3539325) (lf 13221568645) (lf 13221568645)) (node (lf 90068884532266470469812234) (lf 7822284272944942678060) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 15101206673) (lf 1004417076045676564) (lf 15101206673) (lf 15101206673)) (node (lf 16577880275) (lf 122610311331932) (lf 16577880275) (lf 16577880275))) (node (node (lf 5301723147) (lf 837769597188259894) (lf 5301723147) (lf 5301723147)) (node (lf 4094107699) (lf 131953610063926) (lf 4094107699) (lf 4094107699)) (node (lf 8191327264458147414166) (lf 1004411579695415334) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 114852675792889672121417788) (lf 7969741127546529169444) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12416376969) (lf 1080981569252753494) (lf 12416376969) (lf 12416376969)) (node (lf 68723839311931) (lf 119860592590926) (lf 68723839311931) (lf 68723839311931)) (node (lf 14832803997) (lf 97863514972210) (lf 14832803997) (lf 14832803997)) (node (lf 3178773) (lf 7674692309255023198258) (lf 3178773) (lf 3178773))) (node (node (lf 1269911) (lf 8855364976076177129488) (lf 1269911) (lf 1269911)) (node (lf 12027736546106338197510) (lf 1004384089891045384) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 6912794663) (lf 122608700719172) (lf 6912794663) (lf 6912794663)) (node (lf 3342667) (lf 8117540285406610391122) (lf 3342667) (lf 3342667)))) (node (node (node (lf 11208302727) (lf 927831143100301328) (lf 11208302727) (lf 11208302727)) (node (lf 7315234859) (lf 8855392013067104190508) (lf 7315234859) (lf 7315234859)) (node (lf 118211795902611) (lf 1004396186398179364) (lf 118211795902611) (lf 118211795902611)) (node (lf 138554707312852) (lf 7969840191345168711688) (lf 138554707312852) (lf 138554707312852))) (node (node (lf 10035389081661512728584) (lf 954865386523361338) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 93696104730989123407855654) (lf 9150449853951027707962) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101272279) (lf 122606687420454) (lf 15101272279) (lf 15101272279)) (node (lf 2105567) (lf 7453331372673524531236) (lf 2105567) (lf 2105567))) (node (node (lf 972878685320429704) (lf 1135039060579942512) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 106115557187741) (lf 123159932829786) (lf 106115557187741) (lf 106115557187741)) (node (lf 106390194929471084095537184) (lf 1004418177973239864) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3309861) (lf 846777892263657528) (lf 3309861) (lf 3309861))) (node (node (lf 1319069) (lf 7084369465202851627036) (lf 1319069) (lf 1319069)) (node (lf 99740291233317385788735498) (lf 882810539452432392) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943787) (lf 936859779543466058) (lf 16040943787) (lf 16040943787)) (lf 3408215)))) (node (node (node (node (lf 155655) (lf 3309923) (lf 155655) (lf 155655)) (node (lf 15369347237) (lf 7822347314543632957468) (lf 15369347237) (lf 15369347237)) (node (lf 100949364644900102929465358) (lf 74774039224328) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943791) (lf 990906273606893648) (lf 16040943791) (lf 16040943791))) (node (node (lf 5033517067) (lf 963859940924637212) (lf 5033517067) (lf 5033517067)) (node (lf 855780147877691534) (lf 8855274920576303972398) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12544200349672429731860) (lf 945846088077295652) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 13872528070710259417144) (lf 7674647256766074994708) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 7748434236364146507923) (lf 13826023502) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136902151184567) (lf 123158187999296) (lf 136902151184567) (lf 136902151184567)) (node (lf 9224371956933029609626) (lf 105014769811498) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8658034753) (lf 8117540260117842952228) (lf 8658034753) (lf 8658034753))) (node (node (lf 51131384569877) (lf 7896026197850478526480) (lf 51131384569877) (lf 51131384569877)) (node (lf 1564855) (lf 8855401042256591503444) (lf 1564855) (lf 1564855)) (node (lf 1925349) (lf 972882535489667132) (lf 1925349) (lf 1925349)) (node (lf 3359035) (lf 7969903270327254335548) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597587) (lf 3252619) (lf 1597587) (lf 1597587)) (node (lf 12416491657) (lf 6715398563727063498796) (lf 12416491657) (lf 12416491657)) (node (lf 1712209) (lf 1004403881905946644) (lf 1712209) (lf 1712209)) (node (lf 140753663541456) (lf 990910678095855704) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 1187973) (lf 13087637548) (lf 1187973) (lf 1187973)) (node (lf 1369155863667114000) (lf 9298140893534214635566) (lf 1369155863667114000) (lf 1369155863667114000)) (node (lf 8117540287063797563540) (lf 1004396186532397094) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16980598971) (lf 846758100785922068) (lf 16980598971) (lf 16980598971))) (node (node (lf 1237139) (lf 1080977171206242382) (lf 1237139) (lf 1237139)) (node (lf 103916399648939) (lf 9150548936441364922432) (lf 103916399648939) (lf 103916399648939)) (node (lf 14832853205) (lf 909832140035276850) (lf 14832853205) (lf 14832853205)) (node (lf 3219847) (lf 7453367404769078444074) (lf 3219847) (lf 3219847))) (node (node (lf 270359) (lf 8855301925681393827856) (lf 270359) (lf 270359)) (node (lf 1663171) (lf 9298167937122211463254) (lf 1663171) (lf 1663171)) (node (lf 7047258181) (lf 1004417079266902084) (lf 7047258181) (lf 7047258181)) (node (lf 3342661) (lf 8117504248913009967172) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11074183301) (lf 3506559) (lf 11074183301) (lf 11074183301)) (node (lf 102815948431499) (lf 9150449846254446313516) (lf 102815948431499) (lf 102815948431499)) (node (lf 1728595) (lf 972858889748545556) (lf 1728595) (lf 1728595)) (node (lf 16309182643) (lf 6789068426640514777096) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731956871) (lf 954863187500105782) (lf 9731956871) (lf 9731956871)) (node (lf 4094058517) (lf 8265096208204882935862) (lf 4094058517) (lf 4094058517)) (node (lf 1777753) (lf 936853736994242598) (lf 1777753) (lf 1777753)) (node (lf 17249050813) (lf 7674611236765148987428) (lf 17249050813) (lf 17249050813))) (node (node (lf 12416458901) (lf 1080983768276009050) (lf 12416458901) (lf 12416458901)) (node (lf 33539064438813) (lf 138552290541646) (lf 33539064438813) (lf 33539064438813)) (node (lf 794719) (lf 122607492759602) (lf 794719) (lf 794719)) (node (lf 3326229) (lf 882803390747803698) (lf 3326229) (lf 3326229))) (node (node (lf 1237135) (lf 8043744265628499492880) (lf 1237135) (lf 1237135)) (node (lf 118211393151111) (lf 860278797419986952) (lf 118211393151111) (lf 118211393151111)) (node (lf 16577781927) (lf 936857586962661446) (lf 16577781927) (lf 16577781927)) (lf 3178833))) (node (node (node (lf 11208417415) (lf 1008895936393117712) (lf 11208417415) (lf 11208417415)) (node (lf 7315234853) (lf 8855401020266358947884) (lf 7315234853) (lf 7315234853)) (node (lf 8929206034056162730178) (lf 1004403882979688484) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 8121147447) (lf 882780301003620360) (lf 8121147447) (lf 8121147447))) (node (node (lf 14026940553) (lf 1008913531397734458) (lf 14026940553) (lf 14026940553)) (node (lf 101717107957927) (lf 131953878499386) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711885013) (lf 860285396771553322) (lf 16711885013) (lf 16711885013)) (node (lf 2056415) (lf 846766896878944292) (lf 2056415) (lf 2056415))) (node (node (lf 3959660571) (lf 85771570872336) (lf 3959660571) (lf 3959660571)) (node (lf 139100906021021) (lf 131956428636256) (lf 139100906021021) (lf 139100906021021)) (node (lf 141302345474257) (lf 990893079467360312) (lf 141302345474257) (lf 141302345474257)) (node (lf 3309863) (lf 7969885253729721565240) (lf 3309863) (lf 3309863))) (node (node (lf 1581217) (lf 7084387479601361141788) (lf 1581217) (lf 1581217)) (node (lf 8634058124478159274122) (lf 891787499385962504) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1126030764498567338) (lf 972888576562495562) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3211609)))) (node (node (node (node (lf 1138821) (lf 3228009) (lf 1138821) (lf 1138821)) (node (lf 10847144912192639614982) (lf 8043735265026314502172) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 131405666967751) (lf 1004392886789505044) (lf 131405666967751) (lf 131405666967751)) (node (lf 8855513644349823500462) (lf 122609505992784) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1663115) (lf 1008913529384468508) (lf 1663115) (lf 1663115)) (node (lf 8781505959233624260750) (lf 8855301942174068244526) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121510330785941) (lf 1004421475165995044) (lf 121510330785941) (lf 121510330785941)) (node (lf 16711884985) (lf 7674674278363839266836) (lf 16711884985) (lf 16711884985))) (node (node (lf 5704491029) (lf 14362894422) (lf 5704491029) (lf 5704491029)) (node (lf 1581241) (lf 7822347334334842257472) (lf 1581241) (lf 1581241)) (node (lf 68725987057755) (lf 122606955888682) (lf 68725987057755) (lf 68725987057755)) (node (lf 17249050873) (lf 6936741474914936373286) (lf 17249050873) (lf 17249050873))) (node (node (lf 10478164998020239958042) (lf 7084387473004291375120) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 96718788228421268288241696) (lf 9150566961834990714964) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1925351) (lf 122608163815484) (lf 1925351) (lf 1925351)) (node (lf 3350935) (lf 936852083566051388) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483101701) (lf 3506553) (lf 2483101701) (lf 2483101701)) (node (lf 101166211170440) (lf 7822203208151649861676) (lf 101166211170440) (lf 101166211170440)) (node (lf 62128917192721) (lf 882810540257738772) (lf 62128917192721) (lf 62128917192721)) (node (lf 7986896979) (lf 118754235899992) (lf 7986896979) (lf 7986896979))) (node (node (lf 11611119749) (lf 1080958479508570156) (lf 11611119749) (lf 11611119749)) (node (lf 133603213631667) (lf 8043618185729653817398) (lf 133603213631667) (lf 133603213631667)) (node (lf 47834326425623) (lf 860288695038050342) (lf 47834326425623) (lf 47834326425623)) (node (lf 16846250171) (lf 882786898073387028) (lf 16846250171) (lf 16846250171))) (node (node (lf 12282159251) (lf 981901277938794580) (lf 12282159251) (lf 12282159251)) (node (lf 9224227824150620029098) (lf 9298140903429819285568) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14832853149) (lf 1004417078058942514) (lf 14832853149) (lf 14832853149)) (node (lf 3326211) (lf 891806191956049962) (lf 3326211) (lf 3326211))) (node (node (lf 188431) (lf 116557896908816) (lf 188431) (lf 188431)) (node (lf 1459212463387459588) (lf 9298239996915272777818) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 6778560549) (lf 1004421477313478724) (lf 6778560549) (lf 6778560549)) (node (lf 3260743) (lf 8117540277710028996676) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1006706695) (lf 878296495001272336) (lf 1006706695) (lf 1006706695)) (node (lf 6862972516324592599178) (lf 119858310889516) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 50033618214931) (lf 81370840555540) (lf 50033618214931) (lf 50033618214931)) (node (lf 16980582629) (lf 7969732104954111623176) (lf 16980582629) (lf 16980582629))) (node (node (lf 13892706443) (lf 1116999922186387510) (lf 13892706443) (lf 13892706443)) (node (lf 3825508373) (lf 9150593966940080570422) (lf 3825508373) (lf 3825508373)) (node (lf 66526963769429) (lf 1004418176765280294) (lf 66526963769429) (lf 66526963769429)) (node (lf 1007735) (lf 7674647265562168016932) (lf 1007735) (lf 1007735))) (node (node (lf 14564139157) (lf 1135026965952036954) (lf 14564139157) (lf 14564139157)) (node (lf 8389140541) (lf 131955623329876) (lf 8389140541) (lf 8389140541)) (node (lf 1843423) (lf 1004410481391730744) (lf 1843423) (lf 1843423)) (node (lf 3490077) (lf 936846586276347954) (lf 3490077) (lf 3490077))) (node (node (lf 1826959) (lf 9298140877041540218896) (lf 1826959) (lf 1826959)) (node (lf 1035945575395639430) (lf 765686709819359240) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1621357445551800420) (lf 1004421477447696454) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3342673))) (node (node (node (lf 1122313) (lf 774708756574732316) (lf 1122313) (lf 1122313)) (node (lf 11611234469) (lf 8855446056262632734764) (lf 11611234469) (lf 11611234469)) (node (lf 8929206034056095482002) (lf 882795693293994020) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130775) (lf 936823496532164616) (lf 16712130775) (lf 16712130775))) (node (node (lf 3422724115) (lf 12885426211) (lf 3422724115) (lf 3422724115)) (node (lf 7010591510958326464662) (lf 8855364999165921312826) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 51133398278219) (lf 882810541734133802) (lf 51133398278219) (lf 51133398278219)) (node (lf 2023615) (lf 7969876235535350530084) (lf 2023615) (lf 2023615))) (node (node (lf 10537361555) (lf 7084324422609508073488) (lf 10537361555) (lf 10537361555)) (node (lf 139100905906333) (lf 138554572243056) (lf 139100905906333) (lf 139100905906333)) (node (lf 8302034753247350751392) (lf 122607895380024) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3309867) (lf 936849884542795832) (lf 3309867) (lf 3309867))) (node (node (lf 15101075617) (lf 9297996768450533867548) (lf 15101075617) (lf 15101075617)) (node (lf 1663173) (lf 936823495659749384) (lf 1663173) (lf 1663173)) (node (lf 13429734148749317144620) (lf 111063493050442) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3539291)))) (node (node (node (node (lf 1138823) (lf 3178861) (lf 1138823) (lf 1138823)) (node (lf 12282290311) (lf 8043744272225569259548) (lf 12282290311) (lf 12282290311)) (node (lf 113813078204559) (lf 860280997248581652) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129722695761) (lf 972892974609006674) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10537279627) (lf 1134996726765027356) (lf 10537279627) (lf 10537279627)) (node (lf 4362461201) (lf 117659421818926) (lf 4362461201) (lf 4362461201)) (node (lf 121510599237829) (lf 105014367158308) (lf 121510599237829) (lf 121510599237829)) (node (lf 8389615723) (lf 828743702544842772) (lf 8389615723) (lf 8389615723))) (node (node (lf 10537312389) (lf 15033983072) (lf 10537312389) (lf 10537312389)) (node (lf 1531963) (lf 8855365002464456196160) (lf 1531963) (lf 1531963)) (node (lf 68725718605853) (lf 860290894866645042) (lf 68725718605853) (lf 68725718605853)) (node (lf 17249018097) (lf 7674692302657953431590) (lf 17249018097) (lf 17249018097))) (node (node (lf 10805813397) (lf 8264979093723850162192) (lf 10805813397) (lf 10805813397)) (node (lf 1153027620231151776) (lf 9298239993616737894484) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1990891) (lf 891820491177246788) (lf 1990891) (lf 1990891)) (node (lf 3506497) (lf 972880880853516348) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630814725) (lf 3375485) (lf 4630814725) (lf 4630814725)) (node (lf 32438747504683) (lf 7822239236948668891180) (lf 32438747504683) (lf 32438747504683)) (node (lf 16174948559) (lf 1004411578487455764) (lf 16174948559) (lf 16174948559)) (node (lf 2023667) (lf 122610042896472) (lf 2023667) (lf 2023667))) (node (node (lf 774704907479498884) (lf 11678277678) (lf 774704907479498884) (lf 774704907479498884)) (node (lf 1089973376620322978) (lf 8265006136212335362102) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 119311441748167) (lf 1004406082137194534) (lf 119311441748167) (lf 119311441748167)) (node (lf 68726792364093) (lf 936830093601931284) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14429905047) (lf 1117009268907638868) (lf 14429905047) (lf 14429905047)) (node (lf 1548349) (lf 9150666030031676768320) (lf 1548349) (lf 1548349)) (node (lf 16980386013) (lf 1004421476105519154) (lf 16980386013) (lf 16980386013)) (node (lf 3293449) (lf 93465736970282) (lf 3293449) (lf 3293449))) (node (node (lf 1319063) (lf 131951059927056) (lf 1319063) (lf 1319063)) (node (lf 1026937276495052932) (lf 122608834625599) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1892455) (lf 107759119622212) (lf 1892455) (lf 1892455)) (node (lf 3195211) (lf 936857581392625734) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4764917767) (lf 864780748316999696) (lf 4764917767) (lf 4764917767)) (node (lf 8633913991695749628042) (lf 138550008840236) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 102158438020455122562727954) (lf 122605479493652) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1135043461781422292) (lf 765686710423339016) (lf 1135043461781422292) (lf 1135043461781422292))) (node (node (lf 7600842263877932630150) (lf 878307492936286266) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1499191) (lf 7896071256936496496698) (lf 1499191) (lf 1499191)) (node (lf 123709622509781) (lf 990896932522786854) (lf 123709622509781) (lf 123709622509781)) (node (lf 115457138689183988937637950) (lf 828752498369429540) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 828750302433935496) (lf 1135030264486920288) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 8389107757) (lf 123159664394326) (lf 8389107757) (lf 8389107757)) (node (lf 1843297) (lf 1004413779926663224) (lf 1843297) (lf 1843297)) (node (lf 3490079) (lf 7305757431078695960632) (lf 3490079) (lf 3490079))) (node (node (lf 6509830173) (lf 95667980976156) (lf 6509830173) (lf 6509830173)) (node (lf 12175328519692063694914) (lf 828737104602660872) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7315742795) (lf 122608834904134) (lf 7315742795) (lf 7315742795)) (lf 3277139))) (node (node (node (lf 145136608681988) (lf 837759151358033948) (lf 145136608681988) (lf 145136608681988)) (node (lf 1433647) (lf 100067235512366) (lf 1433647) (lf 1433647)) (node (lf 48933972369429) (lf 1004411579561197604) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577781975) (lf 7674584206371291693076) (lf 16577781975) (lf 16577781975))) (node (node (lf 10403094675) (lf 963875884313002048) (lf 10403094675) (lf 10403094675)) (node (lf 9076653868811560468630) (lf 9298140900131284402234) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 50033349713947) (lf 1004411579963850794) (lf 50033349713947) (lf 50033349713947)) (node (lf 9445859000902036996286) (lf 891802893421166628) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12550627475) (lf 8855211853688846254096) (lf 12550627475) (lf 12550627475)) (node (lf 1135011022429847708) (lf 8265096221399022469198) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 843877) (lf 882808887433527356) (lf 843877) (lf 843877)) (node (lf 3211569) (lf 101162318364728) (lf 3211569) (lf 3211569))) (node (node (lf 417827) (lf 9150449837458353291292) (lf 417827) (lf 417827)) (node (lf 1810641) (lf 972852292678778888) (lf 1810641) (lf 1810641)) (node (lf 1957999) (lf 111057922941002) (lf 1957999) (lf 1957999)) (lf 3408225))))) (node (node (node (node (node (lf 286725) (lf 3539297) (lf 286725) (lf 286725)) (node (lf 1351717) (lf 131951865233436) (lf 1351717) (lf 1351717)) (node (lf 61028331806791) (lf 74773770788872) (lf 61028331806791) (lf 61028331806791)) (node (lf 16175194319) (lf 972891881539829840) (lf 16175194319) (lf 16175194319))) (node (node (lf 1122437) (lf 13087506460) (lf 1122437) (lf 1122437)) (node (lf 96218744414351) (lf 7822257252446690033710) (lf 96218744414351) (lf 96218744414351)) (node (lf 51133264076821) (lf 936838888822538276) (lf 51133264076821) (lf 51133264076821)) (node (lf 70926621024345) (lf 6936723450620822208532) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 12013756563) (lf 1080969474624847936) (lf 12013756563) (lf 12013756563)) (node (lf 8120705081) (lf 116561118134336) (lf 8120705081) (lf 8120705081)) (node (lf 9224371956933029675210) (lf 972882534281707562) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8658067521) (lf 936838889694953508) (lf 8658067521) (lf 8658067521))) (node (node (lf 1286173) (lf 8855220860888101011472) (lf 1286173) (lf 1286173)) (node (lf 516143) (lf 9298140911126400680014) (lf 516143) (lf 516143)) (node (lf 942187) (lf 936852082962071612) (lf 942187) (lf 942187)) (node (lf 3424567) (lf 7674737350748855124028) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1335435) (lf 3285391) (lf 1335435) (lf 1335435)) (node (lf 12416508069) (lf 8855446047466539712540) (lf 12416508069) (lf 12416508069)) (node (lf 8781650092566125297806) (lf 1004400583371014164) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140753663541456) (lf 122609640210514) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 1417355) (lf 864785697394393132) (lf 1417355) (lf 1417355)) (node (lf 7583670289) (lf 138550143057966) (lf 7583670289) (lf 7583670289)) (node (lf 14832804037) (lf 122606553235492) (lf 14832804037) (lf 14832804037)) (node (lf 16980599027) (lf 7748479269057321205780) (lf 16980599027) (lf 16980599027))) (node (node (lf 3691175955) (lf 963883580894396494) (lf 3691175955) (lf 3691175955)) (node (lf 94905178124558541550665770) (lf 9298113881832055013440) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12839492374438441861204) (lf 1004410480989077554) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 17248821441) (lf 7674692304856976687146) (lf 17248821441) (lf 17248821441))) (node (node (lf 14832607389) (lf 7896071233846752313360) (lf 14832607389) (lf 14832607389)) (node (lf 680003) (lf 9298140915524447191126) (lf 680003) (lf 680003)) (node (lf 8929278100447367282850) (lf 1004413780731969604) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227973) (lf 7969903274725300846660) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1220741) (lf 3359103) (lf 1220741) (lf 1220741)) (node (lf 102816082665643) (lf 7896071249239915102252) (lf 102816082665643) (lf 102816082665643)) (node (lf 16174948497) (lf 945837291984273428) (lf 16174948497) (lf 16174948497)) (node (lf 16577880243) (lf 12818677864) (lf 16577880243) (lf 16577880243))) (node (node (lf 5301723143) (lf 12215148598) (lf 5301723143) (lf 5301723143)) (node (lf 3825623077) (lf 136351656640566) (lf 3825623077) (lf 3825623077)) (node (lf 9076798002144061571222) (lf 909832139229970470) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 14020102025498287898684) (lf 6936741473815424745508) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 14563860617) (lf 1117010368419266646) (lf 14563860617) (lf 14563860617)) (node (lf 4094124077) (lf 123159127523406) (lf 4094124077) (lf 4094124077)) (node (lf 16980353181) (lf 122607492726834) (lf 16980353181) (lf 16980353181)) (node (lf 3195157) (lf 846774593728774194) (lf 3195157) (lf 3195157))) (node (node (lf 1269903) (lf 8043735258429244735504) (lf 1269903) (lf 1269903)) (node (lf 12027736550504384708614) (lf 860277697908342792) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040911047) (lf 909835989198389318) (lf 16040911047) (lf 16040911047)) (lf 3359055))) (node (node (node (lf 13355786375) (lf 954852740864573456) (lf 13355786375) (lf 13355786375)) (node (lf 59926403964965) (lf 9150539918246993887276) (lf 59926403964965) (lf 59926403964965)) (node (lf 120410819158163) (lf 860285396368900132) (lf 120410819158163) (lf 120410819158163)) (node (lf 138555109966036) (lf 846751503984590856) (lf 138555109966036) (lf 138555109966036))) (node (node (lf 9731956873) (lf 963872585778118714) (lf 9731956873) (lf 9731956873)) (node (lf 93696104730989123407855638) (lf 9298023806540972556346) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16711885015) (lf 105014501408806) (lf 16711885015) (lf 16711885015)) (node (lf 2105535) (lf 7674692301558441803812) (lf 2105535) (lf 2105535))) (node (node (lf 972878685320413320) (lf 1135043458626453624) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 139101174472891) (lf 131956025983066) (lf 139101174472891) (lf 139101174472891)) (node (lf 106390194929471084095471648) (lf 972882535221231672) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3326245) (lf 7674728341350577111096) (lf 3326245) (lf 3326245))) (node (node (lf 12953329821) (lf 100066027552796) (lf 12953329821) (lf 12953329821)) (node (lf 14698537163) (lf 882780300131205128) (lf 14698537163) (lf 14698537163)) (node (lf 16846250187) (lf 1004417079669555274) (lf 16846250187) (lf 16846250187)) (lf 3424599)))) (node (node (node (node (lf 155659) (lf 3342691) (lf 155659) (lf 155659)) (node (lf 1026915284114751620) (lf 8265069172313467502620) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 100949364644900102929432590) (lf 122604674187272) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040911055) (lf 1004423677142073424) (lf 16040911055) (lf 16040911055))) (node (node (lf 1171595) (lf 963877533110681628) (lf 1171595) (lf 1171595)) (node (lf 1071961176664260774) (lf 105564793733166) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14564368595) (lf 1004418176631062564) (lf 14564368595) (lf 14564368595)) (node (lf 13872528070710259286072) (lf 7231952420594004721684) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 1220629) (lf 14228414548) (lf 1220629) (lf 1220629)) (node (lf 1515703) (lf 131954281152576) (lf 1515703) (lf 1515703)) (node (lf 9224371956382669815962) (lf 122606955855914) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8657969249) (lf 972867686445547556) (lf 8657969249) (lf 8657969249))) (node (node (lf 10478020867438799962132) (lf 8264961079325340647440) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1564847) (lf 9298122900026426048596) (lf 1564847) (lf 1564847)) (node (lf 1990885) (lf 972880879981101116) (lf 1990885) (lf 1990885)) (node (lf 3391803) (lf 7748569363040101335100) (lf 3391803) (lf 3391803)))) (node (node (node (lf 7158066364012550996100) (lf 3375481) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 101166211170440) (lf 6862972516317008347180) (lf 101166211170440) (lf 101166211170440)) (node (lf 62128917192783) (lf 860290892853379092) (lf 62128917192783) (lf 62128917192783)) (node (lf 140753663541456) (lf 990910671653404760) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 11611119761) (lf 981891932693938220) (lf 11611119761) (lf 11611119761)) (node (lf 1466419) (lf 8855446057362144362542) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 860285396503117862) (lf 1761367) (lf 1761367)) (node (lf 16846315739) (lf 846758101054357524) (lf 16846315739) (lf 16846315739))) (node (node (lf 1237127) (lf 1135020366734786638) (lf 1237127) (lf 1237127)) (node (lf 138001394393267) (lf 8265123235300205346880) (lf 138001394393267) (lf 138001394393267)) (node (lf 139103053766869) (lf 1004413779524010034) (lf 139103053766869) (lf 139103053766869)) (node (lf 3252619) (lf 7674728333653995716650) (lf 3252619) (lf 3252619))) (node (node (lf 778273) (lf 9150449830861283524624) (lf 778273) (lf 778273)) (node (lf 1728707) (lf 9298239994716249522262) (lf 1728707) (lf 1728707)) (node (lf 7047258149) (lf 945863680263340100) (lf 7047258149) (lf 7047258149)) (node (lf 3162439) (lf 936856481612562500) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221666949) (lf 3539327) (lf 13221666949) (lf 13221666949)) (node (lf 129205167038635) (lf 113261241024556) (lf 129205167038635) (lf 129205167038635)) (node (lf 50033618231379) (lf 990896931314827284) (lf 50033618231379) (lf 50033618231379)) (node (lf 16980582643) (lf 6936642379230459625480) (lf 16980582643) (lf 16980582643))) (node (node (lf 11745239183) (lf 1008913531129298998) (lf 11745239183) (lf 11745239183)) (node (lf 3422855189) (lf 8043744286519220420662) (lf 3422855189) (lf 3422855189)) (node (lf 53332287348821) (lf 936839988334166054) (lf 53332287348821) (lf 53332287348821)) (node (lf 16980353213) (lf 7969759141945038684196) (lf 16980353213) (lf 16980353213))) (node (node (lf 14563942549) (lf 1080983770423492698) (lf 14563942549) (lf 14563942549)) (node (lf 68723570860061) (lf 117661971955796) (lf 68723570860061) (lf 68723570860061)) (node (lf 778331) (lf 1004406083345154104) (lf 778331) (lf 778331)) (node (lf 3375389) (lf 7969903264829696196658) (lf 3375389) (lf 3375389))) (node (node (lf 1564823) (lf 8265105194513416765456) (lf 1564823) (lf 1564823)) (node (lf 1035945575865442498) (lf 747672311309844488) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15503777959) (lf 936857580520210502) (lf 15503777959) (lf 15503777959)) (lf 3211601))) (node (node (node (lf 13355901063) (lf 1080953530431176720) (lf 13355901063) (lf 13355901063)) (node (lf 7315365933) (lf 9150548925446248644652) (lf 7315365933) (lf 7315365933)) (node (lf 8043744303020015894674) (lf 860290893927120932) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7986667575) (lf 909801898499457032) (lf 7986667575) (lf 7986667575))) (node (node (lf 14027071633) (lf 1080966176089964602) (lf 14027071633) (lf 14027071633)) (node (lf 135802102669491) (lf 136351925076026) (lf 135802102669491) (lf 135802102669491)) (node (lf 16711950553) (lf 860288695306485802) (lf 16711950553) (lf 16711950553)) (node (lf 2056383) (lf 846766897147379748) (lf 2056383) (lf 2056383))) (node (node (lf 6107144219) (lf 7600761199080276983824) (lf 6107144219) (lf 6107144219)) (node (lf 106115557073053) (lf 136354475212896) (lf 106115557073053) (lf 106115557073053)) (node (lf 123709890896033) (lf 1004423675531460664) (lf 123709890896033) (lf 123709890896033)) (node (lf 3326247) (lf 7969903268128231079992) (lf 3326247) (lf 3326247))) (node (node (lf 1843361) (lf 102265050841116) (lf 1843361) (lf 1843361)) (node (lf 14027415749) (lf 1004411577682149384) (lf 14027415749) (lf 14027415749)) (node (lf 68727060930605) (lf 1004421477716131914) (lf 68727060930605) (lf 68727060930605)) (lf 3277145)))) (node (node (node (node (lf 1204357) (lf 3260777) (lf 1204357) (lf 1204357)) (node (lf 12282355879) (lf 8265096193911231774748) (lf 12282355879) (lf 12282355879)) (node (lf 114912858267791) (lf 860278798225293332) (lf 114912858267791) (lf 114912858267791)) (node (lf 1974385) (lf 114362027966544) (lf 1974385) (lf 1974385))) (node (node (lf 11476787339) (lf 1080953531236483100) (lf 11476787339) (lf 11476787339)) (node (lf 4362461229) (lf 9150449847353957941294) (lf 4362461229) (lf 4362461229)) (node (lf 14295916741) (lf 990896932388569124) (lf 14295916741) (lf 14295916741)) (node (lf 1153058410315055288) (lf 7969822183543728963604) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10182981046450943836164) (lf 14631067738) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16711688377) (lf 7896134310629814681664) (lf 16711688377) (lf 16711688377)) (node (lf 53332555816989) (lf 860288695843356722) (lf 53332555816989) (lf 53332555816989)) (node (lf 17249050865) (lf 6936777503711955402790) (lf 17249050865) (lf 17249050865))) (node (node (lf 10478164998020239958036) (lf 102264245534736) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 869299194305118368) (lf 9298140914424935563348) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1990887) (lf 105015977803836) (lf 1990887) (lf 1990887)) (node (lf 3375425) (lf 936852083834486844) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630585349) (lf 3539321) (lf 4630585349) (lf 4630585349)) (node (lf 12349390984) (lf 8855220876281263800364) (lf 12349390984) (lf 12349390984)) (node (lf 1513271053890756686) (lf 882786897200971796) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 8255332435) (lf 122610042863704) (lf 8255332435) (lf 8255332435))) (node (node (lf 1286277) (lf 1116987276527599660) (lf 1286277) (lf 1286277)) (node (lf 133602945163411) (lf 105565330604086) (lf 133602945163411) (lf 133602945163411)) (node (lf 65426780905495) (lf 1004403883113906214) (lf 65426780905495) (lf 65426780905495)) (node (lf 16846119099) (lf 891794097328144404) (lf 16846119099) (lf 16846119099))) (node (node (lf 14429642899) (lf 981901280086278228) (lf 14429642899) (lf 14429642899)) (node (lf 9224227824150620029082) (lf 8855446067257749012544) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103053766813) (lf 1004418177570586674) (lf 139103053766813) (lf 139103053766813)) (node (lf 3350935) (lf 936842187961401386) (lf 3350935) (lf 3350935))) (node (node (lf 778263) (lf 117657408552976) (lf 778263) (lf 778263)) (node (lf 1459221259480481796) (lf 9298240000213807661152) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1876165) (lf 990899676537126980) (lf 1876165) (lf 1876165)) (node (lf 3293511) (lf 107759388131396) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1543577607) (lf 878297594512916496) (lf 1543577607) (lf 1543577607)) (node (lf 8633913991695816810658) (lf 123156845821996) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 102158438020456222141603906) (lf 122605479460884) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16980582613) (lf 738665112659066888) (lf 16980582613) (lf 16980582613))) (node (node (lf 11745222791) (lf 1135007172595253302) (lf 11745222791) (lf 11745222791)) (node (lf 4093943829) (lf 9150666024534118629430) (lf 4093943829) (lf 4093943829)) (node (lf 1549291054346977364) (lf 972882534013272102) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 1007727) (lf 6936804524210208047140) (lf 1007727) (lf 1007727))) (node (node (lf 14563942537) (lf 1080987066810892384) (lf 14563942537) (lf 14563942537)) (node (lf 35738221912093) (lf 136353669906516) (lf 35738221912093) (lf 35738221912093)) (node (lf 1827035) (lf 891813887665029176) (lf 1827035) (lf 1827035)) (node (lf 3522845) (lf 7969939293626715226162) (lf 3522845) (lf 3522845))) (node (node (lf 8191210140627507527822) (lf 9298167898639304491024) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8486466157489704943750) (lf 860285394489851912) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1621361843598311524) (lf 990900776048754758) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3162451))) (node (node (node (lf 1188959098322862084) (lf 878296495806578716) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12684992683) (lf 9150593961442522431532) (lf 12684992683) (lf 12684992683)) (node (lf 1744981) (lf 1004410480049553444) (lf 1744981) (lf 1744981)) (node (lf 16712130743) (lf 6789140490831622602772) (lf 16712130743) (lf 16712130743))) (node (node (lf 5570207763) (lf 12886237248) (lf 5570207763) (lf 5570207763)) (node (lf 9076653869361651925158) (lf 8265096210403906191418) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 51133398278171) (lf 882798991828877354) (lf 51133398278171) (lf 51133398278171)) (node (lf 1958111) (lf 882795693897973796) (lf 1958111) (lf 1958111))) (node (node (lf 10537361547) (lf 94567664025616) (lf 10537361547) (lf 10537361547)) (node (lf 864795044787617948) (lf 138555109113976) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 9445746397716005191840) (lf 101162318291000) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3326251) (lf 936849884811231288) (lf 3326251) (lf 3326251))) (node (node (lf 303139) (lf 105563585773596) (lf 303139) (lf 303139)) (node (lf 1810635) (lf 945830694914506760) (lf 1810635) (lf 1810635)) (node (lf 13429788193594314407980) (lf 111057654505546) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3277149)))) (node (node (node (node (lf 1204359) (lf 3195245) (lf 1204359) (lf 1204359)) (node (lf 15503646887) (lf 8265105201110486532124) (lf 15503646887) (lf 15503646887)) (node (lf 131405532717199) (lf 765693306889125908) (lf 131405532717199) (lf 131405532717199)) (node (lf 7584194665) (lf 1004421478253002834) (lf 7584194665) (lf 7584194665))) (node (node (lf 11611021451) (lf 1135014318951071772) (lf 11611021451) (lf 11611021451)) (node (lf 7583834159) (lf 119858445107246) (lf 7583834159) (lf 7583834159)) (node (lf 14832836821) (lf 90166933577764) (lf 14832836821) (lf 14832836821)) (node (lf 8389615707) (lf 7231970434992514236436) (lf 8389615707) (lf 8389615707))) (node (node (lf 14295474325) (lf 16107724912) (lf 14295474325) (lf 14295474325)) (node (lf 33539064487979) (lf 7896161332227578953792) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725987057749) (lf 846774592856358962) (lf 68725987057749) (lf 68725987057749)) (node (lf 17249018081) (lf 846767996659007526) (lf 17249018081) (lf 17249018081))) (node (node (lf 12684894365) (lf 8855274904083629555728) (lf 12684894365) (lf 12684894365)) (node (lf 1153027620231119008) (lf 9298276022413756923988) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1925315) (lf 891820484734795844) (lf 1925315) (lf 1925315)) (node (lf 3522881) (lf 990895279363031100) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1122437) (lf 3391869) (lf 1122437) (lf 1122437)) (node (lf 25841543503883) (lf 102266124582956) (lf 25841543503883) (lf 25841543503883)) (node (lf 14027448465) (lf 909808494965243924) (lf 14027448465) (lf 14027448465)) (node (lf 2056435) (lf 120953259155548) (lf 2056435) (lf 2056435))) (node (node (lf 1171471) (lf 13087653934) (lf 1171471) (lf 1171471)) (node (lf 1089971177395601554) (lf 9298023804341949300790) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 135804250415315) (lf 882810541465698342) (lf 135804250415315) (lf 135804250415315)) (node (lf 14020102025499227553884) (lf 81371109064724) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 10134659209) (lf 1135023665269669972) (lf 10134659209) (lf 10134659209)) (node (lf 4362575931) (lf 9298239982621621616704) (lf 4362575931) (lf 4362575931)) (node (lf 15101304989) (lf 990896933328093234) (lf 15101304989) (lf 15101304989)) (node (lf 3326217) (lf 6936804531906789441586) (lf 3326217) (lf 3326217))) (node (node (lf 1319055) (lf 136349106503696) (lf 1319055) (lf 1319055)) (node (lf 1630279) (lf 14966128703) (lf 1630279) (lf 1630279)) (node (lf 7986815079) (lf 122608700686404) (lf 7986815079) (lf 7986815079)) (node (lf 3244363) (lf 936859780147445834) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4765048839) (lf 878307490117713936) (lf 4765048839) (lf 4765048839)) (node (lf 1417261) (lf 7896161321232462676012) (lf 1417261) (lf 1417261)) (node (lf 102158438020456222074355730) (lf 860278799299035172) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 138555110080740) (lf 765686710691774472) (lf 138555110080740) (lf 138555110080740))) (node (node (lf 1187857) (lf 12483584058) (lf 1187857) (lf 1187857)) (node (lf 31339772796967) (lf 8043645209526441345082) (lf 31339772796967) (lf 31339772796967)) (node (lf 136903762043093) (lf 1004423674323501094) (lf 136903762043093) (lf 136903762043093)) (node (lf 2105595) (lf 828752498637864996) (lf 2105595) (lf 2105595))) (node (node (lf 972865490509791368) (lf 1117024659922944112) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 8389107741) (lf 131955757547606) (lf 8389107741) (lf 8389107741)) (node (lf 53332555800657) (lf 936849883938816056) (lf 53332555800657) (lf 53332555800657)) (node (lf 3178789) (lf 7674692312553558081592) (lf 3178789) (lf 3178789))) (node (node (lf 4362346513) (lf 7600842270470639566876) (lf 4362346513) (lf 4362346513)) (node (lf 12175256455500754599946) (lf 1004403881100640264) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7315742763) (lf 108864469827654) (lf 7315742763) (lf 7315742763)) (lf 3293523))) (node (node (node (lf 9731907719) (lf 878304192388087836) (lf 9731907719) (lf 9731907719)) (node (lf 3154468903) (lf 7822239238048180518958) (lf 3154468903) (lf 3154468903)) (node (lf 51132995625029) (lf 909832139095752740) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577781943) (lf 7969732111551181389844) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013707411) (lf 963877535526600768) (lf 12013707411) (lf 12013707411)) (node (lf 1515577) (lf 8855446063959214129210) (lf 1515577) (lf 1515577)) (node (lf 104576584825608357357961242) (lf 909820589593149482) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105473) (lf 7969903257133114802212) (lf 2105473) (lf 2105473))) (node (node (lf 14698111123) (lf 9150359758868735950864) (lf 14698111123) (lf 14698111123)) (node (lf 1135012671898615964) (lf 9298113889528636407886) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 876645) (lf 1004410481660166204) (lf 876645) (lf 876645)) (node (lf 3375413) (lf 7674728343549600366652) (lf 3375413) (lf 3375413))) (node (node (lf 1351843) (lf 9298023790048298139676) (lf 1351843) (lf 1351843)) (node (lf 1810629) (lf 1004421473286946824) (lf 1810629) (lf 1810629)) (node (lf 7584211023) (lf 122609103372362) (lf 7584211023) (lf 7584211023)) (lf 3440993))))))
set_option maxRecDepth 524288 in
private def p27125 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x40b6033902ca0870e0c821503b874640ea804c38f20113f6e29b8fda851f0e3c1474295871e0a52215c55b08550956101825484b3080c12c42578406095a283c5570a0d0fb61d683ec9faf08147eb44258ab61092211c55b084510a62ad842885ef0e3417b42fb871a0bea17ec38d05f911b61d7846c86770e2c19d433587160cd2199c38b06650896100822484b7080c12d42bb840a0aea15fc205057d11d61d7847488df0ebc23743d587560f52265c559099513262ac84c8898f156426342f5871a0bd217cc38d05f1199e06986668587081416142bd840a0af2160c20505810976101825c87a70eac1e943cf87560f3a1e8c3ab07a111ce1d784728987156426144c58ab213121ccc38907310e6e1c4839a872f0e241cb45778aaa15da7ecc6071fb1143e2ab850e8a17155c28545098aae1422286c5570a1915d62aa85748ae715542b945798aaa15e21ebc3ab07ad437618990dca17b0ebc85e50a584064292839c1e720e5403e2ac900ea07f081481f501b871a406a877c03b077143b62cb865ea1d71e243f4c8050fd11e1e4198786a1d3182431450e783d603c2872c1e70739438e0f6839ca1c31bf414581d687af01c42e783d6a1bf035c069802e87730e841dc50dd871a19dc09882f8a1b715343898564918306044604471875e11c286cc38f019e402286bc1dd100e064c3abc7a10ead43560b986a5089e13fa869c1eb02b9434635683348ad315342b443bd808a0ef2867c5590aaa13c2866c6050c06169a865c38d02620bd2864c7ff106320cc41844718c9a042c238433787160cda3bbc7950eed431e0e181d102b9431685b90c383ca07140d450c1820211ca85fc6e30da142f62ab855908d942ee2e685c90df942e61238334a16f07940ae50b5875e040423850b38d5a0cda785c48b09063c2a820c717208142c61d78470a15f170402d85d700f642b640c873d8ff21cf2855c1eb02c942a609882fa86730e2c19c50a787161ab419c50a58bd6026c12d50a38e021b0a149c38f052542861c481e7072d083e0ff85b9041d427e2d685d6a13b0a3c84dc6110c1a169a26cc4b109b10ed61d083b4873f1c9c1cf50998b5a0ee284bc1ff044e0be41125095954a2c4414e89bea1271ba436f8696a12304cc263508f871618fc321833aa11b06ec0e2815ea11707ec0468244a11307fc13c9082877716c41dd47ab8ff21eaa843c1bb038a0592842c5b90cbd420e024820ea1031b3c83fc49f0cc11d363ca874ca0fb04540c9507b89aa159283cc3890e4e07d41cd50778e361b4283ac72703ea0e72839c37320e31c6c1ce506f8e0e0e52836c54d0e1e10d42b3506b83e20e72834c3a10b620eda833c6a70e2a1bf2832c3ab0ab615641eb506383e6413a0b3c72702cd15ee046824282cf15540fa857a82c7058c0de8166a0c3042c23a42e7870a0b9a82fc037076e01de03b905d8e721e9282dc037076d0ade0178135056e0be282cc02f02ea075a3bcc8490ef1415e2a68567032241563fe875190821d42829c13302c91a9e35486a70b4d41460f8904f819e03c2826c5e30c29412e1c48721061a0e7a824c389073d109e2ad80db084d411e3ce8803900a200a822c04701f600ba821c6a502e60ca2820c6030df940fe326810b057d40f631e85a70ce6198a815c589205617e281dc5c500be0f1a81cc079206f1d8439cc83b0e7140d6304862ca067016c03d472d8f4a016c396873900f540c680f87629043014c03d472f8e5e20842fa502f8e561e8a816c5910b160f4a815c81d10722022814c61d204f17742fa474b83da0582398c7a90e621d2c08b5025817a06640ce81d6a0470edc2fc90218f4e407e4168820a03b187c2ea47338b5216e42db8edb1ed20e8401e901d0eca1ccc3d583b6a03b16e476d85b71ed200f42d482090b723b6c1368f7aa0371a0409e82f8a027024480947bb8f7620e43d150198f4e1cbc41090178c3e17d280ac7bb10721d7a809c08f2023052c09f81d6a01f1a0409e84c6a01b209c3a5500b837e06f414986f105f540263048292a00f1aac2855005812602f22fdc5550af517de2fd857f0bed18c60a081d68c5718ac3718630a00717742fc40fb81fa03ec0eb4ffd8b863ffc2eb87699ffa1da2213c613084d0a461c78290a003156c309842a9fab08147ea4fef8012000c7f7476f8ab6109a39bc7370edd1ede3fc87b68f5f20e43dd472b8e561eba7ffc0070002170c1094ffd907220423b8c8390ee13fee3d887bc9ff3001c00185df04853fde09981d69e5b177c2ee8f2c8fbb1cc43ee4ff5801200047f9c5c10789204e39688128f631cb43d84ff18b763f8a7f7c5dd07c13fb63df882d0fb53fae3e187749fd31eec41c881c8ed720ec3b5428d871e0a323e1c7330f853f9e41c87689fcb0ea41de4fe383fe083a7f0c1010922048a3a1c8290e853f7e09b813b005d04d609c8135005d3f76097812d005d0e761c4839c9fb71aac0bd850a9fb3155c21e83e7084d3f5e07f82be810b0204042802e8ccf1b9c371824905211986333858f0cc13df631286231ef93f5607f8643057d3f4e0f2813102c908260fb82089fa308042cb82b50449230637386df049a0ce2438c6e70dbe05e419b485790ae230414e88709f9f188c3128fa090af0a7c15488569f9b1b9c3728fcb80d201b40eb4fc9808e048a7e3c1e30729) (q (ReplayFast.packedGroup 6 0x3f3414942e98cde04ac17451d783e2475618b91caa3a7148c0ca51d18f0e1e428e7c78f101d47362da83b8a3971c8482450458126080c8224b4b96962dca879c1dd02de145c8798564a39319ac8e1883510061fa42b481ad0971471e2f786c6a38b04f426551c38cd61a3a8e0c109020a075a8dfc38b02f2075a8dec17906713f4636f862c85e33f441784b4b885e2d2a8ddc9bf23762dca8c3c12b230d46ee21a8b6ea3731e3c3cc5167a2ce0eda8a5c36d229546de2a386d0a36b05e485949938602264a8d9c6430cc546c60a98234a0fb05bc28d907ca29f05e48a751af825619bc0dc878905cd46b606b8223052546ae08d8121005d46a601f80bca34f118426351a580b20852233c467095946263099188a3470a348d0c1cd05f9467e20687c98f9220028cec2b12085466e1588328a33303fc15d5197827a13228cac1330991464e2b29191a0be1b0a8c7c78b0db9463686f8292a3170ebc1d68508a313036c1495025825e04b405b9024a30f19bc1735057a0ae05940b181211fb9415e04180871fba415c017518587ce45fa8c1c12b0cde41028c0c4e1099145fe36f86e30a1a45f60e3876ea2db0c248b6517b8eaa06528bcc8450329426629c9098a2ef011c05e51758fe20652878c52321e145b682486e30dc245b28b9c249052145c60e3850ca2df0c3c8b5c217051e0a34378916aa2db085c149916b839a0bea8b4c5cf00e20f52898c36322614276123816b81b64272088c11102d5459e2eb916590261e928b1c42d0c5545861278338a2bf0104031802ea2bb417c2b2515b838e03c287dc6ab21f545662558fe4a2af16342ce8662a2a309348a851558eaa1e72871c72521c5454e375910aa2a30acc017506b8e4a41aa8a7c247214d0cae0b6832aa29b05d40bb802e86570d3c195507183e241c2178c2f1057d452e0bc90a6a2931b8437486d0a28f1c5c31451458cf21bf28a1c6010819191e32386fca2830134107513f809a3f8a89ec5d72277204c3b051398f3a200c2b4512f82f244ba89bc5230e0a159a89ac72521d144ce38d90e2a263438c12386df0dc60ce40e3910aa25f091c885912d8dd60ce2195c6a1065544ae2db8fe49fef15647fb505b8e46416a894c8270f31449e08e8119005d3f667ec83e701b203542848467005d44962729052a24705ec87d51219026207a85cc7190a7a42e288fc4470c55447614682930c1a096a88dc7670f5944660e6815ca22f07bc2bb4135826a0bea88ac725220d444e35b850ea20f07b4883416b82d6064a055c0ab013e00ba884d109099544460ee90f2a21f04c417c510d888618aa358c72703ea441a15cc6b102fa0ae419d510b848e0a42884d03f06751fc63f8874ea20f0c5482448458eae2112882c2b305e9440e0df81cd02bd44060f78578a1ff14f42bc505b83d2416a87ec17b0a1943ee1f3850ca1f340c42fc506d83ba41b287bc1850d6e143287ac0cf052141b683690f3a0aa0652870c0cf215143568238566a17307cc222857889ff05bc34f844f09fd42a63048290a13b184c148509989d615da83dc7dd0f5141be0e68164a0bf209c3fe439f87120e7a82dc53f0af11d6e1db87ab0eb51d763bb875ca0af046c0b0406380c2018c0eb504183722032812c0a5005d408e38285230ac9402e304828e9fe71e4c4034fc782161934160484f8026007c091484d871e4382425c04720490ade1c682b690930e848114847871a42a2420c38f213920fe0ee905690770e8482f48398e1641ea419c54f21a920b601b90988d531aa4820482b871e42e2414c38120dd0eee1d083ba900b0e8482d457b8bc215ea3fcc1c120151f2e1d18ff2848307ec120424583f60912121c1fb04850f961d283e48acf15342b343c187460f021e3c3a3078d0ba61c282e8842b07e410a421383f2084a1f0c3a507c10bae1c282ea85cb0e14172432787060c9a142c38705091e861c08fc6872b0e041ca43b787420eda1d9c3a10765116e1d3845a87870e8c1e143c587460f121e4c3a30791115e1d3845688bf0e9c22f4459874e1162206c55308191e7e3d0879e8f271e843c9478b8f421e2a0dcc80503711d5640287548f2b20143e540118f2a00423b3c7950ecd1cfe3ca873e8fa71fe43e947df8ff21f7a3e4c8290f9118ee419863a8fc720cc3f1478190661e023f3c8330fcd209e420883e8fe721043f9478f90821e3a405c84910151cd642487348fe321243f847c790921f1a3c6c8490f191e0e42487828fef209c3fb47ef904e1fba3e8c82d0fa11efe41687be8fdb20ec3f647cf90761f3a3bec83b0ef9202641c88088e5320e439447d790721f5a36ec84f0db9203e42586dc901b213436e480b908e1b7231dc82b0c7516264058588901320242c4475d901e16223adc80d0b1106e63ae81b88eb31d6c0dc47358eb206e2008c73500211ca63948010a1e307742a685670ffa210441f86a10d850c961c1832486530e0c194432b87060caa27fc54f09fd12e62a884b88977154425d44118aa61042207c553081d0f7e1d283de87c70e941f143dd874a0f7222ec3a708b915962a685648ac315342b045638a9a158a86dc1e321b543461c590d0877b0ea41de50078aae401a1cfc1f5073d42fe37590bea123156484850b3871642ca860c3af2181420e0ff9082a0db0784836508b8bc2422a830c64d20c1) (ReplayFast.packedGroup 6 0x7041fd86271c2e03c47238c0b0c4a03844c84aa98a022b9c37c81d30dce07043148aa904522fac05980f104ae0fec6dd8cf50c3e099452c4aa98df21b9c314850115ce335c0e9838f0712327463c8c730c3e0fec1fa8429190a31fc20285dd15522c7414b926097d71be4373862915ce08a44cf861f17d626442ef85dd24a60fec1fa8de301c22fc24cfcdbb133e0fd46fa4beb95ce08a437c86e70c52335c2d5861f1322345c2fa881f1026493c1fd926b1b9a03845f54d17871e0e244e2c29905462a524cfc6f915ce335c0e983d908561b9c3148dbb1bb630141fd8e110c46101407089c49323089c1c68389135a2644924899f0602345a935c5c124d316ac80e52678b821752931c81f10261752930c5ab0b82187492fc5d5224217d2922c405138920861fd83f5190a31fc65185dd080a02343e58ffb07c114061d88ae7071a0e3c4108065045208942808c9d0b7a497c1db482187622b9c9228821180a49041db87a51026175430f8c0a9043498493183b1248a20143d288130f5a1cfc9338ae7071a0e3c93485d50b7a2084112526995ce335c30f8ddea4cf498493183b1248a20143d288130f5a1cfc1c7838900b6170403c85d524cb0a841548a8ea4c72b9c1d89245100a1e9c80f87ad0e7e1e8c3b88cd71bb6331c686805b03f601e40708e1107e6391c6fa85df04ca15ec15085f4a4c30ec45738cd70a02327463c8bc70b82201492fc7a51026175430f8ca2a4ab2b9c12f825704c23442919d249246630a41678d16a4670b5492a4bc1807248cc5e0525d8c8242c292dc03d006e2f1a92cc4a502c9495e12f826104ae33d292ac2c72492308a929ccf504ba368a03bc03700ee0ee2928d231041133be12f826104ae33ba3aec5e10eba422a91cc0372471267e1c5838d133e0ac44c8524f99ae36742e092450baa187c6e0524d8b72420a6a1d2491a85331e13a825787160e341c78257198e0952922d2451b7616c4723524b8e7a40ca922c5ab0b5a3702280c5010b5e16b463945019b7616d464e42c387160e3407f82c288db140423652438b3a197a91fd239077148f63208ce18202126c8584cdd84da08225ebccd707160e3c92192452492319c6a4803d17ae1654670820904be099c66e4ce18b8248f25ebc03d07160e341c78225003a01945eb923f0412097c1338ce0a4930e2c1c6838f248f0af415d8597003e0892922c38b071a4874691524387160e3490e8d28a483335c1c6838f0b7a1704112806517d548fe3b287ab100948d601a872c9b2f0e2c1c48209059e0b2c12f8c59246a365a12ec38b071e17ac04d825ca47b1d8491dc813203948e63d6873f00f548de2ef8808a46700d40198c10a4371f743da5037a06e01ea909d0370411339e2a980c90371338612a8cec99bb095c6764cd7871a0e3c666c5cf00e20892663c595003a089265cc5c107810f5603383d4995f02342f083e299530ffc0d44c5fa03e17ca60bc38b071e486a5e6c0510b763f92573ccc704be2b9c001921318be0e2c1c6827504f2339c6548cb90bbe2f3460b9199195e0c7c122877119c2207465a4cc795ce00c4909820f18bd2b9e5738c17198e2f3465c4cc7a426317c65fc5b9211132d62d59016979b0e2c1c682cd243a32ba573d21318be01342dc8fe315ce02ec5e64ae799ce484c62f85b908ee12ac65f83bb0f461e9c3b8901f21122b9a5e6cbcd063608dc18d86e70dea331a5e6d21318be0134091802519ce16e47f1838d0716466465786f90dce0e3c33086630b3a09746548ccd179a08b40a98cb519c218a466b861f0d122dca666d21318be339c377838b0df21b9c13c80b319721b4418f83fd199a18b431180e1133d331e0a9869695cf32e49098c5f009a16e47f1825f071a0e2c8cc8caf071209d4654831f0bbe422c1208cc7246e48cc66e86bd15ce0a7c2fb5233871a0e2c8cc8caf095248ca91bc6ef0dce0fdc36852338cc20c6c1628cb4a42748dc90f8caf058e32d41678c1702a22f3401a92330eca484c1045237a43e32bc1658cb9059e305c1c5838904be48d60d08376a467487c65782cf182e0b1c65a8151179a00d43d59233197e16d41db5233a43e32bc1678c17009f013c91052318eca1eac1db522f83463f22916c04b1fc948ae2e0805b078d427e2e0909ea45312f485a52278c7203e422d52258b6e128c1de52238082129489552218b6e456290fc38b071a487632182bca437024c12a52198956485e0278fe4a42b13340af52138b5e3382908c5b70779483e32090c0a41b0d54414520b86960d5456c5209868a04ac33782b106020b9c41492078f061e5a902d205240e2d1c21989baa40f10d421789b2a40b26f45a4843116d9480e01e911b8766446c10452018b2e0f4c23551ff84060804147446b88d6132a8fec71d0c51191e3258646a3f719b4158830305c91b1635086c4a2e700bc86f9172a3f307640ca51f78ca6196c84d51f585220a4c125821b0b4d11260f984490e4617ea8f9c1bf0edd450e0649142a3e304cc0af51ef8dc21bc431451ed8a2a1a7c38281dd226e0d7c8c8519f83c2030c8cf8568a0bb07b41cb43b580b200dc03d905d076947ae0c286b70a15464e3829192a3d3032c066802ea3cf1c7c8ee51e583de43fe38c90fea3c705b48f0c6a10651477e1b590a6a3bb07a42bb51db8e3e14e42bb51d98dc6))) (q (q (ReplayFast.packedGroup 6 0x2bf41658ada95fb308c16b8d1c93e32f4c4f884af243e11dc57e4bd7872a14043474bd3895e487c5e949f1895e487c4f88bd39a460b3c61a4a7f99ea09fc00349f194fe12bc90f89f095071a5484049f195fa27c4611848b150634fa4f8cafd17a60b3c4f88a83189d27c62428c4b13e20b1c61449f18b6a00f434a86610d72316413389f097a72f1c60e848b1506342257ecbc715fa30745e382cf19d92f1e13b8c1695fb2bf462c82cf1a912f0601e826722352b9e07c8ae6960316d401e820895fb099c57ac5b524052a0e1c5838915052b9e31c845c94ff12bc90f8a7f1a3a2b6e1678c2e94ff12bc90f8a7e957f487c1658d22950f0a841094a7f85960b5c6114a7b8d2a198a411c6950cc114063cf8836895f487c6338823095e140460849f18bbe2122280c2cd18dd12be90f8c73095e208c6378c6b18ce1bbc373838d07120554648850113e20d2c158833f15722afc25486d093e331cc637815519221404377838b0dce07040e489f1093612a42858c970aee047c53f86d114f529fe1c5838906aa0d7c4f64a7b95fa2c0428b89f493e331bc1c5838f07122a1c56d835306a227c452080af053a2662280c04708ee11ec24285009047487c63984af18d60e2c1c48a7b06ee06844118c1094f712bc6358a7b15ce304401d8a7f15e92b9e53d8ca30b62001c0a88bc724b6016491f482394f62b9c411838b07122bd460b837918c61ae465185b10bbe09942fc4af590460e2c1c4825f04ee328c63185b10bbe02ec1bd86b90bf12b9e01d8a7f8f560eec6514a7b94fe322c1c5838914f6325c541c1a70d9e0dea53fc48308f630440aa8c90895f0e2c1c484af14fe2a0c5738c8b090630440d0837a95cf2a0c53f838b071229ec1bd81a7192d2a0e5418c6694ff319c53f8a83858a31ba53fca83191629fc53dc48b090a3044648804714f52a0e23f8a7f8d9e325a280cc8b192e04042804a7b83423f82280c1a3024512be63384af1822001c16f838b071a0e3c1c482c518de06841bd837704ee318c13f8a7b14fe0c1c32b8a82895f0b2463342c384ea305a12ecfe70425012e2ef85f4806341ec22d400984fe0aaa003c04b0062001c00485af040e2f5c573404b87f62b9c025825f04ae00c45e0804b04c2001a025c03115ce012c00380090b5e140412e803504121d7c3b287610e561cf440984ae84bb09740038af5007200c4573838d071e35246058c5900ca0b0c2cb822495eb002428080070b5e08243b08813104114060188ae719ae2bd2257c5c100b6175403c843307890976018800715ce140412e826d095e2f4c2ef8bc097a700240188ae719ae498457a4bc1a49233b2280c03115ce335c2808af5a49234a2280c03100122b9c257850124c217749248d2c8a0309b400344af95ce00c4025d2491a6100c600380090b5e07dc01884af0a02012c1fd83f515ea0e8c2e082090ebe1d844098bc11552378c2ee88090c7238042db84971fc92f062808007006200242d782090ec2204c57a84af07f6208470b4af5895e0fd41fd85010062001c00485af15ce335c6ef8dcd1b8e18742ee89918bea26444124aa98b82267e30e85d49043170450844af8062001c00485af1042267c1048763203e12ba508c6250ba9267e4108031000e00242d78209000e00242d792309043001c573882104560b1c677482180622084573825f04ae001c00485af076e267c5e982671815267e3d6876715ce097c12b8031000e00242d78cd7246a33ec1338d9690432b9c92b80068a03001c13692548063001c01a803d0062081c1638501178248845f24501800e2b9c373838d0dea0e3c032822b044a3544919858b0b2e488c25586970cc512be00380090b5e370480b85df0bba494a004cae7001208ac6b88007058e350a004ce47000e2b9c004825f04ce1402004cc05104200246dd84af0f5a1d9c003803504110026004882115ce335c6ed8c05000e00d41d883fb07ea38446fa8405133e3434046826714220f824cfcae704ae02cc4cf4a11800e1f144c8c7670411208600385b31c8d140612b8d0c895f001c01a83b68013177c2ee8d0d04ba37d2003c9910a022b9c0038009095e00dc2d88c052482493412f827517a6187c2ef925e895f001c4c88ae719ae1be40e986e70382208425783f707ea0fcc2bc8da90852189c07892049043074c0e08dbb07f603c44cf44af8012001c4c88ae719ae284441084af1b3928466d184af87f612ba410c9910bba17040048501006216ac30f85d5102a407c2fa825f041d12be0e981c101e22faa228c4051fde3fec7fa4009800e2644280800115ce335c1c586f903a61b9c1c48c9d18f2496c639882107f60fd46318429190a189c63f825704ee187420280bb18de2bd458e83431421001e4c8850100062b9c66b838d071e01941148225193a31e42de800718e60fec1fa8c8518fe1774202926907c21efc40a400795ce08a44c88c9d0c3e16ac1c6838f00ca08942de859719ae31e428080090002001c01d8c110baa204440c88130e561eac1e383b3095e3384645845108fe162464b85dd07ee31fa4c8c5011946000c5738cd713220fec1fa8e171bf6391c6ef84051fea1ecc3df83e10bc2331c688499195ce08a46e08037181514065738cd70a022aa4651822913222f946ce8dbb249e492c40c499195ce08a437c81d30dce) (ReplayFast.packedGroup 6 0xf41dd87a30f4e1ebc3eb901f07c62b9c0468d471a1e190c07f82c1065a365435e82710bf126165968dbf07b6390422a8e2708fe269c6fc84f51c96177401d80f707761e8c3d687af0fae1d341f18ae708ba045c0468d470c66061c0c68d0f1b2a09dc196924d06ee0af4650830b05aa35d222ac3db1c82392c5968dbf0ab2155c1d790611a8e114c62b803b091603d41dd87ad0e9a045c0c682cf1b2a32fc6504453893611ba1edc3db08a6389a1edc3db08aa12a462b445587b6127c0878d1688a7124c1ed43e180ce41921edc3fd1c2a266c56e83db131a392c5968dbf0b62261422a84531a3a30241f087a307650f867258b2d1b7e16c44d38df90bba0e942ac855b0f5e0f842028ddd07ae019c672906503f216f44044d1d9c962cb46df85b1134e37e42ee83a50ab2156c01b88050f461ebc1f084051bba0f5c67281f900b21ca21edc99b134e37e42ad83db1681266e7258b2d1b7e16c44d38df90bba26144cd8c5708de389c227847b1c6e054c6048037100a1e8c3d687af0e7e0f8c005807a95bb156c2ab8b7b0aaa2e4437b86e51c2a189c56e4d17930a07440e18e3702be12c458b8ddc977f177427a83dc965b2cb47138baf892e33ea596c5b7165a38dc2518b89877a2e245d1d0c717271a548674b898b6e128c90b4b2d8b6e26140e881c3099a12c46ee8b172432057a58bc5590ab633b256ec42f172528862ab8b508933126423749a78ab2155c2ad89a71c4e288462b810108ea1674556c09507d928862ac8557075a269c71390611a8e03d42ad80951c960fdc1fa83ed1c8236fc2c6848b0b6200ec1dc87ad0e9a045c0c682cf155a36524d3c4b31a1e26142ab855b012a392c1fb83f507da177c7208dbf0b2a16342ce85b108fe269c5108c5701ee00ec1dc87ad0f4e1d3480f8117031a36548448ca105aa099c6ba85f90d2a1ae432f4a21930a156c2ab83f307ea02541f68595134e0fdc6df8e4b0b6216842ce858d0966343c2ef86f70dca189c70a83ad0dda054c604803720d21e9c80f8a210cca1ae436885f904ce2ab68448ca0944315542ad91ab00a6481406f883a943715542ab8a1b172e145c5cd4849853e2ab225ac5b1109112ce2ab855b013617ac1f6440b8d9e1522204c4b50966102c2049040939b007405e40c780a60f42062c0c5018e1ca24e1c5590aae33ba4d3c5590ab638dc25883cf1bb9261659689cd130a35d42aa85590aae39045108c57134e2e844e18a1f0a3a06345d68d950cb6422416a8ca0938715642ab8555134e2e844a189cd130a288462b8e4108ee061c05889c31c2a0fec1f98e4b1b7e37e401d85b1077213d43d68e270e9a418408b80f51a8d269e4e689851442315c72089a7030e273423b85550ab602c44e18e1508960fec1f986171c9636fc6fc803b0b620ee42ee87a30f5a1e9c3d7874d203e045c2f8800f0a2a0f8a4d3c9cd130a28848638c571c82269c6ba81d10de60b4c16a82c91b2a32846a386530086083c114836b05f60af2510ce410ab2155c08f8add1402145c5ad49a7934e15642ab8a2095bb35d425286e50aaa15640e186f30d2e2eac1839049165527364c286f70dca15542ac855715ba2cb472089cd17422e242378e2709ea11fc6fc8dbf07de2c5a5c4cc57218e122c9088dbe939b390437686e50ab2155c2ad8a930a2614845368b81143a02c44e684311c2a0fec6df86d11336068462b4b2d87fa1bdc3728b179c2a189c68b8d2895bb15645a74a938ab2155c28a851f171129b62ac8557171e144c5d34a21974e145c51049a78ab2155c28a8523143926164d3898493a3135c3f687a4938715542ad8559136e2d742188b42934f1bdc37286289337120c4c6ccfb1c4d26162ac8a6d16be0c545df8ba30e1e1bdc0ea85590a96155c2ad831b061e02cc4c282a105522a4c58b8b29165a2aec149910b0bfe19b41088baf15b926162ac8985053e269a4c2c6f703aa15642a585570ab6270c4e68985131a27442ff8293221619b4108899b175f47ec352918e974715542ac8ba316560aa405989ce9747156c2aa8559170617fc2ab8ba10dca070c2a5830b06320e741b18ad117560cf457d866d0e122e3635291cf233929b62aa855914da29ac5d482a5062a2caa536c5590aae34b45368ba31a3a38541fe8e4b1c8209b4289851519422e345d7865b210534762168d1c9a5b34b4152829b062a1bdc0ea855915260a4c1138e4b04da3282696c55914a5291e15382a9062a291a694c5550ab22d7268ece151a2f15642ad8d170ab22d7a68bc42f168534460f187130d3e14541aa920d22521b0a686c27f04253426080847488df15642ab846e99f7190485e446f820211ba677c3af20c12a1e2ea8a8700f133b603383d099c316b490146c78e0a1b1a2a0c7190a82477266bc5151429331e35b818506713276221905a992f07b418c9048991708040ff82309073153428f8839190b43243474c7f892e0ef263cc71d0d2d31ae18782fa98cf16b422586170766318e8b285d498b31a242eb4c4fa382123c8584c3580be084a617c78f065130a63a6811698471bc43134c1d88b600341e34c118d56141a605c5ab155244ec104415982b205240eb43c58b82016c1e24c058b8646925f8c5c10bad2fae17682be97cb1a048e24bd3849a06041994afda0f60ee256dc03d239927c6257921f13e2)) (q (ReplayFast.packedGroup 6 0x2f062de85c30b8201545f783e10b7e0b7c62e8a2b0afa371c6798ddb05a211dc2558d83144234a41968d75178233f22dfc5c30b8201545f78cc5097608a462e44bb85aa08ac67940558b86170425d805700aa365c2be85bf18ba0b3c5158d75009e34a45dec26d240516fe266807503a2070c2df82de8bf30b1c1648dcc89770154266807503a2070c0b28055099a01d40e881c3097616fe087815e897717042e185bd14563f541768dbe80af15642ad8d7080ab170c2e08d1700ae123c69f849f1942161423b8dd102aa306c07b8d091a5200dc2be83b90f461f5c22e84f708b61eb439f874d177a16fc2a58055022d015e2e085c31a2e37440aa8c1b1a1234a401b8bbd0b7e15f42c2854b19f634fc24180f707721e8c3d687d70e9a1cfc22d845d022e05bc02ac07d00f6076402b80550bf212ea6e8c5c10b86345c0e885590de6156c6798dd105be28ac62e84a5058e376c1eb82fb1bbb3f546594dd180ea34c2684c0750b82170c2de8d091ba233cc2518d311bb7170416f8a2b18ba0b1c1688d2b1842360a6e8cdd10b7a34242e085c309461a542db86630c8634ac1678c5d044e33126eac48319f634fa5dec5590ab62ef41eb8bba9ba305545154dcd85be31726e3cb17045633126dfcd09198936a60a88a2a9b47360c1eb8cbc9b3b1e9c80f85f09b2f17042e1847719f6365c69f847b1a51365e23b85c10b8633ec69f847907fe32826b8cd2b07ae32ca69fc5590ab633541eb8dd29a63043c8634bef8ab2156c5f783d717a134262ac855b079d33ce2ac855b1ab20f5c65b4cdd806a40da62ec5590ab634fa629c09304b1311622984a502aa359416382d11a6e362c610c0ff176b06847e44b9d9c1634c46ea4b3f83a21bcc7ea815105f52b5e23f8ad6967b2cf416382d11a412cf66a782cb1a352c0e39f87b895af11e46da4aaf96f6147c5c34aad89ea34c2515ca2b18b92aae17682bc942316bc5084a89807a0eda515ca8914552a2e2ab855b15592a262ee85df188212cc6104a2b87b60b7c60a8a2b189233ec24b8477187209b42d79019076528ae16f8c1507b61bdc372855713b230e41ff8c5307ea310427a83fb0c4e311430e8b6693b316bc01e83b70f5a1d9c66e42df87b60b7c02481fd183616e41ff8c390b5a31741fb83fd1882311430e8fe304be498c81441fd85be0f6c1fe86f70dca189c1fb89d90346350c02485550ab2155c2ad91410952048c12f80b30a92007c07f86b907a207f24ecc5ab0b5a0ffc6e241fd8aaa156c42483a7240a386c6f38d351ba217740fe86390b8240aa424c55b1c5638146f58dd30c3a10145a446fb8dee1b942aa85590aae156c5b08a0116862d6c5ae870b02de20fc216862713090e960fd85ab246d0b7e37686e505be32fc36842df93b20f6c37b86ed03aa1b942aa81cb0aae0e9416f8849228209d431482910672288411386fb1c8a33ac6cd8d151a9a09fc18f8a890a2a2a2a37dc1cb0dda0ce40ea86f705221bec6a08d931a16337c30f831f04fe2a3237dc1d50dee0a442aa85570d7a32f437d8cf290931b9413c81a1220e0dfa37dc27f0c3e2aac28a8aae85bf1bcc372914105be1a5c0a9884885bf074437986fb05f60f6c37b86ed0dca070c0e5827904ea18a482483391faa198425282df1af2353471e8d9b1a2a0e4c18f868915c90b7e0e186e520920b7c35e8d6f1c620e4c30f868916790b7e0e886f305f6353c6908cbd1b220b7c30f868915ad212611b86fb8452212437b86e5228216e437d81d503a21bcc34b84a50cca165c32182750522425c00f80bb1f9121260e881c324b219823aec2bf06750e964ec83db0dee1bb437281c3039618a48a0875d074a391413c82750c3e0e746c98339167e0cfc581475d8dee075437281c30aae2ed413c8275073a0a444248b34874b097c2ac85571456187c3128d751c3609e413a83f31b3634546ff8ab103f60e941d79061093234246a68dc50c660c7c2d6875c945715545db8a2b0a26047c5ce4a2b9ae228aa558cdff09ea38aa4ecd24d18a631741ed86f70dda075437281c304f209d40598c330da20a44314839d0d7a187c59f8ab1053a2762249c49319f536562dd804d22b135d62ac855b0b8617046874d718a2e2eda6a8cb1718f935262e180590425351e2d78208881706942aa85570952102a6a1c49508dd34fe2e185c1187b31841eb8c7c983715642ad85c30b82306c1eb8c3c94332e545cc8517143134c62ab855b080a2d12696c5550aae2da45b78b570a2e047c5044c1d8b0e160c60e4d298ab2156c2e185c11a3b330c1eb8da089f313ec27c904080ef016c2e085ad0aaa156c63380df00ed345e2ac855b19b60f5c6ea4d0f99d60f5c6f04d098ab2155c6844ca18ab2156c2e185c118af337c1eb8dd89813014c2ac855b07a12e8e0ad8d54965b16dc90b4ae78b6e0ef45d14add89ea2b9a510c643134f03fc160498d80863f8a4c2c5550ab22d742178b5e8bf31f9c3ac4455892211ba1ddc7bb07750f6e22a8e2707b639044d38df909ea2cb46df847f1c96266c5738d47130a315c7ea898d0bf232824cdc5dd0fb61f743df87a907c6000c1dd498d930a315c5968dbf07b6390422a8e2708fe269c6fc84f503a2070c379830f18d608a40b284a5144117e64c28c57165a36fc1ed8e4108aa389c23f89a71bf213d472585b10bba) (ReplayFast.packedGroup 6 0x369c046872900b6291c5f444b3807217e46d8826d04121d7c0fb84b31b4e177440486330c72349c31a82d71afd18d619682bd05da0b546aa461b80aa28ac0a98d0f17d1101e04584550be231dc02b861b145605546aa840708a2369c2598a8b19f217641339260880f302c1338271058e33e46bf84071a4d186e04584550be231dc02b803904da302a2f8c4a3093b16dc5c44499a42e28aa22ac2df15ce0172203c32d1441022e045840700761d1c2fc85ad07721e944098055203a38aa203c2df145611546228c8e8117022c2038499145605542528ca71af20b1c1688d4d1842366a24cc4070116015c2d6803b0e8e0ee402e8ca705aa1cb46bc822b181d101e04580570b5a017416f874700760ee43d6873f045240cc607408b880e022a22dc8090bb22a2a204c70b21e5101e0aa8a2b007616b43a383b90f4a204c2d68055203903160628c6905ae3482062c2cf059a31c2045c5ad00aa022c16f8747080d022e02b85ad00aa022c0628a2b080f00ec1dc923b0f490e963d28813155103162d680c507661eb439f8153179600dc81940c58b5a2ef2045c4770e8e11fc5158047011603146b782c705a2350462e8d92818b011c20581a318362cf2045c04718da326c20581a318e2048c16280ff18d1017602e8cdb01160b7c5158c6103a21bcc0aa8cb705f60b1c6ee408b80ba336c02b8747080e330c2d68cc507721eb439f83a5011618cc06286850cc616e463082d5081103162038cc30b5a1d1c02b8cc507721e94409909e81171d1c2038cc3198a16b41dc8d09074a1eb43a685550aae045c0c3808b018a152466f40c58d721d1c2038cc3198a16b41dc87a30f4e407c0458cdf018a1b3c6658cbd19d60d6c8014409996e056c8198bd0874b017466d808b093e337a062c057074601542598cad074a33aa045c74700ae101c6618cc50b5a0ee43d3901f0f5a1d343d187d70f5e031466a8d091776152c22d8ccb09ea116422e85870c6e0f8c1ee808b19d6045c0c584090c361aec2f8445b8e8e101c6618cc50b5a0ee43d3901f0f4a204c02a83f31516334467585d90b1a167430e85f10ba61ae4342865e880f0fec0628cd500ba336c203849d19be015c6688aad17dd101e3a380570ab60fec66883f5199610145a040c580ba17e466d405d80ae07440e184cd00ba330c062810f1746057a062c5590ab628ac24c83f519aa332c2588b43080a0fec668405d80ae01542d68cc500ba0b7c5158c6103ee03142298cd4818b0e8c258847b07721e8c39587d7183a0f1c404805b0c722f4459f8cb280bb33142d6805717760e8c02a85550ab2152c2ad874707721e8c3d687a90e561f5c3a687ef19e6337c684849319aa12c422d845912262d0c5ae83c70c6a1a8c062805d022e1364343816f03ba06e439a880d0ff6101c2b34d098ab2155c07b80f519aa33bc6594cf3998a015c2d6874707721eb43a687a30e5601542aa85590aae33cc5ad8b5d078e145c006811699e7331402b85ad0e8e0ee43d6874d0ab2155c2588cd5075e41846598cf3031a32f41678cbf18c133ce07a8116998b00ec01e82df18c1328600083b897df0fd46654ba380ae0fd466585590aae0ffc2db8cdf18fe328466a4a4785aa291c9128ba2948f0b545f78a47198608ac6aa4a47821e07440e181610b6e01145238fe4987b091c8ef4a4780ae0b3c16b8497094e30f4523822b1979291e32184970b6e015c37b86e50ab208ac187831b0112335415e865f09620dac31489b7148e2d7a61ecd411a6e12c461e83f51a5d30f62ac8557187932862588c3d89ea2d6a5f7c2d51ad608ac66d474780ae11dc3a38bef19f60b5c16a8ca11b62355461e847d02b636d2650c47719f6122424584831c3e388c6c58a831ac930f623b8cfb007216bc6d88be91afe120423e90af1b7236d4342908097df2fbc23b8cfb191e2b9c66a4bef8e8e120c63b8cc315cf08a41138d3094f716e453d474787fe11dc3a3810f15cd1d1e23b8cfb0e8e2f0624384811c3d1d1e711847d1c6112ee019903280af015c2d58d0887af043c063c1d10386485202bcd1d187a328402885bb1a7e11dc25d8bef05be00cc02a85590ab6128c2538d17018e0f5c6ec80570e8e204c11385d70d1233ca063c4bb17de347461e82df1a7e328425380510b7611dc0198cdf00ae1d1c39c8cc509762fbc68e8c3d05be00cc2ac855b018e01ea02bc057022e06347f182791781328665083a11a7e11dc6944d3f9a3a30f416f8d3f179a37546504d3f9a3a30f45e68ca1074234a625d8bef105a1e944098055203a342261ec5590ab630f268ec4bb17de01546848d0f806a16bc80e826d10361d9c6a34d098ab2156c6874cfd83a2070c0af4ca18ab2156c68e4c5d8342306e07f81228bf3123c67d405781ee03d42fc8d3f0c9a015a5e0c5590ab6368a2dec2d7145512ee58b8cc50b7a08a463e84bb1456087c1158fd519e60b1c02b44bb962e331411484bb18f917e62ac855701e603dc23a8d3e8b7f06848bb45bd87c233142df85bd00ae371c67983e1198a01542d784bb05a228ac6c180ff0bf206846d08fc9007a129468b868922cd17e637286f3244a16dc2558697236516f61f08cc50b7a33cc11482c718f916f61f08cc50b7a16fe1148c7c8b7b0b3c6d440558b7a170c2e0805517de0f842df8a2b1782015c2fc815119e5)))) (q (q (q (ReplayFast.packedGroup 6 0x389a7e8d107161d3bee14d82a70b52162c119841513060a9c768c2891ca20fec7688e2b9c563be276ec2a7054a2682768c61f04ca3b42705c0d31c151da62e18d490ed21752728ce5904ca3942766c6e3220d2c7658e8431166d3af678382651d99321664285689d7719b441c4e57937a0a6455147538f021d4a4e2c71321e5261e4e289ad052e261a725c9bd05462c3a70bc61f1f61385670a86250c463afa70acebd0c3e3aea708c7010d1d28e651c8a58939b004c4e64d7587f603c251cc5b91aea1b8c88382310472384437186f10112385430982171c2e28e44bf84ef0d2d391e19684b29c83066c05e47b78eda1edc81d4d75862a35d2713ce410c46389a720cf130c4a3c1a6bac5b912ea02246ba4e3182b605142644d7592ea35d430f8e571c6208ca71bc1e31bc138c606f85b70c3e16a47188ef6882b105403883d29c63187c521829f1466184c10c8ae7149a3bea6bac975046635d472c80df0b52290c14f8a330c2608645738e2b949a3bf270bd2050896385c713c61f1e09385e902844b1e0d385604489729c233b7c30f8edc878f1cac1e34a47888a418a51cc303060e28e24bac975055225da4baca4712e9382e049828c9c0325e41548a449bf7379c6fcc6151beb03448734de7819e439a6f1d0db208e1e826f0c71322721e826efd0ad00f137760f89048949b016c41d497f949a0aa44bf475d804a02443ae4ddb804a02f2518ca33053e290a4b9c97305420a7c4ba497394620aa44b94dd581620dfa6e8c21718d537360c2850e9b8f43242b44dbf819e0a3251bc29d146d368e1ae8b1295330d7454c4da194860d5452e4d9782060afa6c1c62514b135d62db8ef89ae3019c1e94d6f8b86175440888191fce1eac7ff83b69ac3318c1db4d3f887e1852698c41515cd34b623b86609a53170c2ea4a8780b21e8c3d687a51fce1cfc4098a86989f16b48b345f98bf2313a274c4e923b534768ff91729a2f426c8fa4d0f8aa246ba684c4d3239133ce3758fd0856f168c15b499f8b56267a41cc701107133ae00f920099cf10c48cf42f180da0bc2672c703238d337e0ee91d299b70d2c878480d83ba20321d1c51707452a4e2d690ee94db2a4c5364cd58b5640a2668c38719cd332e06b91d8998b0da489744ff8a3613fa544c5b515112aa63929048827304e45544cc3806a351a635c13118d531fe2db8c7e88d719e42354cbd869e478a248c491245132de1b5914e9967077489b4cad8a6643ea64bc1ef2249319e29a9122905b0e84416457b83f615ea3d0c7130f4115e621d857883fb043c0fe4c458936483a610c5571fb5017602e8ce4983b0dfc0bc833a97ff16b44024bef8b7642225e8c0fb02452eae34091969073135441c45318a622eaa5dec66d05cd2eee049808f05212ec62b387c9081d2eae2308b8897471c5434b4b9d96ca26e42188b44971305ec28541e983d215d25c2c06f07a12d2e00f813724012cfe2f183ec95cf171c1e94ad78df21bc42ac813b09922ab603581d69553087417d4a47854e0aa452149858b86084a489c55b01a2075a424c12b0cde0c0415884b921d6461a406c5170ac9022e269808a8eb715342a88baa8e8f0ac416d47358c5e08cc30282248df70dc483846bb8c16169a2bcc52907ce46142bc81bb037e1434351c6eb0edd189e06184330bfe103a0fac1f50e4e15da259c09304b5101e3908c968737079c1cd43a382de0e8a1d2c1dd03250e8e0ee819481171c2c8e140778aaa155c5b28a030a462daa018c031175e015c1ff807707ea1bdc37285590ab60fec313808b1c1e388c6f98e450c3a10142588b848117022c37b86e50c4e0efc2ac855b109212c427a8b43130a379a045c5590aae022c2588b5a81171bdc37286270aaa155c7158e050c3a157c5d84077811600c41ff8e3107ea37bc5d78e1f09ea015c1df83f51bde0fec5ce40318116015c1d18055080e16b425982df1456114c1d28031192a38f470f8d3d03ee00f431c875b0bb217745458dee80630e942598a2b08a6022c20382df1456015c1d1807702a21a8c6348c8f0d7612c431c80f908f600c2351c5ad007a0edc3d187ad0f4a1f5c39f8813213e1a8c8198bf917b612c491346a38d0a28ac24286a309a2068c37d46bb9796323c23d882c8d4711ec2428e22874b12cc51584530116015c16f840700ba3f5417680778de61b9434b85ad0d46325471e8e1f007a01dc70583a520d101de02a85550ab60ff47188ad700ee319c0768bfe8d4715642ab86a30d761a246b284b107e60ff45ad8d5d09ea35ba35dc5550ab22d845b784b1099e34b41fe8e228d471bdc37285550ab2156c31386a30d122d845b78b4b09623812351c6f70dca189c2ac8d651af23584258861d16bd12ce04584b3021e01740e881c304560582343c0f701ea34da31ac5590aae11d632084748c37190c5f544b3821e022c67e4407811607440e18407021e057c203805d0452291c63b4407811636d402b82df145631dc2298db10962101c2548db90aaa15642ab8b5d16b6157c27a8dad07e6369a203c5af1b6a015c2aa8559080e2fa401a8b5d169e135485744079b6a1b942ac86f302a21a5c6aa868916c1022e04585f1080e371222ac6430cbd101e04584550be231dc2d781f70bf236c402e8057074601542038dad0c3603dc01c826d04121d7c2598cf907e6) (ReplayFast.packedGroup 6 0x4ea39ac07d0e6a435289cc26d1e551cd6371807d0c1207ac1878089088e420c39a4dcd8376456a480c1c7067523761d783ad1202373446e5137a3a20c920c9c69f0a3a05bc0c9512f8a5a47aa79ec5231e7a337a3a9c16d022a1d1c3a9818e949707740b68a4b1fe60c92892c0492009448e1328ec69217242c1528960a23b080c1008205234528c60f79098827728c488f813aa237181430386f112ea04cc27090cf0992433401083d2a0c704c41879062a2230224098830f215543c607f922e827704ec8789054a1f7076c1a98394a0ab415452150f1a22a28c286ac08921a928c65188a58a10342040b150ef840207fc1174de38a3e378a736c3071cd9428e0ed8359105214062808e10908b08c44c682368c2b165c2ce86148327064c42290a2a1d72b9c26550db86a621da86bc1cd01e140ae292902aa0b31c0482c50d5a10608e2840c13309e128c609d8ecd1461418e0ae913f047141660ee8e5aa08f080410282f68bcb17946294e5b86be148c823856492ff154427f869f0fe6203a35dc60f0d7525d62709080827704ec3048a58827704ec4bf89749c033f7482c497f888a022483149758dc6441c4ba497d843201ca454c30112f904ee09d8a5690ab420c119413b9d9a1be437b870f027625d4067909f10aa07ac044831b115a02c405080ad13b63f740eb90ab02ba05a4276810f14a2148441f413b9d9a04ec42a88a914b6134c52948559d9a396a231c66d060a1a3a09dcecd0c1a1844309807d0de24354231909f10aa133452d84d50275118e266860d0c2201f4378897f08c613548408e00a1ab3b3472d8ecd11531c3c3788a4314b6078c6e88a4b14761ffc336830510621a3a42ac5a702660ebc1d584ca88c7215415488a71152169a09dca5108c6131c261813b07a5433e1d783ab09851fe6184916d042e1fe2527ca57085e293a459c8b11166169a174c21105d1427e10182011b7d42062319090a0d31b3c330485590aa214c2d34f399e720a5c8404f39951e0a644d04ebd9e723af2832c31b18f141568348a3280fb419403e9055213e432614c8297134142be06e81d6a0b71c2c82d50ad83ba25aa84fc07d20aa290c834c29d12ed01f603e911f20d2415403e90978c1242064c182a3151d41a603e86091465123608a848ca0cb447c03e50618266460282fc13309c2469a82dd0470ac1415688a807ca08f1ffc3fe8831104e1a3c81cc6d52145158e88885629fb7025c12c4f3984da3ce279dcf3b1fb540de34f816f20571b0c42281929e733ce41308f06a0531a84193473581e2033439a4f3b84c209b479d4de386aa378a80ed08b0509406620a8d710465405e29b90fc971b153c5c64fc38e1615a209ec13d05f91b1e8ae86c6897304ac25c4ce586b633927dece0b22392e361c28b8c9f77435c2b34fb9842e08c279ed0550ac93cd603384249e670a6c15389828f6f1edc61a4f318e0a147c2b24e5f8a460d646f14e5b94ae10bc5188613149d37ee286850702fe42c26fcc3511c6d34fe38990d50f41292e387856894731c3c2b04a3789d614ec2bb497d86a638da4b9c98712e625f451b8a4a8e5b28c452c407d9cbe022451c8df91a7e081c72f823304da09846fd861301be16a410882190512396c5738f3d006a3cd403e873f10361cb49334e75807a0ee2739c05b1ce3377c933472d8c2609841368207042208ac10c82891cb6405c5738f3d1e6a00d41fd872d17fe3cc26fcce5f011237e2737c10703ad37e66fc8a589bf7081c11c4df99bf610b46fc4e6d86a6378a69fc58d1bf6162c69f8e5e9bf737ec72f4e6b8b8a0f2272ec18502fa11ca6fcca391bf2397a6fdc58d0b1637ea6fcc58d0b1637e413e86151beb10fc6fa4df9840e08cc06f858d0b1637e469f83f30b16105410885a9051239b430f8e711cba39bc2bd87710ebe082401e83fb1cd539c601a82090ebe1d943b8873d00f2016c799857b1f7139b61f985a91ce6396c738857b0ee21d7c104803d0b6e39b2739c03504121d7c3b287710e7a01e402d8f350af63eea6fcc0df0b1a162c6fc8207046616a4309821915ce39d430f8e729ceb3f0c73a8fbd006a330c02d90389f7f03844de4ecb9d963f9c40892669e6f04f417d425d84ba1d7a72fcecd1fa1396e72f82891cb539ce13e8207046639cc14480351e6e08243af87710af63efc1fa8fff1f5d405e11982891e72189479e4fff807a494262fcc5f0ec53fee2ef85f51ff3207441287710ece3fe41044fd19c963f4261ac5c518693f464ba8a588efb1df43b082089efb076c1ac88289eef00e41044ce58a4632cc82f8ce4832f148c6599055032d3dd63828cda892b12549174efb87a6035c1464edd80020eda768c3031311261e4c382a5054e0a6c4c04a4d9efa3ddc30f8f74947329340448a389d97017c4c24a3994721b8c8838e4b9dba392a720c0911c813b2620f84009ca312cc1b290049c573fec6f3c2a505362a3a526cefb0b7228e476886e3149a2a8c14b8fd0949b162c1198de7082a037c2d482891ca20fec71582651d9229347654de79da216342c58de70c2a034407881f11ff72a8c14b8b0e9da3389c2c6858b1a7e162c7138233082a037c2d48ed09feb061419d4e2b87f638aa77dc5b914723fd477d89bc9feb3b342dc8a3905463bec5874fdb9e2209947674f0f9e1e187c7884efb9df6)) (q (ReplayFast.packedGroup 6 0x16d46174a3783de28da5a5c67916953c4e355901692eb19e44ba4e5b8d023cda235c13708d5371e1b691b489f3153c27c4b61a3163f6255dcdc715762dbc2678b609beb2db45b38517140d3786076862a9577371c26a8aba9b8f2d4c5ab84d3169d2b9e0338ae693f32c8c4fc85171641293e5278a5899b7080c0ff827a990b3f748694c2f8b6216b47894aff8b5e16cc2da8fb695c71e8c3d783e28ac707742b14abb89a22d72489cdf91b9a03c44898882956b13c409984ca954b3f740b24aa383ba44fa3e4c7c922852a465b98305158927fe840815c93d719b417249e382de05b455a49df872623ea0c7c755031d26561f384249313091c0bc83690671260e123836b04f526066598ff3065525c6105896f810e08e24b5c66d06062b4c3c9c70b1909022e38584d31b8e022a3bcc77917791e2e3718a308dbb0e0c336830305621b743c5879312d32ef40d8c1b10651217e26a851f2325201e2188b048f1f1e3c65e421580be0852400c35515c51e161ba86eb0dc646da3bccc2f0f090a164c1862b08860a123a1c349069627fa142c2850e861b8c88391648e8737d414289ba8d1f1d3440d419386be064a302c4e502c10ab681c8e10850b1b8c8838415017610544c18285154a181420a8983050a458c3478c8b03c22a9438586f10ad2200440387430f3e1de40728075047225bc105820d055a029c42f8969056e4604866496986062ada42fc55d15750ab618382ac8ef3181c06180c11522277c18390fa8d1f0a144c18aa5082a02ec3478605899a181c30286f10c56446c1069019232a2bfc14e8ad28d1f0c3c17f81e10e161bac37185690ffe20c43bc862b07fa1b4419e8e370d1e19b455b477985fe157455d82ad83c20a744f18de0850b260c8b18983154a37d420a8779082a02ec1568c8b130618143018aa51bea10543788285041a18ac8cb870b12d2264c887830712d6217c4d885a719b60ad44ca496f930610548cb862a850b37d45528285060e2682142c2ad0462260c3038211082a37d4552870b22aa17f414289a0855b260c8b18983154a37d420a82ad0ef3134c3bc820d22b91de626686070c0a1bc44db862b20324652156c41501760c3c17f8983154a37d420a89690c561de48cb82ac8ef3181c30286f10e6a1de24b4d1550e1625a44d88e5b12d51de618789eb13410ab638591550ad21fec3e387790ffe1e1c303861704be17f41198211050a260415689a313121dec064840d23f61dc480e496992e23782142c569100e1e7c3fd877921f637844b4896f01920cf4142823b04f5260e4c186e3220e2a8a4c1cdf50dc6441c4c14ae386962b8a8cbc6eb0dc609e41fe86d0a31f08e4118808304492a966fa89bf0dc6441c5524ed1a3ca19824c9c9931da226ba4c9c30713253ffe2da8ffe9cd7017c7354bb18e0a2ec283bc37120ed25c61aa835312e1460645f829d11f545ce3868709135945b6437829f10b9459e0f785fa82cf07d41fe8166a2cb2c3414e8aa0a23713548b2829d15a6446c583516589aa2bfc88d8a9aa2bb134c26a89b7223626d2552cb11053a2a928adc983154749945514983937a268414f8982a2b3484c03d515583c642b28a7caa1053a26ea551caa3053a2c3a89fc16d0ac544ee1a48ae4a1af0d2456c4e6f8df21bdc0818e6e8e231c441ca50d58e1a0e52864cf970c3e3e5284bc643057d27ee068842493e727cc571834913f542160668072a0c73dec30f8f789c63119426345c78b8e0f3a15bc139056d27d619f835306aa27d26fcc1bd21ad37d605984149bcf2484675c91d09a62452563c307158d3396386871116e52ede5848b1109a22c1a57fc4d3153927ae38681e30ad21ffc41882ff1bc2470c347866d06a627aa513c0ff144d2b4e2698b08832f07740cb4abb93ee2c4c82c8b0c944f289c8f44a9786a6282a523c1db06a643ec8aa818e944f168c15f49f386a60cfc4f949e386a60d544f146158df21bac37b86e30c29242e19d837a921323ec1a9888691ff190c84248dd8122023c0eb488380d60f4a42ac2b1230d1cd66b88e30813302640eb44158e6a04ec37191071c9610540448a4700fa02240f5841520c6111437c86eb0dee1b8c84180f10466033430ad0bb04491056441807d02761cd430a82a50112427c3788dd10c2602c442a80ad01420a2410c841512b22b4c513909b1fba00bc47f81db057233ac5db8aff24122ea220ac089019e439c3088855082a10b437888dd21aa0bfc6fc48dd899a46545b984d316bd220e09d87350dc6441c7154615811207ac03e906311ba022430a88830e6a1b8c883813b019e439c21680b1161e27dc6728b128c2b01f439a8883011237d430a865e9107425c39a86e3220e04ec03e888312162a5c48488ff819e0224873909b0dc6441c37580b110aa0ff405080ad05120864368802f05720dda441c88311bb1b8c8838b0c910701f46f390832192427c371910711fe237455d866b110523fe26a84d3163e23fc8fb50c98112033c87386110c2604cc37890190996465432084e10cc5237633688838e1601f4067808921ce420c84f86e3220e04ec37580b121aa21541fe82ff05121b4479d837709e21a3c18e91f7106a237444188031019379e84b813b0e6a1b8c8838de71529425e37191070e6a04ec13e8e2a8e6b1cd437191070276425c37191072192) (ReplayFast.packedGroup 6 0x6bc3698551174e2ca45d2834517ae15442a785ef1651107608283eb0e4e1c6438f83cb0c861b8436c854f035e1b4c2a8842d083a2e9c5948ba5238214441a285370bdf0bfc182910f159d0d162a78551067a0d641a28a1d10e22be229bc6c32252435220ec1050c821b8484843eb8a9a0fac1e5c641020a1b8c36f842d07ce0696211841d0edd041629b83cb034a04142a6854b8a5a2d4a29bc1a5241d0f2e2a683cb034a0fae2a78b6487970f2c0d281050a9a10b41f3917d08c22d4a1e5c3cb020a06942a685511716153c5d0842d07ce45f424b8400879706942a8854d020a2e2c2a7852d174106962bc81a50a7204148fa41a5885a4402082c42d034a4404082853d03490d8618290a2820b11dc08286850cc10696082868508ee19842a7854d0aa20d845d0842d0a66153c2a6855117421aac23b83e71bf619048be410586c211dc36c854f0a9606cc0d786d30aa215341e58ba1128625043ad8105143e04540d2833d20562eb435591c70c9e195436785ef1bf648f41f58bb90a6d17be35591c70c9e195436790071bf607241f58537a07a1bf20d2c3cb0aa20d842a68105143e04543ad8477034a30c429b90dd01fe3f2229bc54f0a9a15445d08ad11faa347c1588afb030a1adc19b446986320e620d2c35f06a62eb4595864f0caa3f641cc410587960d842a8854d0a9611dc2a78ba1128625043ad81e508d22eb40bd81050a6e17bc33281a506aa2cac18c839a8bdf15442a686430c7e437419b8ad115f60d2c1588d1e8a6f11dc1b083cb0a9a15442a5854f1742250c4a0875b03ca11a4082833d034a199431f854d0aa20f2c1b0854f18ce2e820d2c5510a9a10b42db81a51fe62ea431184219c52120c6e1410583ca153c2a68551174205ec3ad854b085a190423890b10cca4374082858d1fe62ea421086b7066e0cec8df836901b63f6a234c17b0d56471c32a8f13184214dc1f5923d207a06a437e908907ea465a0d2c5510a9a10b42db8ff31752188c6e18c5b1b3248f40d28e2908fe390a210c5510a9a2bec56882bd0562351430e8d4a883748b420043cb8af20d842a78551085a48621b0c3610a9e15345b2841b037e10b427285fa86c3106c0e9854b06c218f40e681c708ee10b41f38cad08460eac1e58d2d09ce19d437e84c70d66140c860840080972074025441f8b7216dc30e877d1b790d8620d81cd0de2108426484e70de2106c0e68421099611a41d7842d083e45c426486070dd6036406a81bf038e11dc2a6857918ce32b487c802f0172011c01f8b6d16e2281452b89ff0bde0d845418d988837246c21692230d46246c4ca84bd085a459c20d917d0a6641fa8b3c4e70d4526562168994a1f3164c2d2865ca18316dc7f280190b4d246e35184e5241d10a630783cb08511a8e351854f0a9a10b48b38b648f9b11dc6e18e3b091211ec62d90c11c511a8e21692230d460f9c3e646a3885a1a8c32086f1219e182c307891b0b4d1f362db85b90f9a1df46d290f91b791df68e991db1bee320430e877ca3a71ebc3d187bd0f9e474c5448c9e8f9b16e46fe87cd1c911a8e3789221098e106c351491b8a9a15e448d417f82fe00ba351c1c5039a1a8c287522387ce1dba20ec1c7083a143a910c4c5098607343788428a433405c5d245738e3214f42b952158a7247028b8c423084a1bac8b8517d8a0e1424375917ca227061488952138a66141a357c6af0d66169a907c54f0a9a2d92316c7170c5943e630e90f88007154c2a780028f9b1f3465252038e3e15ca900c5530a9e02342f083e4a1f3154c2a691db086e1f3c3de4ff38aa615442a68b830eb628463038ff290331fbc40b47d38bbe43e23e6c5530a9e153431284370f9a1f4c3d7881907ba160c50851d38aa615348e940038f661cac3df87a307be000c1db51f782a631528fac54f16a147ce0a98c3aa3cb15442a6847d09ae47643eb87eaa3c7023c8eec0950edd476e2a9854f0bba0f723eac0790e7e1f5265cc5530aa232e283dd07b23b3153c2a880f708b1474e30e8436a39f040401751cd80b60f0a3bec5530a9a1df2855c71b073101fe03f90aaa393016491c4ff180a23fc28b2c4e722c934fe0f18d3ea38f193c32a86baa38b0e3433b86fca36f01c48db51c3a3e615d28e0c1ef0ae93f2e7e58224a36f173c1e947d1875e119486f46498fa20a3a323c6470579191632486450df91f46069825a8efb2a243e8843685571df415547d18fa21e9a8dac4430c5d18f631f863d0df946be2dc8664a3231ab419d5035a3720c9a6b5c71d20691586382851f0d4246442b04d679ad6359c0eb46718ce619c42d351a58626211a8d1c31b0461467e33b8dd0a32f1bbc4f881a303421b428b2c675099144fe905913e8b8f45a414986130b8d457638f84ef0aed05de08e8119071e437c0eb8177224d45568ff802f21be0194149429584020a524bec08312f911d623a84aca2870c3c7e9513f96260cfc578511b82620572840c5970cc5368e1d683a90801327635880bb016232747e84da19b4222ae1a88da2910722ac456802e8ef3165c44141ad936a2d541548b06835706b40d5877883631e6c3cb87870f1a06c4173503986e244ca80ec6eb0dbe18a280cc03107b5405e0f784ef0e3e17ea7f9c71d0c5d3f6618c86629ce3016c30f85ab1ce13cde2ee826d19690bc608182f0985f))) (q (q (ReplayFast.packedGroup 6 0x1e341588cbc98130ea41d68afe90ff00a400d80bd22621fe443d887f1812101c44d4c09a072039444f4c03a0ea112a4adc3ad075e3042475c8eb02d2462a4a5c71b220d224e89887f91296225443f887b0a2a0394449889b231606ec8ea494b8a3a148c4a588ed119e462c07281bb23aa256a5fdc13309892f5e33a90ce89d307bc2744bc7869e05b43508703177314941a24ba983de4572362c34f0d891aae1d683af0d56484a215c61307560eb406d842a974f0ebc3944ba58c0e108a59bc0db20012c0e43890e495ff10b42004afb9d463aac27a8ea6861b0c3433b82f9037a412a0dbc58b0b2e06da57cc1e5237d26064fb8b1313022b62568d1b91ef92b3e8b4918919d92afe38e90e8951b1a8481a4a81887e46da322c64508e529fe220862a945f0c2c8654a2d83ba145c7dd4a1f89c2424250ec4ef0e3e08b434b49f191ba42ba4f6c6e1209126562c6924292d306fc371829092833bd478484831cfd246e3208472920b19d4718482f8de21b8c34b47f395fe30bc77c85ab1ded1fc632786550b4d1f961b790a08c47188c3128e168c473ebc3118fb68fa72eec8d447cd886a3dd23c1c1e502ee05823bfcfcf21911df62ec82588ee7099413f85df130a002c12146cb8b3a1b2a3b5c03b076d1d6e2d68d6e8e9716b42e18d608e9318241424747812609ea3a1c27518a51d063708c228e5f034430384410edd1ca6099867509ce131a393c1e11f851c9638b90e88ddf13ac8e046db827618a209ec68102791b2e12588408d8f0d2c158919d23a2461a29dc53b0e3215da360c5c318b11afe20991b68d472c0c819468f842e0a4a31dc677234911a618a905c832b05b41a78194863f1c8423442418b1a167433241c99c720c7c64881c91b1a2f1c68382410356001c1fd8e0704ce16cc13f86231ff50c7e12081ab03922fbc6c641c983920cf437786e7063e1b420e4c24103560ffc31d8c4b067a0e2c0e081c9071238b40d4865d831a27d43a189ec8c7709040d5863b1b2a324231dc38b071a46641658d38863f09041ff81aa8483090471c42c389363f22120c38b071a090490e8d388483001c0e781d3038207241618d0704821dcc3b5865d192232fc6c682c51ace08b47198bfb04d309fc6a442418586341c32e8c910b7218ec2ef800704d20c7c13f82408cbb0ec410389f10586341c133803d0b620e2c1c482cb1b1a06841bd86b90fa60822161cbc71b1a0b0c1658c908c7742246c646198ab245122edc461225d15e639191b4864b05b419244dd8082473a194c6d506510c9e392839885cb0dc485540e58696039204cc255012e026214acf891f2210147c6425d84060a520f4c53f03d107d638e83110d2d06de86686288357487c69181ab14fe37041c586f90dce0e341c78dbb0c52187c54682b1150106ae0d5827518e62f1c55f8d7a8357305c6e08cf514fe09941c6838f145a0e2c517921f0562348a03cc1f500f2300c1ed81ab085a06dc64d86f703aa1b940e1862f0c4a08a41168293209238ac52c41f583560f6c31286f70dca10b431781b7193607f437681c3039609d413c8d9306720e740d489f280f306dc64d82df006607d41ed80550356038403c873f103649a472241ab9c1e0fec6dc83db0b5a06dc64d82df00760edc3d183f31be60974685808d035509760db8c9b03f709d492641ab87f636e40db8c9b05be00ec0d583a103f61ca4604825d1bb106de1728db9064e0f6c0db82e51b7213746ec8b171806330c3b1901f07ea37cc66a8e4489bb0f6c1728db907ea37cc0db8e45064e1144605432787f6383a172c5b5007a06dc928425d80be40620fac5590ab6016402d8c56836f09b472241ab81ee03d46a089c31c4505c638286c6824f097410440e586060ac433686a10e0213743bf882f107a1d1c16c8e110d1a1b0c3608039090e16ac0728791197a0ca419381b302e2177c13386dd0c32045c397874881cb1a8438082b10606137441e86c10d861444336882f0d1a16ac3bf87471c22121c26682d90072043c0d881ab10521d043c382e5177a461c2e181b5024a06dc09386dd0bfa18642ed857901ca07d418a874a83eb07dc01c8b23166e241459586290dc242448d3844d165e18ec28e88090e8a045a072c1f503de47042bb815f085a1c8c03a808901ca26b22f7c1ef02c115e62438523022e1a3c2ea454b8e4a18a20d5c303056206aa26ec7830f1a25a2214c52303ba464a20fc5191065107628d907d0fe220ca1f5c7f30fc9060e32c86510b4d041621683eb020a405c7684105820a13ac1f54105820a154c2a78b4507d607bc21683eb0a5215d20bfc18302fd0fae2a68553020a2d1a1e5c72b07810d168bc86c2820b10b431583cb07ce10741a283eb085a04142a68b6d0b6e0f2c36f86d9036606bc369917f0a221b2c2a5841f16e2319c71d86bf1b86281442184890eaa06421a2c42d020a0f2c1a291850d9614b4332441d879604142168693230a1b2c83f43eb8af20f2a1f4c1f1072d0f2e2a7854d16ca153c2a88b5b020a1c8c2a78b6709ca0d142a7842d079616dc31187cd242a2d421e5c42d020a153c48b86e1219e1c641e58685068a1b8c32e8539238615d41f481bf0852169a1e5c54f085a483c80b8b6883e714e40f98574868b04141f587190e3e107432183cb0e4e13341a284dd0cc10d1637086db0a9e) (ReplayFast.packedGroup 6 0x13342d1859107520ebc33284ad123205a4291892282d3043c1d683af2226462c2838a2102d21a6486e83a50e9e1d543c688430d8623cc8cd88d88757379c26681670b4616440f7915d0a76197a14fc29f122a13340b391e70756133c48e43ab8756244214fc3ab09fe0a7a1d5c167099a0ea41d785e0853f171464e894282cf059c1fe862a82cf13f40b38ceb1bce2454397891f0a82218c08883ab053e22fc18d83fd233e18dc29f43ab87560eb4216842f13f62432397c167123914fe1d583af1ed612c47b844ff9242134448841678e5e13f448a8511099a1dd429f852902ce14f429c895111f6259c49e816f03b613fc1ac91748eeb13f448a84d10a722442397c3fd202d1aae0e281608c6f0c0446445c5926613544a34565922a133c488454587560eb4216842f086a24344fd88628a830aa415081e711f6101c461453f8a7e226a27ec4cd08b913a634f87070d8511761d583af17f50f8e01e85b515fa2b7217bc67705ed02360468899011a0a54114822d115a218c44a905d114a3d8482e85c511f5090e2a8854f08bd044620388fa811b13f419e808d0b4600b42c8859f075216641d6811107c615041b6837506e63c4c2a382c1116622bc47d8243058e2bfc71b43e38b4616441d483af0a8a1992088c4fd011a168c2c881110cca023427e8111052a168c016859100520ea41d686cf0cc6100407691a906d60b0486e8fff10f5044614a85a3005a00a41d483ad075e04442a184ad02a2100407691a906d60b041d48fff1ed20b1c7a5411188ee168c2c883a9075e0f8c256810f0cbe13a4491891d067a221c0ee83a9075a0ebc2918705085205c47da8fc51f8240dc2b28637133611743fe875102210f8e2d185910cbe168c01683a91ffe12a475982cf05aa3d2c1f18f6889fb02341d484fd1ffe3e022a2c5450bc3047c25644fd811a0b4416b8fff052a0ea47b481511d650f8e18982be84870eb41d78f591eae13d47a7408d811a090c1d68eff07523bd478885b10bba0edc3d3901f1e1e17d2121cee907523bd414a803b1cfe05440a58edb072e277a046c08d1d9e00b40118029003609dc441408d875a3bfc2d1802d011a17841f187750486422c18e82c104fa0a54011859904fe3b1411288d3011212d68c0886287c70eb477f85e1011a0ebc78483a91dea00b43d587c307c613d478684b5076611dc9178940896b16c47884449806a16cc4c8429588920ebc1d482951f660eb47d385a30b2212d4355891909ea3ed42a18662896b224c224c3af07520a547d983ad1f4e168c0168bd7122a11247b48317062223ec15f88c91e960ac443f84f5089e3ed448885430a8a14e449188871cbe2472224c3a9052a0bfc4478239197e3e0214ac29503ce201401680230052167c00d84491106096479d4449852a079c45f88fb0166218c1509115123d0a56402839108920a544568fff1dd222942248295115a02cc431429587560eb415182a510c6247c3978447121a0a540588357110d112643b887f067a20141d683af089222b47ff80b30176395477f8f0910c6221c27e84b488930a8c1528863123e02c42248887138a247243bc02d004600a400d8877110e02ec05888830546218a43bc31d100a227c72a8fff04be21da44fc16d063a0cf425a8863016621de402802d004600a42cf801b1106096c79d44b583b6201443b83ad05460aa40708fff123e3bfc7888f030886177425a891d0e0a3cf2402c59100363f8c44a8805113e11a4452c8fb230224241aa833f124632dc470489f900a22542c8801b1fc6218c0578909110e41c41af8922900b201443188998b22006c0598fe2900b22547328037075a3e342c8801b1fc6097c0708f9104ea3e7479485b10bba201425a87a301760ff43d788871f36147465748958b224222447c33d072623ec444c721073121ee1d783a91f660eb47d385a3005a232415f8f4b059e0ac4759887f11c221ec27a84a91f6907d633b81f48e3f1c7c88b487b8b4600b42c8801b0cca371c0914877806e00f472a45c586020c1c464863b1241159e2d88804874740bc1dc42158b8a08521b7c08d0bc22b8a185c43d07560eb45d241e783ce23ec185910708d21b8c13b90f48617164400d8fe3062a0a9e044823883cf23ec1d18567061644d443b81e706de11a20f3c1e70b460b7401682bf054e41cc8ea88bb11720394452853586ca2c0a153c5470a7e079c43185350a8a0a9c4b28959129e24ec1ae91d503c21a7c42f896090ef0c544319135113210ac44484330a2200a400d8877113e0b9405e4877873e22541d781ed209247541cb86e111360cf4181905b099a134c848888e8617159c47d83a310c60c2c18a81a721410c2e2d1802d10f607b41858aa910ee44c416088d290ef22641538876919f079c8ea456791f6159c46748d383da0c2c09889ed05f1233e20388938b46164432f487f875a0ebc47091131231159e0c38029003602f481c88fa8747218c47d83a320e60c542d185910cbe079c8e543a391f600a400d80bd10fe1ac48988c091126159c1d1903911e50e8e65987fd0ea2233c66f83a311d5159e60487f903b205b47ba834911da145c1d1906d0e9e1d443c687fd233a159c469870b0c1247f446a48ed875a0ebc81c8955220e1b7c28348cf867a11a2449c7f903b244c447688cf2072257444981950e9e)) (q (ReplayFast.packedGroup 6 0x84102820104063c8c13f8f16832304146c3417382da2ee205fc205040228ba010c8bd0402080c6df8020811b04cc8b24021917a05cc010808d08e6112a046c8bd0642023484f825d096e10c4239886e811b0c8445e8191040a0804101909f23fe402c14686f10bfa1b8c375886f017e071c0e6911d0676441c387885d011a0a94429408d90ba078c42d88590a9a0c74171840d10e602341808d3f1c6e145428f84cd068110360f1838506ea214418082b102da22a469f8d0f099a148428b88690683219c8d3886a85c70e14102820104063d1479382e31e390c7605d8340832322f40c888f71d9a47fa0c8c321117a146c154831d072207fc10184b708e6103419e827b0321103606181e10402080c8ff828d0de217f437581c7039a4474468840d05fe322a206c71307021e8469f8e370f3a14442668795081e10341df83d9099214344a2894d0cde04ac27c451b917a0aa41028201040647fc805828d0dd6240447744b782e60804101900b12590c8601088bd08e6255c84f91ff10da1b8c154910712050b8e190832305c20b8c82044738402080c805441d89aa3cc21f5d19106ed097601088bd02e60fac12e886c87d7008445e8173086a10cc49543579daa3b641648e7c8683217442d834310a10976217886483cf079c43a83431145079e1a0835710f9064645a8907068223ba0b9c0db0c260972010cc9d117a47fc1018201051a06fc0e386eb0dc646242d2802b004e168429d802107da14a4285857709ca42c2010c8bd213e218445e91ff0dc6080c100828d037e05cc37581c70aee133428686f1223a14ec102833b00422214463866f122e243c46f81910a360fac4194021917a47fc100918904060a340df853b02e61bac0e38021039a1694015850d08e61504498888d03b222f4100820320162514102828d038e47fc375833b11ce427c0138019017a2f1c4a482a920ee23f20b9c8bd213e47fc10091890406402c14681bf0de2447429d8205038e1bac19d81cd0dc61694015802103fe009c00c85110a7e13342b590ff0a5211cc2a085450aca02f413d833d02e624c44a488e7111a16444a24173917a47fc100820320160a340df86f1223a14ec10281c70dd60cec2fe817311d212dc43e41738aa622f48ff82010406402c14680bf037e1bc488e853b0bfa0e0c0b9889d12c6235c4a981d902da1074337812b0d4a188482041738706154c45e91ff0de244741018201051a02fc2fe900b0d42079c49a8939111623340b9870303b2460a0f3c8bd23fe1bc488e82010406402c0f38891129a16460ec8bc683cf20cc0f381730fea21e43ab91f88acb21cc42c885b10d6219c0f388688a8b24bc4658925124e238c0f38928896f231447288ef11e20e14337870312fd10760ec84b7127e10744a944b782da0e0c0ec85530d421c0c3628843107a1e540dc880b096e189a0f3c66f03cd150637890ea8a7f0ff42fd453b8dc6426227ec261227113a68918eee8653147427442e786520b9a279c01b0112321225ac4bd22d110ae19b83330bd2314a1d7c6910d261bf21d6c5d50766160c6ce439b96e2281428e8b6486170db40d442958b8616bc2eb41678076059a0fac6730ba105a601d80f702cf1cc41dc41118a3614942908bb2811b216442e887310b64824434402d8036073406a80d902ca13740b0402984324212011c01b0ca2196468b401b8046006c0b482a50221008e0fa80290046168c01683af075a444c16084f30a22006c14a816902ce245443f8529123a151451c87ff0f0e215486e88c88047059c046816909de24740b3808d02d213b40fa80230036245448c8911089e151414a8169075e0c6c7b841f5974e05a2014cda30047059c046816909de247400d86170046112c21588570615008e185842d052a059c71b80b30162436a00dc01b02d2008c2cc891f0052089445f831b222a23ec11b8089053a218a014c39b123d006e0b4891f03ea05a427690dd0626168c01680290b3e006c8cf84b502a6048c27e8239235e09643c291fc896b05a48cf831302620c2c1c883a5096913f62d1802d0b22006c0918a212296199220fc66f03210ea61588a4a87372afc0b4429587360bfc0b4816701120a5427681eb23ae23ec016801b0c6e446c0588122873705a4342886306160e442a09181157e247a185c11102d10a7e1b2839a83cf06441f5841e82d305a42d185910cc5064622784b882d324840b4829f122905a6449852f123a05a444984fd02ce00b4011802900360c2c431891903c2079c44180bb110e064404541e783ce0a6445f41e78546079a185c863086210d4486830b123d05a64498169085a0ea20b4c8930a5e05a448e452f8e3228da0b4c16911250d6e3a4862882d31c2c27e8167123205a444385171cda23ec37d88ad06b643ca0b4c16909ff078c183808a89fb14bc4ad44098e3637720c8c70b101a1ff43a881dd0a2e05bc20482d303210ea61d483ad0a86100222ec355060e1e821d5c15304710e9604490d2853f138422e4167899a11740b34169a0e623ea0b3c169099a059c14f871f12390a7e1d584ff122905a62ae8de7053e221c0b4833d063e0d4c47d416982ce13341d483af02d20e942b284ad021e248c28b81dd0e0a40da1d2c915099e195c488416982d21c4c0884169922a133c0b3816912b6195c49b416982ce) (ReplayFast.packedGroup 6 0x35923e1c33d05aa0b3c3d087970f1a410c15189cb06da26623d5c9c917360dcc3e146c78d7a02c405b80a506ea0d442aa85570f5627245c882d509ea1b1c3e1c2a316451b1e2ac85551716155c5c8836515ee1b1c5668309052e42f46b247ab8d721af40e180b106ea155c28a87f514da271c16a81e10116113c15191d516411af635e8a2a8cd7155c4e38b9706e60a8c590444f8aaa155c227446f8aaa156455d444f97322e5428a8b9e86eb1af4237866b0a320dd41a886f70aaa02c405d897b14f2113c1b98a49055229d467d8c49091636c41fd862c8d7b06841a8466b86ea15542ab80bb14e10dd6237851306a219ac1ba855714a919ae23785130a3e155c05d8a7288df155c2378b508a43078c269866b0a0111be2378521017629a2290c55506a211bc35e833d03aa15641b6837506e6290452f8a450d4a078c38987ab147a02c44bc82a9053a29942908a348d7b298c1ba8b9a88df14542aa8b5286bb34dc2588d2a86a3155c05d87f10d7a0d441ae8a690a2a29821aec51f0a2629ca1a8c1cb0a22070c0d487f1101a1af4237835d0a3e144c37281c30aae0d441ce8b3486bb072c28881c303521fc440686bd08de1b941ae851506a20e74593435d8aae0d745cb446f88de155c6c58d8907f60fcc6bf8d8508fe13d45a846bd901a02ec2aa85570d7a113c4028d8907f60fcc6bf87c31b09113e2aa85590aae29ac538844f14c520163f886bd06ba201235ec80d0fe214440e181cb035211bc05d85551b16381441983f315621af453c82712282323a406c7f10a22070c0e581a908de02ec05885550fea20346c588331042298c1ae8b9a906715542ab8a7106ba2eca410c5550a322dc2406c7f101621fd42aa8b530fea20142aa85570ab614645ce48058aaa15642ab8bad1766113c5cd47f58ab61fd4289851516fe10c44e547f58aae156c3fa8431155d1fd64e3851f13a91fc628886ed0dca1b423e1c4f508fe2e423d5c66f06020ac40d883948f0b361469781a1059e31023c1cc8309ea323a3bacdef09ea387a02bc05900ad1dbe69e82cf19291d5e02c805b00ad1c7e37891fc897319bc25c44c3898604dc26240bf90c202fc88a871e8ea70814100830f21950a0666e8cc2817f21843a9802105020a8405f88d08ea71d4c00c802105020a8414c895f116a0dc41b1896301ca23ba3a9c40705011d3e0ff8731840208ca397c46109891c7e010829d11ed17ae2b2815e80df01bc556409b813617ac12c40d981b200ba37dc1e110bd05ce35081728ddf109c8db46dd80b603846ef88208cf309b47ff44c389862eac33c82be8d971b943718211000e075c7e681310aca2eec11246c5a3d61b0e1fb91128d4700dc351922a8d7700cc03d42a582f602dc1524501860e1404906401b80361e0a357c01b0fe106de00d81b68d4f006c8c6469380361b2a26ec01b09b9060e00d81828d23006c357417f803605fa347c01b22a919ce00d914c8ce3006c3384177803605da09ac01b0269196600d91c68c6f006c552462180363212309c01b22a117f600d86ba8bf7006c68e45f9803647a22f4c01b224d178600d91aa8b8b006c82245a78036426a2d2c01b2049168e00d915e8157006c05545a18036415a2cfc01b2199166600d88408b27006c8334591803640f22b5c01b0d4d159600d8fdc8a8b006c7ef408580360212017c01b005d150600d85a685cf1e6c3cb87870f1a0b9a29fc01b071e2eec70091a88a7314e437743298dc217ea040c359065100a6040802887c711fc1f1453b81ae25f214bc5a5052d0976133825c89bf137c48245218c121a3a03fc12f00fd146e0828c4289f304146d544b7820a2fd2239c1051c25103e0828e0c881b04146674387820a34ca1a6c1051abd0d1e0828d02868304146434323820a3862190c1051bc90c760828e0285ef04146e742f5820a3822170c01b04fa008486f42b786061d4a152c52d16c10a5e33d82b685070814513425d8b663fe211ec2771ca1079e32085f883730e1468740278e16342200cc20303fe009c010825d003208f41904019803202ec0f381b910a50a060108281053a0a844834281a2da008212ec20504060a94868802103ce216c66d82991145079e0588018804f00640588026824b03443b7402780320a948398027067e009c1028203054a4344010829d10b5009e00c820504060a9486888db068e02ec453401999b6009c00c80bd024a42e4152412599b604940f3826304c20bda0f3c021024a0a041028203054a43440ff8201114622c42a681b910a641c445381e70e2609741918089045e0c3c18d88a10dba22da0dcc021053a11a44534125854a44cc14b81ff0406049413d88b0824b0a5c18e80b3052e0d0418e854d040a080c15290d100420e1c0ff8201114e21d40f381e30e2605b478a8f23050604940dc879d072a0bfc044822e824b0814100812505c2228418782f4863b008466d831d114d0d0614b820504060a948688cdb11450a5e1028203054a434414b834d0682236a1a6c20504060a948688021081a0a6442d4297840607fc14b834d0641103683882a4852f103401082970536225a14bc02120d60a5c440440d84be009c00c80bc86830a5c0104321a2723b1a18ec29d10a50bde01081ff0402080c763827f1d810a96645831b05490b8e18882f6854b16942c9865e84bb))))) (q (q (q (ReplayFast.packedGroup 6 0x16e401886f303a20bec0ff80270dee15640e5855b0c860afc15e8017003e083c1e885d10a82093c8ef84ed08a90c2e08b80f301ea03dc31a90971a6d0bf616f803105920b3465f8d4e842b00c4636824117960f6c2d6802708ee0ee43d288130f463f9c02a85d7162e31f418182148483090451580750062009c0e881c324b1015e019807b0976015a120c1c303a201d4018810f02b9062e0c58241185a0b44619424185aa0b5c6a7418b98da30541698c70831312c41a8921b244d03261638d3c80bb349c1678c38806300c41089018806303240ad805d006231840648c95031231dc1ed8077962e31f401384770b5a0ecc3d1872b06a2323c31a80f308a630543d2881302ce061c03b86b906e6329a0c4c03100ba032458b8c7d175e323c25885550ab2155c5ad8b5d0f06157c1f78c8881930174018802703a2070c0c4818b019231da0c5c05d00622f2c630802708ee0ed20c4c03100ba2f2c630802708ee128c1da8c76806300c41ed40c98956057a018c3750192009c251810f03a2070c0c581890061062e0e885550ab2070c2ab855b16ca2d6c18d831502be02245b48b0b173a13fa018c0c9004e2ebc251818b0062374c1fa82fd07f638120c5c3f50ee900c627a8375019200c4321810f031612c41fa8dca831714442aa85590386072c5ae85150a2e0c6c187824114020c2c15e4031975e009c2518039021e00c423b85550ab2155c34382cf1a7a062c1ae8d2b16b62d7481d851718521ee20c5c1d10386062658b815e81930dd4087803100ba0bfc01385110ab2155c2ad836f095a11d44e180f3003e0f441b380390b5e009c23b83b30f461eb4167872b1fce1d34695811700be085461a87cb207606240c580c903710dbe018802708ee056c1b78fff076a09b4607436f82b60dd401c85af006201545f4805900f61cfc40d836f0ba90dd6515805d02a208ca1b7c61f1b890d9e63b82cf1a4d0d46258903a80ef15542ab839b00ee145c28a8a0a85fb15542ac82fd080a37bc6f5855f09622d7217ec5550aae156c5a38b450abe1dd2120cb770ab2090412ec4d316c509062aa8b70847b03b41194111822233e433c8d148223098413f8fff1b8a3cb412e8cb480bb32fc0e8822d038607f40af86e503860e7428881cb03fa06a416f805d045a009c37684a30d2a044419b87f10cba009c23b8be3076a35fa088c5110dda1b9436888fe804f406410886f303a204441b78695048216e48d982fd06ea08f41a882ff099a009c37b81d50aaa15642ab855b062a27e4149870d08c620d441b87e90f3e43ec50b8a13141a28544f081e3025612e427b8cd084830dbc088815b20320844119411186de4064108811103fa46c2088d01904221bcc0e882fb06ea09041b7823d022215542ab80270a221bb43728559218e28ac04384f10caa193c36882d505920c044fc907706ce3f8c15e8c6886eb08f401385550aae27a45658517159909061208d55203208f41ba83b517bd0dd61ed82411aaa16b41b7823d02221ae40a98a2b15261e944098d7906e7187c1d6436f86de11bc1b9901904221bcc0e882fb03aa070c0e58d6702c23f540fe8d3d058e32521b9c373203208440e881c302be07f41194373845a0dbc120846f1b6a32547ff826d1c790dbe37286f306361a5a1a8c23d004e15542ab8a18848307440e1849d165a48440af423d848216dc11e84810931090611e847f08f212040e886f3187236d40aa8d5520320b7c1088c7705f63f541638d26847b33ec11e8db1091612146248e1f02a62fe41ed901923922ffa11eccfb0b6e08f490b8c48847b33ec2f88bc08223009c088823d143504462aa8557022209042898519145109062ab85550222289428f8a22847b009c2aa8557047a335c50b423d8aaa155c291851d1721009e01386bd19f608f4240848b1bd60fd46d8423d86a233ec35e80b106ea156c11e836f0cd6107c3e1826d15622a2c1f982411c360dcc4d284311629107e1a88cbf004e1af46418ca715160fd42c6859d18ee198c01d85b10d0a0ee43d283db102601542eb436f81620dd41a885550f5508f61a88cbf004e0dd412f833d0d7209045458c831bfe099c6808e470f09009e35e80b1016e0dd41a885570ab6009c2278487197e107c5bd89c70cd610c435c8c8904820a8c1fd8b2118ee329c11e803b0b620ee41b78c64890f009c22785550aae107c5c8444f8d7a0d442408cfb197e323a20fc02707b20d4467d8cbf0f05009e35e80b106ea15542ab844f004e147c28c89d305aa1b1c1518b2e804f1af42278487090202c41ba83510aaa009c402841f16760b5427d441f867a07442aa85590de6155c1b6837315c22cbc59582d5059e410c3c887e7083e1fd455e4805890e12040e885550ab21bcc2ab82a313ae273c1b682d5133a21244c787f5861e0be46778d64804f1af4227848701620d4419e85550aae156c289802713aa0dcc16a89a9173a38da013c51306ea0d442ab855b004e2e1c1b982a31631009e1ba84310546144c35e84810ab2155c16a86c71652009c599831b10091b1e35e848109f70c54402444f81620dd41a886c70cd61b1c35e81c301620dd41a885550ab213d427d87ab0f8620341b989cb171e1fd416a81e101164754227480d8ab2156c58f8b15134a0b5416781e1018610c40dc808b15722c94188880599f6) (q (ReplayFast.packedGroup 6 0x107c16a82c71d19107e74a82cf1e85102e75c8f03059e3d421fcca5b14a6134c52b43ef8a46145450143e383020f860be802e87b71f2465943d7837e44621d7c38d026202721d6cc1d06690e9e188916a873b07ac067809c86eb1c64295857686e71304281850501520044698436f8e3214f42bb436783de04cc302435d80da01a404e4351821619345f5430b8b862a1a17ec1d70332027216fc4a9245d01be07781c28023004403742c980220eba140c0110c8d09c6008853e848300444f8423f8022191210ac01115f1006e008801a82b300440ac4099802202620bbc01102ed083e00888dc840f004431e41fd80223f2a0fac0112389075e0088bd083ab004480841d1802246fa0e1c0110b89063600885a280c70044031418b802221320c4c0111095044600886a881f7004485d40f58022164a064c011202503160088630815f004407d40a980221bf204ec01103ad01e60b686a1068901de00880a9013a159405781e5071e033c0eb8af90ce608647de405d880a016c3ea843880af0d6469f40558ec2204c933403182de28b2013c2751fe100460188027002201e42498a830d9e01dc02e818b018a0f6c80c80550192323c64a8c77090600ec2d683b90f461eb43d2872b0e7e204c1a88c7d00ae0f842c581fc80af015c5e540c9804e00c4008807908162a0c0c440c5818a00c402e801100f2102c0138a8303a2070c0fa8c6880bb004403c83f707fa0ffc10383db0fe6015402e8dc51b4e36b430e85d5102a407c79b405d80ba40641ed8031002201e40d383ff0d9e0fdc7ff825f06fa0cb4088405d87b601541038031002201e40d383ff0fe6155c2aa86cf07fa152423b80770072102c062805d1a9a34d41dc861d18c501de0648031804e00c407a807705ae36a203bc0f5004e00c40ad81d51b1601dc6c88d9b08fa062c0c68d7e83fb11540e5c6850bad03d60e58027006203d40ea90190316323c0ad8c9508fa15642ad8ced191e31f46538c7706a216c401d83a28063072c062801100f200c45f18bcb17b60b5c5e280c7895243c2018c1cb002201e401880c7093e12a46c885bd1929031e01380c5002201e406381fd145605548788d3c83fb009c16b8b931b21031e0e5802717263252018c02700620f5c07a403187b6009c063810f00621d5c01380c5061e3f5414082711a9907de01a805900f50756008849300f1072e00880790926009c0fe80c5002201e437686e50386072c0ea8d371a420cdc1168bdb07b640640fb8d2719520fe43158d4d073a187c4f941f780aa07f40628c270066083a0eac6ed0396075419c80270de6190c0fb420f8b5a120c543882c83ef2aac63582bc83ab012401386f703aa09d47f1858d044e0a4c3a1418b80220ffc03c4027804e031468d801100f2074437986432032084417d8fd5057a07dc0c58c6d0d9e0cb4678820f0b6e35546bc82671ffd083e321801100f21b9437984550cca127c34b41f7804e031468d86430de6074480c821105f60afc00b82bd040a16e47f18cbf0dee1564379855b03ee150411b8ced0ba107de37681cb22c1031601380c5059a0b2c07a82df18d907d6116815e81eb004403c849305be28ac80c8c8f02aa32541ff8c7708f605441da8bca818b0abc01381d1038607d408780f51a9e0314116815f002201e424f8b92831308b467e40f583ea03d401382cf197e31b207ac1f5059e03d4157801100f215542ab83db03ee2a0c24986cf20321dbc647847d031235445e5803300b21aec39d873f201a1eb408b882d030e31dc253854883ef08b40fa810f002201e40e881c31506057a0fac07701930324515418d84da2bd2064c011081601e203bc0271a9e00c661981551b22004403c8d431b1640641ff8d7f08f605441da8be2804f406417f81d1004e0b7c16482d303fa070c0b085b904220bfc0088079093e00c41ae801100f2127c2dc86f303a20bec0ff86f70dda072c32191af057e0af4367801706723f8c12786af046e2c5c0fa4031802201e483486630c863482013d019004e00c416a8a2a8063009c60a801100f20bfc0c586cf006201dc2538c77007632541ed80550d12313a03bc6e50de61a5c330403185fe062c00880790d9e15542ab849f034e1522013c2ff0de6074410882fb05fe004403c8fd508162cf463482c518e10046018802703a2070c0c6810f0022128c0b0401180620324013847700ee0f6c80c818d059e346c08782070b5e155c2ac8cef1aca03dc0c586f303a2084417d8643057a0cb467883a7007209045ef81f71aaa39d458b87a30f5a35647f3876700be30d4104823f0021063606480310de6074480c821105f60f6c03b85af03ee015401384770ab228ac255923d1faa35546b28d1b074239d41f186390f46116c6ae40c980621bcc0e8901904220bec1ed807700aa009c0c68a2b095612947ea80c90d120b1c693803d189d063616a8077806207440e1820f03fa057410781fd006207440e1818d0062083c16f80771aaa32fc1698d7e841f01dc1208bcb18ee009c01881d1038612ac0c6d22502c101de120818d00760b7c5e58a2b05be0f6c0139019094a01dc64a418d831a085480c418da032084401886f303a20bec16f83db0b5a009c23b83b90f5a1d341d8830b031a083c17e835c841f07f401385110ab2155c677820f09590d7665f8d20841f) (ReplayFast.packedGroup 6 0x8a4147807d1fc50996037826304fa008402e825f04ca1fe422882370436086425691d5037606fc148807d0b4e09bc847837c895b0e7c12f816b04fa008402e84150522071c0df81cd01a6412437086df0e360df419d903f236e0f5c0b285e115690a2687a86e31bb9099612f806f00ba0dfc1328237043609bc87a8e4a84df09f401084150c1a1aba132c25f04c601bc1138265051d095615c833b0d6a1502037c4ad04be0174131806f06ca09ba037c26304be13dc037823704aa033c892406f84be098c25684f7045208648928289050e09f4010838f20a201bc0248bbb0c4113de18a84ad895a392a25cc48f14f512b6131805d04be033c25684b906ee07ac02484e889730db4137c26f21110956021822904aa3f8a256c05d04be3752228c227062e1054147430b8cfe19ec2a0426384fa008402e825f04c60c2c256823104720e7c10d8451097113a613e8021071e09441988565013912e601f8e41220e07b436544ad862a0c2a228c0db050e112c9028ebc8883179c054430b84be3f44131c08904c60a5618a823884df1634259426b8e121c2c5b6426384c608e412f826586361052131c05d21ea2eec13e802104be01dc1bb8331015a0702129c27d00420a1c128825284c30cc41bb425580fa0a4a11ecab706062c4202ec05d04be49320e0c38f0aca0e720c4c1c103a603c20b4c6e70df218a2077c143029e027206fc7170c5201f420a864f0b3d01b603e908280bb0174036918904be062413580df0126098c8048233038e09548d4406d81de097c02e838f01be09ac143806d04c205a40c483fb047a3b8401d8eed0c2e10f425d91b70b823b8a11ec05d04d60a2407790e90a961c5c45540ef84be099406fc189047a062407780ed00ba033c06f826b02d20e3c1378e531dde3bb410c81c304c200cc7388a811dc509be0c480ed01be05a41378e59087e46dc77e83fb00b61fcc41d8ef8831309ac049805d04be0c2c14a8189231211048d48c9d088f18ac9024189852a00fc135809300ba006412f8287051201940c4844181120a5614a8232861705a4773826f1e0d0a56315830b04d6110402e4271838e06fc0d4426b82d213dc274426182d23a0c1378e7880db024c036917682d309b4135805d04fa097c7d0816923123c7c13080cf0526105434282711fce204414a42719a9230d47338ae71f1509561fe825484c309b4135825f00ba05a48c48f1f04c20fec7c2803d1f42170c25d861704c7300c7e8426184d609b412f8f970c56098a0b4c16904da09ac1308f2b00ba3e842d782711cce00d42238f8507f6399c7d08f970dba3e2c1fa86ee888f09c47338fa10b5e111c06f843f107646dc02d8f8a888f09c4220c28721cd09c6143838f00ca03ac0e18eaf04560b547b2416984da09ac12f82611e560c2c31583fb1f0a0174143838f02d106268d481e504e105a67d085af01260ff47cf8441030e01b4757848b05aa0b3c7b28f4706a205a47cc406d812606240ce806d0385110605e9177002e3abc16a82cf1eca186c7a3430b84be09962348fd084c73f4483a920484ab00fc0df82e1023206a2129c5650429018e01e85c109750176220806304be13f4132826304de3b4c72c8c530b2a01741fd87f31df2095406f825304660c2411280531075095627d8f3880bb110412f826504c609bc7698c530b3a026c78084fd1cb2024c12a80631c4e12e47838dcd08560174119426589fa11040318eed1ca63bbc2d582651d8e111c27d80df08a20fec770803717fe39c41858ee3095a3b02228c44700c6110427e8eef04ca3b1c12f84fb03e2314c2ca8c6f12261142223c4411dde3bb42d584fd1ca63ce406f844707f63b8401b8bff1ce20c2c7158ee31d8229fc8db44fd88d23ce46f08e2a89f7097c629859d0b2a024c12a823306120894009801f200a2fac29a405d81be0bb40de8fd71dfa3a0c019805c89731104713862b00c6097c4b98233062e0c2420a8ccd08a2098c1378ed31cb23c1c77e809b01c23c04211924488a3110412f8eed1ca63bbc7738ee301c209947388ec708a212e227bc26304de3b4a260c27f0eb512ee2d68d608973026c77244ad86123332249c43d079d1106234826b04da3e8424984ad01da399c01a85af01be38ac30b8441046646dc7398f8a895b11a479c449388d2111e3158e2a837b0bb466640638472097c0318231007e019462980930b2a06f412a406380c613a427e806384d6098c13780631da50a9e07d82248533055c0a3809c80c7097c049825518a61654249826b04de018c1f48089045e0a6402384ac8533097c0de80cd03d603c4129c4471c5506f600c802f044a05f4159842a80c7097c2f2809318a60954153826f04d6328c249905d037a46a401f81790856079412f825502f20e4c00c806304a600bc07f899303520a642a38a98837b097c049825518a61654137826b1946124c00c822f037a12e405e856502f242dc1ae85e88973004c023911b044906f612f809304de09ac65181bd037e0624256c2d31d050a9e8fe82a71112261a249c49304d609bc76f449d8ce6027224cc0ff005d124e76b826d1ec90d160b7869f0689121e0308f3484a70acc129802e88eb0c0c55e446f82fe142a231d19507f1116e147897288a704b4086444f936e0a7458444398a8a1312218c807134106060c0802e883f))) (q (q (ReplayFast.packedGroup 6 0x19fe19f89ee8cf703342f041278b86049a33ad1991fae192c8de466b9dd62bd47c142e98f0e0ba2332c17b0a1118be7eb82bf025a057a037c6e90de21bd403745f58c5e17d232ec6910a1d0a8e151844084a7094c180830715a91936010905486170c2c4234647802e376a322c20f22ed18f636482c88c6b0ff40d4463184fe1da2218c431161918be81083b68c43194c32d85408c37317c10442fba36e0bea0b1c0a102c518660df906e85f7396c1e78b850b960bea30ac327089514f629e82c08c271bc48d045fd8bfa108a302c60516260d7c4fb45d1a3d61742302c355152d14565898b0d0a2a2c2a2f8c17f0a1d09560be8254833f067c0cd809c8bcf162c876453d820614f22f2c6e90a61178e2d7913d0411175e0108ce0861b425c321810702060c3415e45d197120dea2e2c0211ffd11062f1844088cf14b423340f58caa03d22bdc5a7052514961858134891b15ec7f58cae869714942464173869605ca011c561004500b60df802c82ef07940bb40098042002218bc279062d095e14382568b7b47fc353458d8b1a1a4a2d1c021196916662b085988b3f09d4892459383ba408a1cec38f073914ee0108b0089bf04bc29d4137826e137a2bbd11f017d158684f80be81f7084407d455b86be2ee2155c02105550ade1a482b68ab30d2c2b04557840a184a09dc021027507ce88f80bf03e5130e32184c28aab27d49058b128a7f2c2c4fb91ed162514de3808536826b411c09a423d847a0c04563427384e6242a29ec1070139140e2818a088a6b0aec5a582bc8a572dc45028b0d15a228141958aea8a331c04346426384c62dc228bcb1109aa2c1a289c2210465142e50084d3141114162a284c683e7167c0f9450393de282c07289e689ff2ddc5048f7515dd13f6521830714b513ee33a8ba2836f322c0b4c71702d247bc0db81110d5d13de2cf80a888c7290c231836080df01bc05444f38e3a06da032c211000e01946e6835c88eb008438e847489a339bc15d44cf8e2e1b421fbc3f70a15130e320810c895b008438e86da88eb04ec317446386a6276a1d6ca5114ae135452d439b87360eb453b84d114d50eb61d684cf14dd0e6e533839b14c51146266905307f11056266846287d70fac1bf43efa3d611c403e40fb800e03ea1d6c4d50737134c52f4361948638dc52b433b87360fbc505851716d50cc60bf8508861b0e2c04e4309808e075a178c03d0e95058e0b1863681d713848f8408581d6021215ac20f0b7d0a8e27082070d0507ce2f6854082c7011c0b1408581ce02bc04241f1815a0284310407793fa0c0c4f2405d888a07ca010c05d222a01dc01040dfa05a3f8a010c0211e71017602e808901be008479940df8042395a03ec6b71fe901de044805d84be07c415180bf01be07c415180bf0042017412f8309056a1c74314807d05e2167c30186eb0c863f8c11b8013002a185412c830d00ed0c5e629858d21110c2615a82a3004208e4178c3171e710ad601082a304be07c420a854b1e71098e575826315850a8e88f81f0852b162c0fe41f1854607c402e8cbf05290a6e178833a852b0c2411c41f184be0a54024805d03e2390401082a307120c540f6823703fa162c84441f18546252c15181f1052a01240ff802100ba0cf412f80a101620df4198842d07fa0fcc22290f7062a441c31b84f30dfe133408782b5053643cc0cb8b6a85372a8414d8b6c8663008414a805d2112162c15181f1071237340fe832d862a08da17cc2070cc6162c3414295852a0a8a15ac9dd0536281a151c0211c5509be07d81fc84db19b41b0425784ae06fc7ed859503f9059e374832f05f101de1bc82b5075901b638a81f4808740fc261402180da4454036872500da010c8058217215201a40e690e10c1209f4010825f0c5643a48fe842d0e4601dc11587d302ce006a03bc06d008642a487487230c5610b430491fd2016085c03480d3039a06fc870827d0042017412f837f0bd2059c0af404380da1c940369115008501be30c867d0a81010e037806d0c1209f4010805d04be01dc0218229045a2afc353900921b2009400f81bf039a0dfc1bc91050c5643a421687230bd205840b3c4cd02cd094e23a8b3882cf017419e816705462c345888ab703c2094633683030f25059e4d0899308a101de037806d0c1209f4010805d04be0dfc1bc832d04a20cc4041808703ca15942f482530d1e13a4079810d00ee1f445678477030e185c31583fb0fe6059c137826d1e9a0b3c75a426f9de23b0c7658ef682cf0ecc0b387a5102609bc1368ebf24ce3ada137ce7b24ce3a0203bc25f00ba0de41bf806f010e094c8d1866080df01b488a806d0e4a01bc036805d04be2afc1bf837904a20cc403b82370092094a03bc05d04be0dfc03690e903ca332c03b426583c21bec36a883880ef017412f837f04fa00842f481e500da089c80481cd02be133487487230c5601dc17f8379085a0cf40d383f321ee09bc1518b1316220bfc5868265161509be266826f08a338dc4dd426f936226ac4d789a904cb145482d406f80da4454037426381ca2dba037c06d0e4a08cc02e825f06fe0de4129805d04be02dc1bf406d84be098c037826f04ca01b422888cf046e105410c829107ae097c20a84ad052101b612f826300de01b472544ad81a609f401085e880db01b487a426f8086) (ReplayFast.packedGroup 6 0xa422580bb0959043608c811d0219080618c829e83e30f8c85341eba2a620aa0eac33b1f25074e0df81cd02c1073e2db84a32459072634286628387100c5df41c19a8e100c7f740558b5e015466140978b5e01547bb405b8b5e016c04b41ab805204643234189806e187c2d58021072e160c2fa41818042360a0bec03f1c8216fc0b1c08f03a905268ab86630b221904282412f8b66186a096d11f04de09040a48236821b035407741078d2a46ca07ac4c9098a1b84374850d047d03c62aa852b1a7e2602074c211000e080407a40af8cc21b2405740e78bbe091206ecedb0b8a3da204cc47f15b5025e01a9158803b050c08e811903ca080c06e801d012e05dc04c40dd84b60964170821481a3171c59b40cd94b225dc21a8a5680c3018406e40cb889e2a72058c1c7021902ae1c28381156d0226503896d055227da03fc7d708b1019652e8a3b01ca28fa02ec27306fd00a6058808900fe0624044805d019a0194068801906360c5488880b3005207ac88f81411f92011c60d820f01fa070421580cb00fe0c540148fc901fa011c60d80ab0efd034618a8065222202cc01481eb01a20984066814106120e7412b83170465034618a8029019a3f2407f80fd07d5033603f806503d637e40af40cb96aa281c5878ac515da2dcc0ed82b680ff0224032807f03d6073c0b280b3039200a418d844500420eb203fc0ed00fe017603281eb02ca43bc02e40ab8c0a42cc018c03106a619fa03fc44500ca07ac01480e9061202ac044842d23e20c5418d82ff00fd02ae04481eb02be04bc096874f015501fe010839b08c50196059808903d6019403f80f10312413c6e680cb019a0c6c1eb8047040a437411c9083052a08da03fc0d121de03a401481eb046e0844003807e81a310b4032840709de039a03fc30903e1019603f823903d60194078914107ad0196222807f046e08440038239009200a40f584f113fe04cc10780d1209e37340328205020e420a068c1eb00fe08e402482370422001c01489ff01d2075a03fc315061e13340f5807f088a43fc06840e785fe039a068c02101a10486010872c820f162c80d81fc81cf133435d40d19476290c52d89db04da2972067c20100e200ba057c2f9015102660a18203015e03bc0c08098815b162c84040a180de132a04dc643020d00a60588089005204c40f5838d041e0c3c1d287530bc2087411b4029811202cc0144031a1ae27da014c029003207ac04d8163013600a400c81eb006237e4873818902be083c33d405d814202b42b24031a49a026c02e859b08ee00c40d584af00422bd2018c03102820c5418d842d013600a400c81eb041e1784067823300e205f2067c2ff07f21aea018c3150636026c0f580eb00ba0bfc1fc8030813700a400c81eb0136048408d85f901e2026c014815509da13ac266842d07d208f435d409b805200640f884eb00ff13340f582ff062a00c688f86bb085a03c40688021149d00a604480b3013600a40f580310712033c03f861902ca421c0e191070512102411b86df05360df2067c09b024200c42508fe109da13ac014811b021e0cf488f90ef081217e41be90e723d60a12018c1eb005243bc0b181eb0136046c090802921de17e4078842d06fe0ddc1c5852f021e0cf488f84ed01de0614018409b8112026a062c4e10266058204dc02921de07c2014c0b30052071c06580cd0136048414185e104061b2a04dc029039a07ac073815f01d2034406780cb0b360c540e981c706ee0dfc27685430802026c1f5903f23d60fb459f86cd0b2a0a8a014c089014200a40aa805d021e0cf40f5911f06360c541bb826b018a06140788285885a00c6010803082fb126c5fd402983d603ac18a837706fe07ac014908d0c5e464410180ad0bd500a618a8377071607ac0a4815904c205f4078802903fe01247f18227005e162c842843f079d00a60a4831506ee0dfc356831b015a1cc401783f3083e421401482210c420a142f6441fa2d208ca1abc41f06ad09ae1c583768063276c52d8a5714aa09ac018462f82be04c4321862e8db715942f081608cfb33b46b8867d143d1b2e18a83ea8d6747ac852825b0d66141a35dc02108c51346268862e8b37128c2558089220602240f58d7487f300841fc410d839a043406a458d8e0a15a2279c02508ca1412021cbab008510be10b918881b310bc58e843501b102f605f802f09e602f22bdc54d0aa2154c5c143e186662f4c1f0457785661aea279c673021912ee2b0857a84ab00ac12a42a58aee0a9212bc1c704ad12662cd84f2873315842c64205840a126217cc6e105f10d1628e834485fb011c17e4397806e12ea15fc39912d20e5a083c2bf057a041c85346c785c2169c1484223a35a088c378813480df1b8403746bd83c242b2182c9e302de05b41828ade8d77230401745fb843217ea21cc10108711ad601181ac8cbb270458982a916e9179e2f38d7082ff05fc32e46a984921a5a353c02f01aa4772217c42f13590e3e1c4838f22b5192e0b5864a8b8f171c06b80db07a10ae62cc82b90d2d1a3610c81768c971a348db858b1df510be21789aa89a30aec32583388503491c140828b09a111ae2cc846b0d2f0b841464693843200ba347c233061e3332346c16b236e16643bc828c8d0f48147c8442f885e10d44d140d988662c6a06ac0d501b1)) (q (ReplayFast.packedGroup 6 0x1f8c3a88f7515b213b4583834b20fa11348898b0a81c7456c18d81b6805b07548ad802d01174434586402da2b61d24016808b019500b68ad8749005a032e8a38b12805b0c3c2ae802d212a2a3c8ad86b9016a27dc29f8f7519662b643ff81850d6e1f8c315843d160a0bec1ed8bab07b22b4c28691130a5a11341a58b06805b42548ad8749134202fc21680e30c5a2c4c0b4808b0e0210c405a830f0c0a27dc1a28b0b19e6488c1f3802d0349022e09c81d5212a2adc0728ad9047a26840b48b0d03c23aec58386b922b619348b1808b0196176c05d853e83ab456c38f906482d344348ad4139a2b607cc8ad81e302721d2484a830702d207544e0835508ba1484688879b0f3a1e6406589b91062200c413841d136a11841018d3f055a10b426687412121080e291896d0a621b7c10141d5a28e456a0b4d15b053a05a48a38aa682d30a74183835508ba14841328d110f3a032c54d8a9f100611848ad8169099a47bc8484169a0b21c9c4ee842d19e614c209cc1e30c9a456c05f871f02d20a7418d8971036e31e455384cd09da139c1aa8a9b1bc6147c180919314fa1a6434f86a121ba04e454f8a850c5611c42f883f123d505a68ad80bf03aa05a44e041d5a2b602fc1aa849923fa18ac301842d03aa34fc28f8183136907568ad862b0c9a47f42168603093202fc38f82ff060220bc4c58183099a25c486e8139136a15644cb82b3014e00ba062c301131502d635c80c5067a080c05a913e818b193406286a115b20da405a8202818b425458680c51342078454787010d72456c8c9885f0a22145458382a5160a080c3008ce70dbe0f6487e40c595a6031428b40b590e2193405f81d5016a15da101c35b22b503160f2830f023e0312100c4eb0b4107ce886914e83ab08743708c6a83a3131c26285cb07a5065e38887a116d906360c6870b0e1a2c320c6cb6f0e262c420b2cb0d086a2c3a0a4c1491e0a16b477941498b5e16d47d741258a720ef208dc60f0846173c0928427023618ac4b98149062a08c20a4c58b131a0cb44b9411b8c56183c2118125084e046c2e7915b046204b613c846882370c548ad40fd8c3a101466a881f0b821ec440987cf0782174c269843681eb1c8c1ad40d9846203ec8c740a38dd62e2459f4077805e00442a28ad701e901ce8a0827908d201cc8ad80a300ee089c106807304ea09e405f804702d6166414782b91c16190406c81a302aa052418d83fd0cc215cc0188abb0d0d036685f831b0cc1028e03b822700e609d4023915b02361a5a03bc20d00e609d413c80bf021a011c8ad816b22d6028c03b86b9031a009407f810101fa046c0b2812d03ae15540e8828f0452086c30c819703aa2f3406c41d589de48142a4844b03a907461458661046e054c417418d817e01cc8ad80a304ea011c09186970432029c2f04077814e01cc8ad8275017e011c0b28077038e03f4349828c82cb02fc039915b014609d48b5820d04f2011c0df814b029e0a341488219043620bc2f0802f040a095433090bf07fe036611e80d880ef02fc039915b0146011c2b2827522d6083413c810d013a0b8407f811b025a01dc114821b051606340b24197817e1a441fb850e831b2f3406c80bf0cba08f42b582c881b300c40c6407784ea01cc8ad8047017e1594086809d0c9609e417080ff025a046c051916b02d60834087828f08d608dc0a9882f0cc242fc1b7851107fa14cc9028abb1ee6264c129819700ee0aa4548407784a601dc06c8aa30ac60c14572419793e60e4c387843500ee44ec182883e814704340cc819d014617a400884de831b3d8c7ad8f6503123982096c3e101ae07aa039c20d0c560634039827504f202fc05d80a708860fcc1fe843d025a065c2f08083044208da0cbc27904ea01cc0c6820d017618ac22183f307fa10f40968499203a133c330412d864e407419a84cf23de443c315842d021a011c0f986410a0e065c091884f0cc203f438e8c79157e054c0a7812c832f15543288263067608f469f853e831b09e4871807304ea407419a862b085a043c22180bb07fa133c2aa822706360c3c805850304c6065c4e08aa7053a2c4a039c18d02aa01ca0c6c1d10402421c13c80ff04ea011c80e83390582063415d4201808e02ec2528c1a80e7011c05f80ff028204340a6820f005e05448f7862b04ea09e4113830f1fae134481f8597038e131c249807283a3011c04181a7814e08120c6c0a7052d0526394814882c7040424a410d8df21b9c3148029071d03460268a21095216e460d91b3003b079400e80d10636058401480bf0b49034618d811d023200740bc838b03ca01840b180d103ca0e2c0bc801d023204740308fd32126423c3ae40d183ca0e2c0bc801d023204740498061805202fc0c68636803b00a405f81e5003a16940e8401d817600a4030801d01b60344390897281a302ec0148061003a036c06840ef816e02f2068c20112e5018600e80d11421007605d80d108ea00a40f2801d02f201840d48365014b02ec7e84061834e018418f80bb01a200a46b58fd080c30074052802900c20c6c1eb401d823a05e41c580ef02320b8401480bf01aa06840a181e50176090421580690c7619d47eb859d003903460bc838b005202fc101810d040610f401481e502f218d41b280d106d225ca068c20307e6139c068420389de) (ReplayFast.packedGroup 6 0x5540398d53058e31d218bc0470a9e15442a68d251faa288460d8be523d632745d042a583460a9423c847d05e20c5c07c80c707f60c661fe8db6854b15442a682a50fb21fb426b43178fb61efc3ec87b10346154c18983fb07fe0c8c20783f5177e0c82189ccb91b790a960d185530a9e15448ec845908ae003c00685870b0a0f243d987bf07ca0bc402782a509f10bee6028c1885e330dc1fd851a8347154c2a78551034611ec17d845908ae001417842fb8aa615443ec87dd0f621ea41e083c30afa32820d1c2fb08fe068c17a830587fa38ba0d1c2fb08fe120c23b81a301f21f643d882fc83470c4c137872b0f462ffc0d140c7870e031c20741a3860a011c71f83fd0346306c1c343138626054c1824313896e0ff460043058a360ff462842fb85f61e8c39587d71972476418242fb8a9e154417d845908ae0014184c58107710bee3ec87b105f632e4182ce3505fb32e48fb82b285f71f643d8826f050238d460382810fb21ec41448ce30452056c64f82f985aa35ca178c00d0b020e8c1e142c18912121462840d1897a33b420b80d08367120c8ec41af8a9a154c5be86410db206cc0d786d302f6397450782c115e50b267f680f8858b327442742c1869e40aa15cca211faa154c2a785510a9a126c25291eb201e2e8421d8b80856f12048ec42b596ba10ec5a142b3997209bc60342438afa0f2c3f540f98c7203e412142ad8b5a0ee2140c28115250a9e8ed8da4854b0fcc6d242a398aa01cc64f429f87e62fca142c09501260a1214dc03700762f0a141c5530aa2153426b87eb0fde1cac3d4828285330eec8ed42978aa615345a9843b16810a562a9854d0af611845be42898aa61544735428599ee48046d2428399420f0a140d02f197109ce8ed8fe902e109be2a98551239909b6010820884d71eec8ed40638c3e018a133c029017e021c041820084c300a405f841700ce080212ac1d90689043610e898280d3086c0344077821a01da030c10d00c105f6086817c815f04340574253821a18f20cfc10d033d09060868298841f04341b94207821a0d72008c10d002107f6086824082b304340ac41f5821a083a0ebc10d040d062e08681fc82cf04340eb4131821a3fda088c10d022102a608680a8813b043404e41218e46110c294910081d3128c895406d804228cc4bb82a114b1001e18d800680d3192425d40078caa21145d18007021a2e8c074863d063e086c0904007821a193c27786550cae1c540348029017e1bac2e485a7000e07541538547139901a6034831f062619dc09d806d18f2094a036c10d00d20c7c164901d04a501a62038131062601a400e816706fe04ec03640078b9202fc36786550cb2001c2d3904d0896106a034c1310c764374014837906ee079412a81c700d21b2408687150cee02fc0fa80fb03161abc305824084ab0434327853c84a700a48cf8972802b005401280fc83cf00540f341278b5e049a11fc369048e087413d421f86d207aa0cac7fd0ea2065210ec227041a082c1274135842e45ac1248134840304340f2849c83cf009435441c383de080207ec5fb0b79015e291805681a3043425e81e68197190425c404d8c46013465f8f7e809b450402685b9067a00640e18f6701fa0e4c32189a71faa03fc06884691f5a08fc79780cb198e31147d4862b021a006454a8b3104fe3c8427a82f3043e08747d285410aee110211fc557043a08fa0e1c22d044e3ebc7348f211f6216ac31881fb1e5d03f67a482c51ecd009e7568261004e39e407e8e4f038607a60108cc28387009c07e8eaf1c9e39e430e87611026267c2c18021089103f61298e9f07fe094c74f8eab07ea09547528045004e39e40148eaf244a31fc7548afb0abe03f412f82671d16401404986b303d22d9207ec2551d4a094c74f92251d5231fc753921107ea3a8c757861d004e39e42d980fd204e3a8440e867d0f5e070a013cead004e0986752825584a60fec74f402784aa3a1c757861f0b5634a440887711fce1dcc7458253004e3a7a12ac42d0c563abc30f802904523efc72742539d5a3abc12989d91cf1094e1298e4f0452095212dc61d05e109567438eaf0b623ab430f82551cf214ec3b088131a5109567578ead0c3e3a1c2d882551d1634a412cc81104af1dc47f3877284ab3ab47438eaf0c3e16c4694874b102220540008fe7203e26142d1827d0bb21d0a129ceaf03123ab20aec08302b9093e12382b8849b14740b781db22f61e72122c029240908fe127824d0a4907ae1238333038e07aa110c083010e00ba10ac6410921080e25e925c80df01bc28241f3805201ca078c33b01e103f62d580fc83e317045f885e3102200041e341d58ad61b42042c10d010906de08682fc834b00640f841718b62409a0b4c5ad24cd005e00b84f2819304340644139872200b2003d11f017e0844003871709ed038e0f180290d79032e2b086c68183492414040b5821a1912045c10d056900b601481390116456c3a480cb22b6022c3a49095005a13344d08579161a0784547818d0182038c4fb80b5156e458c12840e391f223d4291859306be10a40b887ff0daa1b5c34e869b10621a2c2d185ab0c562074216843d10122c142e08bb0811700b432680bb22b6022c071915b23fa18144d089f703b2181c582862b085a13345898a8f0b1a0f6c3ff87fd07b2)))) (q (q (q (ReplayFast.packedGroup 6 0x2fdc5e18be7001217cc24180f700760d6408b4011890641ec416400d809203a2005c053044e16e465f854f0aa2002c23b8033001a01ac0658a7b020e18cc03d80f708be1f8439b801119620b3465d401183f601642e180111a1a33da03dcdaf07f60c72035c00305ea0fec6d940338016014c001848300d600cc71a80cb1c4901ae113800319b2032c66940338b5a120c1d883a108ee00cc0fd85b903f201642e1807b0e7e1ce440d81cb0c6619042c484210bbe3412029c1fb044e014c0f9803918aa306460f8c5b0b5a187c318400b844e002c02981f300720ed460c405380060bd40aa851a807307cc029400b8b7201247f1825f03f6089c65f800b001a00440fd8227000636cc6608cf7019609a46d7876d0fbe4762006cdbd07f611ca005c03300161eb441683b90b623922005c0330e9a1ddc39f807b0016003402c8117195632ec674834901cd001611381fb179e2f5412b8c0c8007000c03584728007000c002848900760fcc01c806b80060014244803b0aa215344e882ac807337dc14c8e48800b0004002800300d601fc5f38021010a1f143b3803918ea32fc1168d7d05a6354a01cc0391a8e36f2042c28909f101fe0358dbd00d613e40428c750b7201fa042c1e900d6000c01984f90aa6153c3af87650f5e1cf40fb807b1982002c35f8da507ca17746e1407f8512000c8f28daf0c8215442a687c10fde135c26d8477039101ae001801187f60ffc207855307ea0a941918321177e3fb415b400380060044178405387f630da008c003002206740298025009e0b0c0484053833a011c014814b029a02fc029802f0202013c048405380a601c411b40118006014c2668029017e01fc0358199002217a2035c003005202fc02384cd00fe15940398053016a097c042804f09f231d404883f30512190424d90b5188a04040358da50f5e370c03b802f103a16cc80183cd035d0246042804709f236bc14487c10fba03e469282b9183502161ff83fd09f101fe047809501220ebc0988fd5247a01fc1ff82851b5e0b24692407f8aa6153c2a8854d0a122e045d0843b0ae9014e00080059b3e0fec17b400380061904002849b216a014c0f7806b026607d2035c047093600a405f8101058a00ba029c49b020201ac029819d1f9101ae01480bf020231140238001011e0354017829500d6121417b83fd1bad014e24d8053038a06da029c49b0c8204c485a40058a36000c2a7854d00fe00145b2846100a62d4a002c005178601fc0008c3b0a36000c2a9854f010a2d142308b41058215bc2b6820e810b000461d851b082630fc62d826b0acd01fe28d85530aa2153415a400598aa146c002805387fa0b02002c5ad0aa2153426b80530fde304c40b822d045230ac3608c188007153c2a8854d0006311c23d808509ae001403f87ea813f153c2a8882d0f463f9c3eb845901f203cc612909705ba0bb417d403797e60a64606400f8002154c2a7855107e62b6c3d187af0fae116400780f307be00bc0338dc8800700dc01e8085063a014c242800280a715442a68052810b15442a6847b010900de01b81f3193d021626b854f0aa21fac3f787d70f520c2422b4037808e133400080370346021463d8341191a019c076847b02a2032405f814b0db60a5a042c1ff00e6450404f8084834700f401b85ad0aa215340a883b70f521fbc26b84db08f61a246b140378aa2153401b8bf708f607cc5e4805393a22b6a01bc5ad0aa2153401b805313a20ee2029c47b090a0c74001c3fd1c4100062a881a304de014c0008bf70d463892000c05300020acc39587a304de000c17a8473096e090c416851b090a040416f840e8007014c00182b280a7068c2a98551007e0a041518e2508e631540768101017e0a9c1e18053019200ba153c2a3000611ca151c2a3050215442a68cb90f6a1fbc153851b02a20d3434484da854f32e4001c26f00020ff41f9800285470a04137800105ea38d462680ed197201cc395831f19250a06137800104860bd471a82810507122c182424384de154c2a8854d0912135c1218282853f38ec8ed8dec80071cac3d18003053e37b2001c7b30f7e154c2a780030afe0f7214fcdfd1be216c424283b28003068c0008319053e0fcc6f4429f8346000418b8daf1c52154c2a885b123b6000c3d783c30f463b72144c3f3054e370a000c00104df0c6418b83f31b8636948ed87bd0f620c4a120c08f01220902000c327091e190400085ad0b8232e439588110397072c3314001863200043d9872b0f7e1e8c544826f00520a8a137c5530a9e1dac2bf85b107ba0fcc6fe40018632154c2a7855104de0a241e183c100160004029857d076e1e8c3d783df05fa0a7c1968c9f0452338a14fc29f06310cb601f80ed017e056c0a3815703ea0b5401782cf02163462193c3190b5216e41938cb905660be664f91f702b60be2193c72b00061e8c54483f319010c7e3d18a88863300a418f872b0f460c6218fccb908e50c6618b84f915120d04039851b00760edc2d88322862f068c152c5b7245a0fec24b831c83470a940d1831707f60bd218bc1cf03470a940d18db3063230dc252831686330c6415281a31b6647643ec87b1051233042a98dbd078a2f9c0ad82291aa60b5463a4319834613e423b831705e2120418c4317854a068c6d984f9089a0efc1fe83170052) (ReplayFast.packedGroup 6 0xfcc1fd8e931d1e05c4412881f0ece204c58081691cee037c748405382e20fcc749404b8096393474d83f51d3a16ac74a862500423a4c2ee8cd524c22074412881f1d221ebc3b388131a523a1411491b7038239da025ce9b1d2a1894070862b030202cc4de4039a23e25da01bc02114b100ce27585ee805f06ec355401187321492007cda106c1003617782f3045d000600087588017000440740078002202a001c01103ca000c0cd80bb249a001c36681d70d9202a4005809d03ea0db4187921d034200a48399147001a003c8818233097e081c077400f83ca07d4187921d0636068405f822b010e020c01780bd08ca455c259845a801b1b340eb86c901520db4187831b017600a483980af0d06196c2ca806912e5002e18d830f028a04cc34185cd0465001e001819b03421b24366836d017649340f28029017e3274003800b033e0ebc0068bbb01b100364b7856480171b2436680a903ae02fc0e6808f07ae05840ae808704a600bc005823101f6085c34180c1097e114a005c1610d921b3411880d905e61a04229848f09e1001e001819b034202ec2a3924d03ca00a400381cd07ae05840ae9225001607f420c8ec880170a2c11840078016000e2a39149001a42fc8a38199023a046408f80bb249a079400380ad00660c3c001800f05c2062a019c03300c208e409f81f4806705541d5400d8a8e452485f80bb249a079464e81a904e2430c0bd817902ea099c862815f0636003448d915709660a4418d868f156900362a381e50352452405d924d005202fc8398033022202dc339800d12e500ce0f2854704e2430c13381a90176493401480bf0c4202dc2898672802302ec09d400f846605140a8827104ce08ca006c219010608ca005c029017e16940cf4009823a0802002c1d107a1000e0a0814d036d0006000800305ee00141fd8d9e800b000400180050b8a31ea001c009000a000c005800d05ea0d04239834d039e13e4019800f063a004423f851b15ea0b440148143029e097c0458190801f000c17a8215001d00ce00684730012000c17a81cf09f200141a0800b069a0414207849f00660c7425e821508e20d5a019c0110a360b1c063400d800a000c019800d006e1714019403787fa00dc0198009000a154c2a78551193e323464c801108fe304c02384a51682243c5a78b51079a104c19840378016002403a8005000600dc01c8c92806f002c0048075000a000c01b8d69007312d411a4037800600dc01c82d5058e0b446268d3b1b1e011c24d8c5c8073123c10140378202042c16a82c7184900ce03581cf000a31d40058d5305aa30dc01980ff058e3492019c06b039e30dc252800b1aa6001463a82d1176a35f2005c009000a00cc0358695039e13e46de8c7507fa05546db8c37001636bc15b87e10ece07a2019c009000a000c01982f5068211cc01b851b00220c7424784bd08e20b3c1c340378066000c0aa82f4806700240028003006638d464980371c3a00e423f83048073000c70e8011189a011c57a825f029a05040d583b503ea033c66c4037800600dc6268047247a040424d81631f9200a4099814d033202fc0fa83f300ed00de0018283000620b43d182cf1fce34ec81f835105ba301466c40338aa615441fe8155006638fc62a848b006e389424784bd04062de4084841702b100de0028c9f03661f743d48098806705541fe86950012002c019801118a211fc04f4033800a311c6468e210916175a005c5530aa2123c25e8b43087613c2004c0050006153c2a68009001600cc5fe84b717920ff40aa8c011786122c56d87a30f521f5c3fb81b30a4e2fdc35c848f104500ce001815b001b324c01990150a75002e00480030002153c0058d6917ba0d346ab83fd07e635b40a98d5b02ae30ac068848b1aee358c4cd91d8801700140058bc900062ff416a82c705a22f0c5ec8be1008e129462e400b8012002c2d680050006003417a8c9301da00f401987c50ece082416a825f05a231340be8d8e8067000c17a83f3053d0036002800d0682054c007c2d50a3500360048005000200348f980050002002400682d518f5003612083fd07e6054c0ab80d1001a00ec16a8f0b19020a64652400d81da02fc01f8c511826311c23f800e801700140018e3505f2301a004c00500d600249128c7502a6056c61b82d51aa5002603581cf17cd001665f8005001201ac00684f91afa354c16980388013001465f80030012363c6b481f305a63132004c009000200cc0f98037093e0ff417b851b00220c7432084bd08da0c840058322806f07cc0028cbf006e0d340c882d30a3500de0028cbf000207cc01b8c3b1b020b4c6ab4037801201d400281fb0c9608dc2dc8cbf009207fc2a7854d096a173c8b480710d7e08940bf901b16ca190c2b884e303aa197a004c009006711cc0f983f318aa37dc01d83fd1c9238fc24582988013000c00482f507e637b40058e3a80130004004803317da12dc5e784b503e62fdc35f829b1786120c01b4033801208a42068ce907e6002c664400983f60022005c0210c3e09ca004c02100120d1c68983f30c3e09cc67f40098042153c13f800906460fcc2468dfc801300842d682570c3e012a002c5b9197e0124001822d044e07ec7f1825f00162ff46038be1000a2f3c5ea8c0d0196055400687450ef620742d585df0c3e)) (q (ReplayFast.packedGroup 6 0x1ac490291070e361b8418a81ed080e00840368a5712ee296c3fc81e11476094422885e7082900be0238204805718ac017804d006e09d413b8ef31efe00ac0a88054805700bc01b82771efe09d4779803f048e3ebc3118fb10b5609f40108e69006a00ac1558761102617541c88583100204ba01bc0370c9600fa026c02f1ece013c13c804d1efd013e7b38ef3009e0b54758404f9de63d9c01f82c71e92190c7dc8fd6807f013c779803f1efe01441688f6680a3013c01f8f7f1de6014402ac2d71d610146027802f007e1d1c7bf8ef3006e00a405f82cb1e9206f407f8221046500fe0278fb1006e00fc028822b00d1014601782771e5e3ebc0378f20807f00bc0278ef3006e3d9c11c8067007e0b541638eb1034e3d22027c02d00a211a2026c2d3009a3ac201bc04f006e00b2027c04f062a3d9a027c2ff073e00bc3f282e5009e00a405f808320ba441c203808706c61b7c7d7807f0d1219847d5849f091e3eb4237833a80a309e4017404f806e00b47d78e691f4600bc010862300aa04b4779403784fa00dc0278fb1045a089c7d786231cd23c842d58768809f00bc01b8f6704ea09e431586231efe0afc1c98b0e806f3e8c01480bf00423bcc26f8faf0292016c73480371ece01447588153019213747d58fa90d12013a028cfaf0042188c04b403780423ebc02d8e6902a2188c04b8eb0805f3ec47d7862b006d008e2dd80511fca01ec25592251fe208b401481d3005e008c315915a805f16ec9128ff100f608b4255802f017601740e982290ca612ec016405d8b76115432f863f00b901ee5f7846880bb01ec02e833680ff13fc5b7407b86f601ea020c1dd008101f6123807c80732c3c21989a0804b02cc225400589ca04cc0438039004a04040028329212101ee2aa801880930c6c024407786d620aa002c84f02ce048c08080048073002401c407589da01d488580d703a6034c2f040758c1a18440c1400b8d42211c8658669055e1e3c00540378c3e00da008d16b04920042038c28d0c260a3a037c5df0b46095c40e406b993a2c32012c0250871002600180090636047c3304009801206842344009801200b4035811d023220bc07e9141234608e409f806e80d7050c27385c700d500260048071028601ac016407180ee07948298070801301dc004407180ee047c64e84f11576450c03a4009846e45a40998119023a00a405f8071236e035400440778052020c05f813f02ee00b203ac23d001d01be01480bf0d1901ae01480bf09be05da009c013044500ae01a826c802f00ac00b40698d1e08e2031c0c5134101865ba89c105422a9a02fc51f1a7d01661b183710a050116022802114b6297488f8977193a445452b8da1148613f413285211a2229445298a550bca417a022c02114ba447c4bb89db03b20d7c88a8a4309fa20a43cc882701022954090916314ba295c02b8a42808306542c9401980520fec01080450efe48442558027092e0064116867d0a7201047738f95012e3e1a027c4b103e1010621684468033489401480192422129c5d480450032010422591ef18f1010690880450032129c9018041005248143a08c788083484402284970cfa3e4490880191f2a125c7c78f970d0a11dc7c385c109b220649344019a422010400c808301921782020c1d3008216dc013804507f6049402c862b048901060208045242231fc33e404180520104022804f20f21852027c041008a4844016822920120a4c3c5844a808308a40278f971f2a3e447c38f5f00823c742d585c10d82017c408802920ba3f9c4df8b11053a084a027c045242218ac29c8244808301047c8404587f648440228019244a013c63f85b7094e0fd4243806102360f5450f86f10032478c353850500de04dc8a4899480c317f421286410c8602c202ccee705aa3d7a020cf5f0d123e5201dc9bf16e60aa4588400f80760fec0078e63008208a476d803b1ed23de47bd802120c6018c5808f6d0ec61afc80f81711edd0106118800f1cc60104399898c80773dcc7bc802900b23da47bd861d00c23c6c12d8edb00e61d2c01d803c80c3003c731822901ba016631580291ee601040078e630e66008409280cc808300a412f80411db601647ff8f6880b30fec0208edb1ef616cc05f825f001e398c3998f731ef2029c1fa8f6f1e6e177441292610ece3db47bb8067077a178401e4041801e398c1148f791e36170c13a8f7b1e4a096493440398082048a007cf791ef600e47b9861d001e02cc3158fbe807301641fd8f68801f00e421690630276008452c854b228e15e400740399ee603840108039030101660c48f7a80a7079408f80ea8097085c1cc830b041a3ee2024c4e709f5001620b8004807b00f402583fd1d2900f603480611d1e3a7401e8e770092012c74a8e9b0c3e06240298e4d103a207c07682290ee23f9c4098e8502d21dcc7488e890b3e09d402c8147193a0984225403d80423a3c01e8e9b00a640c46a340699d363a640308e8f1d2e121474e85b107661e9c80f805380963a54010861f00a5018602583fb1d29012e0308e8f085a012a030c0691c9a3a741d886791cee08a40308e9a80d33a740c48e9a80c33a3c742825b1cee1874030827509823a22030ce850b863a3c30e92690eb6205413e827f203e3a242d180930ef9016630b8e9d00423a6c315843d007e) (ReplayFast.packedGroup 6 0x71c18681ea802f0e4401d80131316001c1838ce50272265c027833f0562000c0128089007a43ec0b6811505ce009c0d6812b0a5e26dc22592050a6a3d0a009c3911fa204e405f830f0095001e023810f07223f4409c823d002e007c15486990dd6262c07e80ff005e0e4401d866d055233947e88139070243ec3cb8007002617fc4cb909d1365007e67283910076011c0878fd1027208f400b82a91316007c15780ff23320b841238989051a022410890fb240e27aa00fc98b07223f4409c801f005f25b4001821f009d007e1c8803b1fa204e40ed8013132e01f403b89b90326270200bc3910076043c7e88139137a2b1400b801f004200640728b750006004c0444017937a011c1c88fd10272004407f9199140e0b846624009808e0e444de8fd10272002407f82e101fa1bc400b9199004233141a98088802f0c4409a40098272002410b82e280130e444de81391fa2007c0108019158a0ac400b816d0011007e19e833f03d62bb200bc31b158a0c0479f8017001300245034017872226f40108019158a0c0408781df030e0dec0248b5f10aa063c3c4401382da0c046728a4680230abc1548a91158a33941c8803b027202fc81f835321f600843cd8019057a0aec3c3816d10aa165c2ce858f003e040c0138b5f07a60282006c0bf042e0c3c6e890cb03ce0e64008800d002600bc00b403f855e0d0c0b68391055247843c687971efa00fc183803a807f04e4180919f158900861c88fd10552077c09c82470c9600fc0448021074e2b140228b67030a01f461e82af16ea0c0438383950f361e1c8c38040808b0e4401f808900423f4415481df027202fc0b7804503d60dac5ba87070d3e156c0d6831b00e901161c8803f011205bc1548fd10272091c01083a7158a42745a480c30c96077c1578301008706e4020c08d16bd00fe1c880a4804333941c8803b02723f44123864b0552077c18390fb0f361e643c38827004245ac562803f16ea1ab41b5809b00ed00fe33683070a0202042668b6700fa0abc021918716bd0086672839100760c1c87d879b10621e1c3c08fd105520a7409c8021021a2dd412a8b6700fa0abc16d82d902260c3c562866d177a27ac28c8129024d00960018035002a3f44016810d00620bfc044827d00420c6c01d8025131626848b989970cda0ac40ed839502da009c3cd879d0f2e06c417389b30f0e1e543c686d70d4a06d409589eb064a1edc2468410804b005401a800301120bfc7e8802d021a0c6c01d80ab0062076400c816d004a2adc1588027160a00fc0618bbd00031e1c000403f802a00d4001808905fe3f44016810d063600ec00c8025161e1c240188ab702da0ac40138b050bfe19b45c68b0b02562c2429a803f03de13941ba403f960a00e4587844b1eaa187c7a94027a31205ac108823b226e27aa012c035002a000c0448fd1005a043400c81d905fe0c6c01d803105524354562879b0f2e0ac43c3878d13d60c94108823b007d006656c82a915d9005e01a802d002e0c6c05f823104361aba00bc0190456005a00cc231006a00540018089005a02fc10b821b047a00f408a86210359005e01f80170462000c1198151006a00b48c480151fa2079c4c18031004202fc13b8019004e022408a81ad0a8614bc0ad82210cd60094233877f1be900fe00b82310466054401a802d231200547e88983051a0a3c0df86f10c220c3c0ad873506de0094122803f0b1e196c15e8abb081500fe7e8802d051a02e401f82e0802f00d400a8fd1005a08341058275211201cc00b8697051a00fe2cc81c7039a130a00bc02d0c96000c35c8021042e0864113823d034a00c47b18f651eba187c2fb912124d50046105820d042e004200ac035005a182400a9147005a2afc0224015806a00b48f78dd1006a00b455f80f5031a40748f78609228e08f400a8b0d13762b0c1318b7106aa077c1ca8247007e1e6c14782e916b9005601a802d0c12451c55f80f523de4074315842d047a005400b8989007e1814071804d0082015c2858e3680832adc4b58b10802f00d411e802d017e44fc0278041002e0134028803715b1014602b80bb0a0501365898b7704ba38da020d13f047a01345898b7716b2135471b4017847a417c00b8041044208ec02980f0809b08f40268b5700be2c42026c2650099005e2708016809b2ba40728ac08083192c8308660807f442c12381c7039a192c8844037956e03945884035a22a00d4883871b0d620c540f68469080e008401b806d019a295c4bb8a5b01b610bc0b581e100ca28ec2748251010e114201bc035220e1c6c37f8469067a1ac418a81ed080e02fc3f28363007e0134217866702d6016411d804f00822dd45bb8ac915e210d401b83a88083013c0ee80bf00822bb45778ab3086a00dc12840418a4602fc7ba8041006e46ea027c98b137e265c07289c0809b0184026804f03ba148c03c403f96da26ec13182a1085e2a8201ad1070e361ac418a8469080e481401a87e506c600fc030804d009e3dd45b689bb05422a82027c96d140e0a844ee404d95da265c1508a84807f481418a87e50e360d8c03f86ff03da02fc13e87f90cce016413181dd006e15a43ff87fb0f0e1f1c01f89c116ea2b245a68af10c4e0c0c8fd88550f6d00fe0ee8251158a2acc3e6898a806f133426a85a115822ba40728b58806b))) (q (q (ReplayFast.packedGroup 5 0x2345828b09018619bc095800105d500460048007006a00b47e8909d160a17fc123864b001a08640058ab7015602fc18d801d12e2023403a808907c62c240d68115187a19bc589870312fe2c2c03e83ef207e306c88983f11c29003618d80351fa2001c0169189160a00e4342800b156e09f411b8231041a082c1278ad9056200342258023005600447a98f190b8616b47fe8c4e802300d4005802d1fa208c4106820b049e4872006c0351fa208c4106802d017e0e643388a1d046d002e01a802d233e00d4003800b00221574035400b801200d401d8709000e02240098ad9070600240038035005a10bc58285ff042e3f44187800d00162c4a009c0351fa2004c0164011806a00b47e88011002f00d405240118022004e123916e802300d40448007161a00244d0802d1fa22b643e6800d162500260038035161d001e1c88fd1027202fc0038009002e0044123864b074e262c031801f13820d54906879b0f3a1e1c3aa801d063601d40468089035a26dc83e918713720abc03e40118012005c4de8007072204e44cb833f0022192c1d3898b00c61c443cd878710aa02344db40118012265c1c8823b0026262c0318011002f078c0ed89bb193a25b2008c39105620cfc00489bd00421c444e0879700061e3419280888013001c1c8813903be0aa400480110032005c11d919f067e0e445628301056200845ba8003004a022401e8325022a1e340d687970a5e065a010c2b106020cfc546920c802f0e4400880190552077c00381390c9605ac1d38b49158a030c1808017140e000c5ba92090081005e56282b102da010a008c2a9000e0e447e88139048e00841d38016800f0e447e88139000e004410b802f048e0084146828f067a071c896402f82720e440088217000e0aa40ef803b060e006419f90d50f2e1e340178b75006601c409e823b16be0cac2908a07193a2db2019c39100760c1c00381df055200bc5ba8019067e1a8429b851121aa1e5c3c68fd10272004410b81e7085e0abc7e3803f208640a45038b6704761994051828e805f0e4409c8011001a3f42008c0070552077c1c8803b060e04e413e8ac5005e006419f82b101ca43545ba879b0f2e000c01287870f1a02248fd8855064a00443db823b0c963d02017c00705520e447e881390042005e00f835516e9001e1c8803b060e33947e881390026005c00f89c106aa001c10f807d011226e412690fa800f0e4409c8fd10026005c00f89c106aa091c672903f000e087411f827b01120cbc0ed834513721b0c2e84007872200ec00981391fa20c1c00b801f213a001c4de86610c8629346cb80330895007e61e836b0376) (ReplayFast.packedGroup 3 0x160008035001608f400480071fa200b405f8c9d03de00340078011176e325c0028366802302fc0e186671461003601a8007000200b47e8800b134200ec64e8089001a007c2758660801b07640f78c9d047a2adc56c8031006e0ac40b68b13004e0dbc58284e5018606e45844009801200d4000803b0e12001c0058ab713423f4401680251626039456c823f0112181412a8b0b00fa40fc3624001802e00d4003801115b20034108800b156e02ac4d0802d011207640b6801305620002009c0351fa200b4006821b04960a1c05f86af006a001c4d0808903b2004456c8fd1005a0024589870302e61ad2000c64b02d6)) (q (ReplayFast.packedGroup 2 0x14586816503c2000c26682508007001c01a89a1000a05945868001001608f4004803b156e00b4007851715a625d40068ad9057a00dc1588b131e86000c2258089006205b4013400d800e00d4000803b000a2c34004800b047a003c56981330a2e26840b28fd1005a02fc123801f0c96137c397801b0a7d) (ReplayFast.packedGroup 0 0x52005401a80010076001c0058ab71342))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27125 : (runProg 6 (evenMask 217) (s27125,get4 s27125 0) p27125).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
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
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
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
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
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
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6403 := (m.poolC false [24, 27] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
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
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  intro h24 h26 h36 h70 h76 h84 h88 h90 h100 h102 h116 h118 h122
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s27125 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3761,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z5151 u36 36) u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R u102 Z1971 102) u118 118),Z6015,(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨(R u63 Z2826 63),Z6630,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u84 Z173 84),Z4146,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u24 Z1133 24),Z5440,(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨Z2143,Z6203,Z2143,Z2143⟩,⟨(R u127 Z3063 127),(R Z7050 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4536,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u26 Z1395 26),Z5704,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2326,Z6320,Z2326,Z2326⟩,⟨(R u63 Z3265 63),(R Z7270 u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4802,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5823,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2511 49),Z6499,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3566,Z7692,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3813,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z953 84),Z5182,(R u84 Z953 84),(R u84 Z953 84)⟩,⟨Z2022,Z6112,Z2022,Z2022⟩,⟨(R u24 Z2874 24),Z6659,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R u102 (R u70 Z277 70) 102),Z4262,(R u102 (R u70 Z277 70) 102),(R u102 (R u70 Z277 70) 102)⟩,⟨(R u24 Z1192 24),(R (R Z5469 u36 36) u100 100),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2175,(R Z6224 u116 116),Z2175,Z2175⟩,⟨(R u63 Z3128 63),Z7119,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u76 Z500 76),(R (R Z4584 u36 36) u100 100),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1464,Z5733,Z1464,Z1464⟩,⟨Z2361,Z6408,Z2361,Z2361⟩,⟨(R u127 Z3297 127),Z7355,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u70 Z714 70),(R (R Z4849 u36 36) u100 100),(R u70 Z714 70),(R u70 Z714 70)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5853,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2536 113),Z6536,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3620,(R (R Z7730 u116 116) u118 118),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3875,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1045,Z5356,Z1045,Z1045⟩,⟨Z2066,Z6140,Z2066,Z2066⟩,⟨(R u122 (R u113 Z2946 113) 122),(R Z6692 u116 116),(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨(R u15 Z308 15),Z4360,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1286 u90 90),(R (R Z5610 u36 36) u100 100),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2229,Z6255,Z2229,Z2229⟩,⟨(R Z3199 u58 58),Z7177,(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨(R u76 Z594 76),Z4678,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1502,(R (R Z5761 u36 36) u100 100),Z1502,Z1502⟩,⟨Z2390,Z6436,Z2390,Z2390⟩,⟨Z3392,Z7569,Z3392,Z3392⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4867 u36 36) u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1786 u36 36),Z5958,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2597 49),(R Z6562 u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3666,Z7808,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4010 u36 36) u100 100),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1077 24),Z5398,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2110,Z6172,Z2110,Z2110⟩,⟨(R u122 (R Z3014 u90 90) 122),Z6818,(R u122 (R Z3014 u90 90) 122),(R u122 (R Z3014 u90 90) 122)⟩⟩,⟨⟨(R u24 Z372 24),(R (R Z4476 u36 36) u100 100),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1355,Z5659,Z1355,Z1355⟩,⟨(R u76 Z2272 76),(R Z6282 u116 116),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u127 Z3249 127),Z7238,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u76 Z614 76),Z4724,(R u76 Z614 76),(R u76 Z614 76)⟩,⟨Z1520,(R (R Z5777 u36 36) u100 100),Z1520,Z1520⟩,⟨Z2475,Z6468,Z2475,Z2475⟩,⟨Z3489,Z7638,Z3489,Z3489⟩⟩,⟨⟨(R u15 Z767 15),Z5095,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1894 u38 38),Z5987,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2719 49),(R Z6596 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3706⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3765,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z887 u20 20),(R (R Z5155 u36 36) u100 100),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1989,(R Z6020 u116 116),Z1989,Z1989⟩,⟨(R u127 Z2841 127),Z6635,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),Z4160,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨Z1168,Z5449,Z1168,Z1168⟩,⟨Z2151,Z6208,Z2151,Z2151⟩,⟨Z3091,Z7070,Z3091,Z3091⟩⟩,⟨⟨(R u65 Z450 65),Z4546,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u84 Z1425 84),(R (R Z5711 u36 36) u100 100),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2343,Z6334,Z2343,Z2343⟩,⟨(R u63 Z3269 63),Z7278,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z678,Z4827,Z678,Z678⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5838,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2524 49),Z6508,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3578,Z7700,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3830,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z999 84),Z5189,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2028,Z6122,Z2028,Z2028⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),(R Z6667 u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u70 Z284 70),Z4272,(R u70 Z284 70),(R u70 Z284 70)⟩,⟨(R u24 Z1202 24),Z5485,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u122 Z2181 122),Z6234,(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨(R u127 Z3152 127),Z7123,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z529 15),Z4630,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1470,Z5738,Z1470,Z1470⟩,⟨(R u102 Z2376 102),Z6414,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3317,Z7439,Z3317,Z3317⟩⟩,⟨⟨Z720,Z4854,Z720,Z720⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5857,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2541,Z6542,Z2541,Z2541⟩,⟨Z3637,Z7748,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3881,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1052,Z5369,Z1052,Z1052⟩,⟨Z2076,Z6148,Z2076,Z2076⟩,⟨(R u113 Z2955 113),(R (R Z6703 u116 116) u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4432 u36 36) u100 100),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u26 Z1291 26),(R (R Z5616 u36 36) u100 100),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2240,Z6263,Z2240,Z2240⟩,⟨(R u122 Z3210 122),Z7192,(R u122 Z3210 122),(R u122 Z3210 122)⟩⟩,⟨⟨(R u76 Z601 76),Z4690,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u26 Z1506 26),(R (R Z5765 u36 36) u100 100),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2397,(R Z6442 u118 118),Z2397,Z2397⟩,⟨Z3415,Z7590,Z3415,Z3415⟩⟩,⟨⟨(R u79 Z749 79),Z4885,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1791,Z5963,Z1791,Z1791⟩,⟨(R u113 Z2633 113),Z6571,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4026,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1085,Z5402,Z1085,Z1085⟩,⟨Z2122,Z6184,Z2122,Z2122⟩,⟨Z3018,Z6841,Z3018,Z3018⟩⟩,⟨⟨(R u70 Z383 70),Z4494,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨Z1366,(R (R Z5665 u36 36) u100 100),Z1366,Z1366⟩,⟨Z2280,(R Z6287 u118 118),Z2280,Z2280⟩,⟨(R u127 Z3253 127),Z7243,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z618,Z4753,Z618,Z618⟩,⟨Z1534,(R (R Z5781 u36 36) u100 100),Z1534,Z1534⟩,⟨Z2479,Z6475,Z2479,Z2479⟩,⟨Z3498,Z7647,Z3498,Z3498⟩⟩,⟨⟨(R u79 Z788 79),Z5120,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u102 Z1900 102),Z5992,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2744 113),Z6607,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3793,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z917,Z5169,Z917,Z917⟩,⟨Z2003,Z6102,Z2003,Z2003⟩,⟨(R u127 Z2850 127),(R Z6642 u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z4170,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R Z1179 u88 88),Z5456,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2166,Z6214,Z2166,Z2166⟩,⟨(R u122 Z3100 122),Z7109,(R u122 Z3100 122),(R u122 Z3100 122)⟩⟩,⟨⟨(R u26 Z465 26),(R (R Z4564 u36 36) u100 100),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R u84 Z1429 84),(R (R Z5715 u36 36) u100 100),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2348,(R Z6342 u118 118),Z2348,Z2348⟩,⟨(R u63 Z3273 63),(R Z7285 u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z693 u6 6),Z4835,(R Z693 u6 6),(R Z693 u6 6)⟩,⟨Z1606,Z5843,Z1606,Z1606⟩,⟨(R u113 Z2528 113),Z6516,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3593,Z7713,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z35,Z3860,Z35,Z35⟩,⟨(R (R (R u84 Z1018 84) u88 88) u116 116),Z5316,(R (R (R u84 Z1018 84) u88 88) u116 116),(R (R (R u84 Z1018 84) u88 88) u116 116)⟩,⟨Z2039,Z6127,Z2039,Z2039⟩,⟨(R (R (R Z2911 u88 88) u116 116) u118 118),Z6676,(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R (R Z2911 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u102 (R u70 Z288 70) 102),Z4298,(R u102 (R u70 Z288 70) 102),(R u102 (R u70 Z288 70) 102)⟩,⟨(R u26 Z1236 26),Z5507,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2191,Z6243,Z2191,Z2191⟩,⟨(R u127 Z3163 127),Z7130,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4650,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1481,Z5744,Z1481,Z1481⟩,⟨Z2381,Z6422,Z2381,Z2381⟩,⟨Z3324,(R Z7451 u118 118),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z731 15),Z4858,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1712,Z5863,Z1712,Z1712⟩,⟨(R u49 Z2547 49),Z6548,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3644,(R Z7752 u118 118),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3978,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1063,(R (R Z5375 u36 36) u100 100),Z1063,Z1063⟩,⟨Z2086,Z6155,Z2086,Z2086⟩,⟨(R u122 Z2994 122),Z6749,(R u122 Z2994 122),(R u122 Z2994 122)⟩⟩,⟨⟨(R u79 Z335 79),Z4458,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u26 Z1299 26),Z5639,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2245,Z6268,Z2245,Z2245⟩,⟨(R Z3227 u118 118),(R Z7199 u116 116),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u76 Z605 76),Z4704,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u26 Z1511 26),(R (R Z5769 u36 36) u100 100),(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6454,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3452,Z7613,Z3452,Z3452⟩⟩,⟨⟨(R u79 Z753 79),Z4892,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1813 u100 100),Z5968,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2645 u116 116),Z6576,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4040,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1094,Z5408,Z1094,Z1094⟩,⟨Z2133,Z6192,Z2133,Z2133⟩,⟨(R u127 Z3045 127),(R Z6861 u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z404 u88 88),Z4510,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1381,(R (R Z5671 u36 36) u100 100),Z1381,Z1381⟩,⟨(R Z2289 u100 100),Z6304,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R u127 Z3257 127),Z7248,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4767,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1541,(R (R Z5785 u36 36) u100 100),Z1541,Z1541⟩,⟨Z2497,(R Z6482 u116 116),Z2497,Z2497⟩,⟨Z3517,Z7667,Z3517,Z3517⟩⟩,⟨⟨(R u79 Z792 79),Z5131,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u102 Z1952 102),Z5998,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R Z2774 u38 38),Z6615,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3799,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z949 84),Z5176,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z2013,Z6107,Z2013,Z2013⟩,⟨Z2860,(R Z6647 u118 118),Z2860,Z2860⟩⟩,⟨⟨(R u65 Z237 65),Z4180,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u24 Z1185 24),Z5463,(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2171,Z6219,Z2171,Z2171⟩,⟨Z3124,Z7114,Z3124,Z3124⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z4572 u36 36) u100 100),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u76 Z1439 76),Z5727,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2354,Z6403,Z2354,Z2354⟩,⟨(R u127 Z3293 127),Z7325,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u70 Z702 70),Z4842,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R Z1654 u88 88),Z5848,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2532 113),(R Z6527 u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3615,(R Z7721 u118 118),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3866,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R u84 Z1022 84) u88 88) u116 116),Z5341,(R (R (R u84 Z1022 84) u88 88) u116 116),(R (R (R u84 Z1022 84) u88 88) u116 116)⟩,⟨(R (R Z2053 u36 36) u38 38),Z6132,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u49 Z2932 49),(R Z6682 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u102 (R u70 Z292 70) 102),Z4308,(R u102 (R u70 Z292 70) 102),(R u102 (R u70 Z292 70) 102)⟩,⟨Z1280,Z5601,Z1280,Z1280⟩,⟨Z2212,Z6250,Z2212,Z2212⟩,⟨Z3177,Z7153,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z555 79),Z4662,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1497,Z5748,Z1497,Z1497⟩,⟨(R u102 Z2385 102),Z6430,(R u102 Z2385 102),(R u102 Z2385 102)⟩,⟨Z3352,(R Z7472 u118 118),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4863 u36 36) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1736 u36 36),Z5883,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u122 (R u113 Z2576 113) 122),Z6556,(R u122 (R u113 Z2576 113) 122),(R u122 (R u113 Z2576 113) 122)⟩,⟨Z3651,(R Z7773 u116 116),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3998,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1072,(R (R Z5379 u36 36) u100 100),Z1072,Z1072⟩,⟨Z2105,(R Z6162 u118 118),Z2105,Z2105⟩,⟨(R u122 Z3005 122),(R Z6762 u118 118),(R u122 Z3005 122),(R u122 Z3005 122)⟩⟩,⟨⟨(R u79 Z344 79),Z4468,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R u26 Z1310 26) u58 58),(R (R Z5653 u36 36) u100 100),(R (R u26 Z1310 26) u58 58),(R (R u26 Z1310 26) u58 58)⟩,⟨(R (R Z2266 u12 12) u36 36),Z6275,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨(R u63 Z3239 63),Z7231,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u76 Z610 76),Z4712,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1516,(R (R Z5773 u36 36) u100 100),Z1516,Z1516⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6460,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3460,Z7623,Z3460,Z3460⟩⟩,⟨⟨(R u15 Z760 15),Z4902,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1871,Z5979,Z1871,Z1871⟩,⟨Z2700,Z6588,Z2700,Z2700⟩,Z3699⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4138,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u70 Z1119 70),Z5414,(R u70 Z1119 70),(R u70 Z1119 70)⟩,⟨Z2137,Z6198,Z2137,Z2137⟩,⟨(R u127 Z3056 127),Z7042,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4515 u36 36) u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1390,Z5693,Z1390,Z1390⟩,⟨Z2303,Z6312,Z2303,Z2303⟩,⟨(R u127 Z3261 127),(R Z7255 u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4792,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1548 u90 90),Z5817,(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨Z2504,(R Z6488 u118 118),Z2504,Z2504⟩,⟨Z3536,(R Z7679 u116 116),Z3536,Z3536⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5141,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1961 102),Z6008,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R Z2778 u38 38),(R Z6620 u116 116),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3762,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5152 u36 36) u100 100),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1977,Z6016,Z1977,Z1977⟩,⟨(R u127 Z2834 127),Z6631,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u84 (R u76 Z175 76) 84),Z4148,(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨(R u24 Z1135 24),Z5441,(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2145,Z6204,Z2145,Z2145⟩,⟨Z3068,(R Z7051 u118 118),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z446 65),Z4538,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1398 26),Z5706,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2327,Z6323,Z2327,Z2327⟩,⟨(R u63 Z3266 63),Z7273,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4803 u36 36) u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5824,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2514 49),Z6500,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3572,Z7693,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3816,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z960,Z5183,Z960,Z960⟩,⟨Z2024,Z6118,Z2024,Z2024⟩,⟨(R u24 Z2875 24),Z6660,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u70 Z281 70),Z4266,(R u70 Z281 70),(R u70 Z281 70)⟩,⟨(R u24 Z1196 24),(R (R Z5470 u36 36) u100 100),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨(R u122 Z2176 122),(R Z6226 u118 118),(R u122 Z2176 122),(R u122 Z2176 122)⟩,⟨(R u63 Z3136 63),Z7120,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z4588 u36 36) u100 100),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1465,Z5734,Z1465,Z1465⟩,⟨Z2364,Z6410,Z2364,Z2364⟩,⟨(R u127 Z3298 127),Z7412,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u70 Z715 70),Z4851,(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5854,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2537 113),Z6538,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3632,Z7734,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3878,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1046,(R (R Z5363 u36 36) u100 100),Z1046,Z1046⟩,⟨(R u102 Z2070 102),Z6143,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u122 (R u113 Z2947 113) 122),(R Z6695 u118 118),(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨(R u15 Z309 15),Z4364,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1287,(R (R Z5613 u36 36) u100 100),Z1287,Z1287⟩,⟨Z2236,Z6256,Z2236,Z2236⟩,⟨(R Z3200 u58 58),Z7178,(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R u76 Z595 76),Z4680,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1503,(R (R Z5762 u36 36) u100 100),Z1503,Z1503⟩,⟨(R u102 Z2391 102),(R Z6438 u116 116),(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨Z3395,Z7571,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z746 79),Z4877,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1787 u36 36),Z5959,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2598 49),(R Z6563 u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3668,(R (R Z7830 u116 116) u118 118),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4012 u36 36) u100 100),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1078 24),Z5399,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2112,Z6174,Z2112,Z2112⟩,⟨(R u122 (R Z3015 u90 90) 122),Z6824,(R u122 (R Z3015 u90 90) 122),(R u122 (R Z3015 u90 90) 122)⟩⟩,⟨⟨(R u24 Z373 24),Z4482,(R u24 Z373 24),(R u24 Z373 24)⟩,⟨Z1356,Z5660,Z1356,Z1356⟩,⟨Z2274,(R Z6283 u116 116),Z2274,Z2274⟩,⟨(R u127 Z3250 127),Z7239,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u76 Z615 76),Z4726,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1528,(R (R Z5778 u36 36) u100 100),Z1528,Z1528⟩,⟨Z2476,Z6471,Z2476,Z2476⟩,⟨Z3491,(R Z7640 u116 116),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z768 15),Z5101,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1896 u38 38),Z5988,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2738 113),Z6602,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3767,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u84 Z902 84),(R (R Z5156 u36 36) u100 100),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1990,(R Z6022 u118 118),Z1990,Z1990⟩,⟨(R u127 Z2846 127),Z6636,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z212 1),Z4162,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1174,Z5450,Z1174,Z1174⟩,⟨Z2154,Z6210,Z2154,Z2154⟩,⟨(R Z3092 u58 58),Z7071,(R Z3092 u58 58),(R Z3092 u58 58)⟩⟩,⟨⟨(R u65 Z452 65),Z4548,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u76 Z1426 76),(R (R Z5712 u36 36) u100 100),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2344,Z6336,Z2344,Z2344⟩,⟨(R u63 Z3270 63),Z7279,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z684,(R (R Z4828 u36 36) u100 100),Z684,Z684⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5839,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2525 113),Z6512,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3579,(R Z7703 u118 118),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3837,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1004 84),Z5191,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2029,Z6123,Z2029,Z2029⟩,⟨(R (R (R Z2908 u88 88) u116 116) u118 118),(R Z6668 u118 118),(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R (R Z2908 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u70 Z285 70),(R (R Z4274 u36 36) u100 100),(R u70 Z285 70),(R u70 Z285 70)⟩,⟨(R u24 (R Z1204 u20 20) 24),Z5500,(R u24 (R Z1204 u20 20) 24),(R u24 (R Z1204 u20 20) 24)⟩,⟨(R u122 Z2182 122),Z6235,(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R u127 Z3153 127),Z7124,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4634,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1471,Z5739,Z1471,Z1471⟩,⟨Z2377,Z6416,Z2377,Z2377⟩,⟨Z3318,(R Z7442 u118 118),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z726 15),Z4855,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5858,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2542 49),Z6543,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3639,Z7749,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3882,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1053,Z5370,Z1053,Z1053⟩,⟨(R Z2081 u100 100),Z6150,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u113 Z2956 113),(R (R Z6704 u116 116) u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z328 79),Z4438,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u26 Z1293 26),Z5633,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2241,Z6264,Z2241,Z2241⟩,⟨(R u122 Z3215 122),Z7193,(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩,⟨⟨(R u76 Z602 76),Z4696,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u26 Z1507 26),(R (R Z5766 u36 36) u100 100),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2401,(R Z6443 u118 118),Z2401,Z2401⟩,⟨Z3417,Z7592,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z750 79),Z4888,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1808,Z5964,Z1808,Z1808⟩,⟨(R u113 Z2634 113),Z6572,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4030,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1087 24),Z5404,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2125,Z6186,Z2125,Z2125⟩,⟨(R u63 Z3024 63),(R Z6845 u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u70 Z390 70),Z4496,(R u70 Z390 70),(R u70 Z390 70)⟩,⟨Z1367,(R (R Z5668 u36 36) u100 100),Z1367,Z1367⟩,⟨(R u76 Z2281 76),(R Z6288 u118 118),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u127 Z3254 127),Z7244,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4757,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1535,(R (R Z5782 u36 36) u100 100),Z1535,Z1535⟩,⟨Z2491,Z6476,Z2491,Z2491⟩,⟨Z3500,Z7653,Z3500,Z3500⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z5121,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1911,Z5994,Z1911,Z1911⟩,⟨(R u113 Z2745 113),Z6608,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3794,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z940 u20 20),Z5172,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2004,Z6103,Z2004,Z2004⟩,⟨(R u127 Z2852 127),(R Z6643 u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z4172,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R Z1180 u88 88),Z5458,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u122 Z2168 122),Z6215,(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨(R u122 Z3109 122),Z7110,(R u122 Z3109 122),(R u122 Z3109 122)⟩⟩,⟨⟨(R u26 Z476 26),(R (R Z4565 u36 36) u100 100),(R u26 Z476 26),(R u26 Z476 26)⟩,⟨(R u76 Z1430 76),(R (R Z5716 u36 36) u100 100),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2349,(R Z6343 u118 118),Z2349,Z2349⟩,⟨(R u63 Z3274 63),(R (R Z7290 u116 116) u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z694,Z4836,Z694,Z694⟩,⟨(R u24 Z1617 24),Z5844,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2529 113),Z6520,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3596,Z7714,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3861,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R u84 Z1019 84) u88 88) u116 116),(R (R Z5317 u36 36) u100 100),(R (R (R u84 Z1019 84) u88 88) u116 116),(R (R (R u84 Z1019 84) u88 88) u116 116)⟩,⟨Z2040,Z6128,Z2040,Z2040⟩,⟨Z2912,(R Z6678 u116 116),Z2912,Z2912⟩⟩,⟨⟨(R u102 (R u70 Z289 70) 102),Z4300,(R u102 (R u70 Z289 70) 102),(R u102 (R u70 Z289 70) 102)⟩,⟨Z1273,(R (R Z5588 u36 36) u100 100),Z1273,Z1273⟩,⟨Z2203,Z6244,Z2203,Z2203⟩,⟨(R u127 Z3164 127),Z7132,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4652,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1494,Z5745,Z1494,Z1494⟩,⟨(R u102 Z2382 102),Z6423,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3326,(R Z7458 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4860 u36 36) u100 100),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5865,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u49 Z2548 49),Z6551,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3645,Z7754,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z88,Z3986,Z88,Z88⟩,⟨Z1069,(R (R Z5376 u36 36) u100 100),Z1069,Z1069⟩,⟨Z2095,Z6156,Z2095,Z2095⟩,⟨(R u122 Z2997 122),Z6753,(R u122 Z2997 122),(R u122 Z2997 122)⟩⟩,⟨⟨(R u79 Z340 79),Z4460,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u26 Z1300 26),Z5647,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2248,Z6271,Z2248,Z2248⟩,⟨(R u63 Z3235 63),(R Z7200 u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u76 Z606 76),Z4706,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u26 Z1512 26),(R (R Z5770 u36 36) u100 100),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6455,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3454,(R Z7615 u116 116),Z3454,Z3454⟩⟩,⟨⟨(R u79 Z754 79),Z4894,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1814 u100 100),Z5970,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2668 u36 36),Z6580,(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3694⟩⟩,⟨⟨⟨Z139,Z4046,Z139,Z139⟩,⟨Z1107,Z5411,Z1107,Z1107⟩,⟨Z2134,Z6194,Z2134,Z2134⟩,⟨(R u127 Z3049 127),(R Z6866 u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z406,Z4512,Z406,Z406⟩,⟨Z1382,Z5683,Z1382,Z1382⟩,⟨Z2295,Z6308,Z2295,Z2295⟩,⟨(R u127 Z3258 127),Z7250,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4784,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1542,(R (R Z5786 u36 36) u100 100),Z1542,Z1542⟩,⟨Z2501,(R Z6483 u116 116),Z2501,Z2501⟩,⟨Z3519,Z7668,Z3519,Z3519⟩⟩,⟨⟨(R u79 Z793 79),Z5135,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u102 (R u70 Z1954 70) 102),Z5999,(R u102 (R u70 Z1954 70) 102),(R u102 (R u70 Z1954 70) 102)⟩,⟨Z2775,Z6616,Z2775,Z2775⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3800,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z950 84),Z5177,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2015,Z6108,Z2015,Z2015⟩,⟨Z2870,(R Z6648 u118 118),Z2870,Z2870⟩⟩,⟨⟨(R u65 Z239 65),Z4184,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 Z1186 24),(R (R Z5466 u36 36) u100 100),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨(R u122 Z2172 122),Z6220,(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨(R u63 Z3125 63),(R Z7115 u116 116),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u76 Z489 76),(R (R Z4574 u36 36) u100 100),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5728,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨Z2355,Z6404,Z2355,Z2355⟩,⟨(R u127 Z3294 127),Z7338,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u70 Z705 70),Z4843,(R u70 Z705 70),(R u70 Z705 70)⟩,⟨Z1655,Z5849,Z1655,Z1655⟩,⟨(R u113 Z2533 113),(R Z6528 u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3616,Z7723,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3868,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1023,(R (R Z5342 u36 36) u100 100),Z1023,Z1023⟩,⟨(R u102 Z2058 102),Z6135,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R Z2935 u58 58),(R Z6683 u118 118),(R Z2935 u58 58),(R Z2935 u58 58)⟩⟩,⟨⟨(R u102 (R u70 Z293 70) 102),Z4312,(R u102 (R u70 Z293 70) 102),(R u102 (R u70 Z293 70) 102)⟩,⟨(R Z1282 u90 90),Z5602,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2214,Z6251,Z2214,Z2214⟩,⟨Z3191,(R Z7155 u116 116),Z3191,Z3191⟩⟩,⟨⟨(R u79 Z556 79),Z4664,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1499,Z5749,Z1499,Z1499⟩,⟨Z2386,Z6431,Z2386,Z2386⟩,⟨Z3355,(R Z7481 u118 118),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4864 u36 36) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1737 u38 38),Z5890,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2577 113),(R Z6558 u116 116),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3661,(R Z7774 u118 118),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4002,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1074,(R (R Z5380 u36 36) u100 100),Z1074,Z1074⟩,⟨Z2107,(R Z6163 u118 118),Z2107,Z2107⟩,⟨(R u122 Z3008 122),(R Z6777 u118 118),(R u122 Z3008 122),(R u122 Z3008 122)⟩⟩,⟨⟨(R u79 Z346 79),Z4470,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R u26 Z1311 26) u58 58),Z5656,(R (R u26 Z1311 26) u58 58),(R (R u26 Z1311 26) u58 58)⟩,⟨(R (R Z2267 u12 12) u36 36),Z6276,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨(R u63 Z3242 63),Z7233,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u76 Z611 76),Z4716,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u26 Z1517 26),(R (R Z5774 u36 36) u100 100),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6463,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3463,Z7633,Z3463,Z3463⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z5078 u36 36) u100 100),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1886,Z5980,Z1886,Z1886⟩,⟨(R u49 Z2701 49),(R Z6590 u116 116),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3701⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z4140,(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨(R (R Z1124 u88 88) u118 118),Z5432,(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨Z2138,Z6199,Z2138,Z2138⟩,⟨(R u127 Z3057 127),Z7044,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4516 u36 36) u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1392,Z5694,Z1392,Z1392⟩,⟨Z2304,Z6314,Z2304,Z2304⟩,⟨(R u127 Z3262 127),(R Z7262 u116 116),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4795,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1549 u90 90),Z5818,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨Z2505,Z6494,Z2505,Z2505⟩,⟨Z3545,(R Z7680 u118 118),Z3545,Z3545⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5145,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 (R u70 Z1963 70) 102),Z6010,(R u102 (R u70 Z1963 70) 102),(R u102 (R u70 Z1963 70) 102)⟩,⟨(R Z2779 u38 38),(R Z6622 u118 118),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3763,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5153 u36 36) u100 100),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1978,(R Z6018 u116 116),Z1978,Z1978⟩,⟨(R u127 Z2837 127),Z6632,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u84 Z179 84),(R (R Z4150 u36 36) u100 100),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1155,(R (R Z5444 u36 36) u100 100),Z1155,Z1155⟩,⟨Z2147,Z6206,Z2147,Z2147⟩,⟨Z3071,Z7056,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z447 65),Z4539,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1401,(R (R Z5709 u36 36) u100 100),Z1401,Z1401⟩,⟨Z2328,Z6327,Z2328,Z2328⟩,⟨(R u63 Z3267 63),(R Z7275 u116 116),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4807,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5825,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2515 49),Z6504,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3574,(R Z7695 u118 118),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3817,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z969,Z5186,Z969,Z969⟩,⟨Z2025,Z6119,Z2025,Z2025⟩,⟨(R u24 Z2878 24),(R Z6663 u116 116),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u102 (R u70 Z282 70) 102),Z4268,(R u102 (R u70 Z282 70) 102),(R u102 (R u70 Z282 70) 102)⟩,⟨(R u24 Z1197 24),(R (R Z5471 u36 36) u100 100),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨(R u122 Z2178 122),(R Z6227 u118 118),(R u122 Z2178 122),(R u122 Z2178 122)⟩,⟨(R u63 Z3140 63),Z7121,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z512,Z4622,Z512,Z512⟩,⟨Z1468,Z5736,Z1468,Z1468⟩,⟨Z2367,Z6411,Z2367,Z2367⟩,⟨(R u127 Z3299 127),Z7429,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z716,Z4852,Z716,Z716⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5855,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2538 113),Z6539,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3633,Z7741,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3879,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1048,Z5366,Z1048,Z1048⟩,⟨(R u102 Z2071 102),Z6144,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u113 Z2952 113),(R Z6696 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z315 15),Z4422,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u26 Z1289 26),(R (R Z5614 u36 36) u100 100),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2237,Z6260,Z2237,Z2237⟩,⟨Z3201,Z7183,Z3201,Z3201⟩⟩,⟨⟨(R u76 Z599 76),Z4682,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1504,(R (R Z5763 u36 36) u100 100),Z1504,Z1504⟩,⟨(R u102 Z2392 102),(R Z6439 u116 116),(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨Z3412,Z7581,Z3412,Z3412⟩⟩,⟨⟨(R u79 Z747 79),Z4880,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1788 u36 36),Z5960,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2610 49),(R Z6564 u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3670,Z7833,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4018,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1080 24),Z5400,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2113,Z6176,Z2113,Z2113⟩,⟨(R u122 (R Z3016 u90 90) 122),Z6834,(R u122 (R Z3016 u90 90) 122),(R u122 (R Z3016 u90 90) 122)⟩⟩,⟨⟨(R Z375 u6 6),Z4486,(R Z375 u6 6),(R Z375 u6 6)⟩,⟨Z1363,Z5661,Z1363,Z1363⟩,⟨(R u76 Z2275 76),(R Z6284 u116 116),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u127 Z3251 127),Z7240,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u76 Z616 76),Z4728,(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1529,(R (R Z5779 u36 36) u100 100),Z1529,Z1529⟩,⟨Z2477,Z6472,Z2477,Z2477⟩,⟨Z3495,(R Z7641 u118 118),Z3495,Z3495⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z5116,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1897,Z5990,Z1897,Z1897⟩,⟨(R u113 Z2739 113),Z6603,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3773,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u84 Z903 84),Z5165,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z2001,(R Z6023 u118 118),Z2001,Z2001⟩,⟨(R u127 Z2847 127),Z6639,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z213 1),Z4166,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1176 u88 88),Z5451,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2159 u58 58),Z6211,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R Z3093 u58 58),Z7100,(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨Z455,(R (R Z4560 u36 36) u100 100),Z455,Z455⟩,⟨Z1427,(R (R Z5713 u36 36) u100 100),Z1427,Z1427⟩,⟨Z2345,(R Z6338 u116 116),Z2345,Z2345⟩,⟨(R u63 Z3271 63),Z7283,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z690,Z4832,Z690,Z690⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5840,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2526 113),Z6514,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3589,Z7707,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3854,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1010 84),Z5314,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z2030,Z6124,Z2030,Z2030⟩,⟨(R (R Z2909 u88 88) u118 118),Z6674,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u102 (R u70 Z286 70) 102),(R (R Z4276 u36 36) u100 100),(R u102 (R u70 Z286 70) 102),(R u102 (R u70 Z286 70) 102)⟩,⟨(R u24 (R Z1208 u20 20) 24),Z5502,(R u24 (R Z1208 u20 20) 24),(R u24 (R Z1208 u20 20) 24)⟩,⟨Z2184,Z6236,Z2184,Z2184⟩,⟨(R u127 Z3154 127),(R Z7125 u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4638,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1478,Z5741,Z1478,Z1478⟩,⟨(R u102 Z2379 102),Z6418,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨Z3320,Z7445,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z727 15),Z4856,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5859,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2544 49),Z6544,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3641,Z7750,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3885,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1057,Z5371,Z1057,Z1057⟩,⟨Z2083,Z6151,Z2083,Z2083⟩,⟨(R u113 Z2958 113),Z6736,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z331 79),Z4442,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u26 Z1294 26),Z5634,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2242,Z6266,Z2242,Z2242⟩,⟨(R u122 Z3216 122),Z7195,(R u122 Z3216 122),(R u122 Z3216 122)⟩⟩,⟨⟨(R u76 Z603 76),Z4698,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1508,(R (R Z5767 u36 36) u100 100),Z1508,Z1508⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6444 u118 118),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3420,(R Z7595 u118 118),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z751 79),Z4889,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1809,Z5966,Z1809,Z1809⟩,⟨(R u113 Z2635 113),Z6574,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4034,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1089 24),Z5405,(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2130,Z6188,Z2130,Z2130⟩,⟨(R u63 Z3025 63),(R Z6846 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u70 Z392 70),Z4500,(R u70 Z392 70),(R u70 Z392 70)⟩,⟨Z1369,(R (R Z5669 u36 36) u100 100),Z1369,Z1369⟩,⟨(R u76 Z2284 76),Z6298,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u127 Z3255 127),(R Z7245 u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4758 u36 36) u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1536,(R (R Z5783 u36 36) u100 100),Z1536,Z1536⟩,⟨Z2494,Z6479,Z2494,Z2494⟩,⟨Z3505,Z7655,Z3505,Z3505⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z5127,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1923,Z5995,Z1923,Z1923⟩,⟨(R Z2750 u118 118),Z6611,(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3795,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z941 u20 20),Z5173,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2009,Z6104,Z2009,Z2009⟩,⟨Z2855,(R Z6644 u116 116),Z2855,Z2855⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z4176,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1181,Z5461,Z1181,Z1181⟩,⟨Z2169,Z6216,Z2169,Z2169⟩,⟨(R u122 Z3113 122),Z7111,(R u122 Z3113 122),(R u122 Z3113 122)⟩⟩,⟨⟨(R u26 Z478 26),(R (R Z4568 u36 36) u100 100),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u84 (R u76 Z1437 76) 84),Z5725,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨Z2351,(R Z6344 u118 118),Z2351,Z2351⟩,⟨(R u127 Z3291 127),Z7296,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z695 u6 6),Z4838,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨Z1629,Z5845,Z1629,Z1629⟩,⟨(R u113 Z2530 113),(R Z6524 u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3613,(R Z7715 u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3863,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5320,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z2050,Z6130,Z2050,Z2050⟩,⟨(R u49 Z2926 49),(R Z6679 u116 116),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u70 Z290 70),Z4302,(R u70 Z290 70),(R u70 Z290 70)⟩,⟨Z1274,Z5593,Z1274,Z1274⟩,⟨Z2204,Z6246,Z2204,Z2204⟩,⟨(R u127 Z3165 127),(R Z7135 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4654,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1495,Z5746,Z1495,Z1495⟩,⟨(R u102 Z2383 102),Z6424,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3327,(R Z7459 u118 118),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4861 u36 36) u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5867,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u49 Z2551 49),Z6552,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3647,Z7759,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3988,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1070,(R (R Z5377 u36 36) u100 100),Z1070,Z1070⟩,⟨Z2096,(R Z6159 u116 116),Z2096,Z2096⟩,⟨(R u122 Z3002 122),Z6759,(R u122 Z3002 122),(R u122 Z3002 122)⟩⟩,⟨⟨(R u79 Z341 79),Z4464,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u26 Z1302 26),Z5648,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2254,Z6272,Z2254,Z2254⟩,⟨(R u63 Z3237 63),Z7220,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u76 Z607 76),Z4708,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u26 Z1513 26),(R (R Z5771 u36 36) u100 100),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6456,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3456,(R Z7616 u118 118),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z755 79),Z4897,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1815 u100 100),Z5971,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6584,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,Z3696⟩⟩,⟨⟨⟨Z141,Z4126,Z141,Z141⟩,⟨(R u70 Z1108 70),Z5412,(R u70 Z1108 70),(R u70 Z1108 70)⟩,⟨Z2135,Z6195,Z2135,Z2135⟩,⟨(R u127 Z3050 127),(R Z6867 u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4513 u36 36) u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1388,Z5684,Z1388,Z1388⟩,⟨Z2300,Z6310,Z2300,Z2300⟩,⟨(R u127 Z3259 127),Z7252,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4788,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1546,(R (R Z5787 u36 36) u100 100),Z1546,Z1546⟩,⟨Z2502,(R Z6484 u116 116),Z2502,Z2502⟩,⟨Z3524,(R Z7670 u116 116),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z794 79),Z5137,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u102 (R u70 Z1957 70) 102),Z6003,(R u102 (R u70 Z1957 70) 102),(R u102 (R u70 Z1957 70) 102)⟩,⟨(R Z2776 u38 38),(R Z6618 u116 116),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3810,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z951 84),Z5178,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2016,Z6110,Z2016,Z2016⟩,⟨Z2871,Z6655,Z2871,Z2871⟩⟩,⟨⟨(R u70 Z275 70),Z4186,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u24 Z1190 24),(R (R Z5467 u36 36) u100 100),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2173,(R Z6222 u116 116),Z2173,Z2173⟩,⟨(R u63 Z3126 63),(R Z7116 u118 118),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u76 Z496 76),(R (R Z4576 u36 36) u100 100),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1447,Z5729,Z1447,Z1447⟩,⟨Z2358,Z6406,Z2358,Z2358⟩,⟨(R u127 Z3295 127),Z7346,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u70 Z708 70),Z4845,(R u70 Z708 70),(R u70 Z708 70)⟩,⟨(R Z1656 u88 88),Z5851,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2534 113),Z6534,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3618,(R Z7725 u118 118),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3873,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1025,Z5345,Z1025,Z1025⟩,⟨(R u102 Z2059 102),Z6136,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u122 (R u113 Z2940 113) 122),(R Z6684 u118 118),(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨(R u70 Z294 70),(R (R Z4330 u36 36) u100 100),(R u70 Z294 70),(R u70 Z294 70)⟩,⟨(R Z1283 u90 90),Z5604,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2217,Z6252,Z2217,Z2217⟩,⟨Z3197,(R Z7156 u118 118),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z557 79),Z4668,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1500,Z5750,Z1500,Z1500⟩,⟨(R u102 Z2388 102),Z6432,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3357,(R (R Z7486 u116 116) u118 118),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4865 u36 36) u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1762 u100 100),Z5918,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2594,(R Z6559 u116 116),Z2594,Z2594⟩,⟨Z3663,(R Z7780 u118 118),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4006,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1075,(R (R Z5381 u36 36) u100 100),Z1075,Z1075⟩,⟨Z2108,(R Z6164 u118 118),Z2108,Z2108⟩,⟨(R u122 Z3012 122),(R Z6790 u116 116),(R u122 Z3012 122),(R u122 Z3012 122)⟩⟩,⟨⟨Z349,Z4472,Z349,Z349⟩,⟨Z1341,Z5657,Z1341,Z1341⟩,⟨Z2269,Z6278,Z2269,Z2269⟩,⟨(R u63 Z3247 63),(R Z7235 u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u76 Z612 76),Z4720,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R u26 Z1518 26),(R (R Z5775 u36 36) u100 100),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨Z2454,Z6464,Z2454,Z2454⟩,⟨Z3465,Z7634,Z3465,Z3465⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z5092 u36 36) u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1892 u38 38),Z5983,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2706 49),(R Z6592 u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3703⟩⟩,⟨⟨⟨(R (R (R Z167 u12 12) u20 20) u36 36),Z4142,(R (R (R Z167 u12 12) u20 20) u36 36),(R (R (R Z167 u12 12) u20 20) u36 36)⟩,⟨Z1129,(R (R Z5433 u36 36) u100 100),Z1129,Z1129⟩,⟨Z2140,Z6200,Z2140,Z2140⟩,⟨(R u127 Z3061 127),Z7046,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4530,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1393,Z5701,Z1393,Z1393⟩,⟨Z2313,Z6316,Z2313,Z2313⟩,⟨(R u127 Z3263 127),(R Z7263 u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4796,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1551 u90 90),Z5819,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u49 Z2509 49),Z6495,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3546,(R (R Z7685 u116 116) u118 118),Z3546,Z3546⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5146,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 (R u70 Z1965 70) 102),Z6011,(R u102 (R u70 Z1965 70) 102),(R u102 (R u70 Z1965 70) 102)⟩,⟨Z2806,(R Z6623 u118 118),Z2806,Z2806⟩,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3764,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z864,(R (R Z5154 u36 36) u100 100),Z864,Z864⟩,⟨Z1983,(R Z6019 u116 116),Z1983,Z1983⟩,⟨(R u127 Z2840 127),Z6634,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),(R (R Z4152 u36 36) u100 100),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1167,Z5447,Z1167,Z1167⟩,⟨Z2149,Z6207,Z2149,Z2149⟩,⟨Z3088,Z7057,Z3088,Z3088⟩⟩,⟨⟨(R u65 Z449 65),Z4542,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1407 26),(R (R Z5710 u36 36) u100 100),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2342,Z6330,Z2342,Z2342⟩,⟨(R u63 Z3268 63),(R Z7276 u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z671,Z4810,Z671,Z671⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5831,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2518 49),Z6507,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3575,Z7698,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3823,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z998 84),Z5187,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z2027,Z6120,Z2027,Z2027⟩,⟨(R (R Z2906 u116 116) u118 118),(R Z6664 u116 116),(R (R Z2906 u116 116) u118 118),(R (R Z2906 u116 116) u118 118)⟩⟩,⟨⟨(R u102 (R u70 Z283 70) 102),Z4270,(R u102 (R u70 Z283 70) 102),(R u102 (R u70 Z283 70) 102)⟩,⟨(R u24 Z1198 24),(R (R Z5472 u36 36) u100 100),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R u122 Z2179 122),(R Z6228 u118 118),(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R u127 Z3151 127),Z7122,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4626,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1469,Z5737,Z1469,Z1469⟩,⟨(R Z2369 u38 38),Z6412,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3300 127),Z7437,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u70 Z717 70),Z4853,(R u70 Z717 70),(R u70 Z717 70)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5856,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2540 113),Z6540,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3635,Z7743,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3880,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1051,Z5367,Z1051,Z1051⟩,⟨(R u102 Z2072 102),Z6147,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u113 Z2953 113),(R (R Z6702 u116 116) u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4430 u36 36) u100 100),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u26 Z1290 26),(R (R Z5615 u36 36) u100 100),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2238,Z6262,Z2238,Z2238⟩,⟨(R Z3203 u58 58),Z7191,(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨(R u76 Z600 76),Z4688,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u26 Z1505 26),(R (R Z5764 u36 36) u100 100),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u102 Z2394 102),(R Z6440 u116 116),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3413,(R Z7586 u118 118),Z3413,Z3413⟩⟩,⟨⟨(R u79 Z748 79),Z4884,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1789 u36 36),Z5962,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2632 113),Z6570,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4022,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1083,Z5401,Z1083,Z1083⟩,⟨Z2116,Z6182,Z2116,Z2116⟩,⟨(R u122 (R Z3017 u90 90) 122),(R Z6837 u118 118),(R u122 (R Z3017 u90 90) 122),(R u122 (R Z3017 u90 90) 122)⟩⟩,⟨⟨(R u70 Z380 70),Z4490,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1364,Z5662,Z1364,Z1364⟩,⟨(R u76 Z2278 76),(R Z6286 u118 118),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u127 Z3252 127),Z7241,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u76 Z617 76),Z4732,(R u76 Z617 76),(R u76 Z617 76)⟩,⟨Z1530,(R (R Z5780 u36 36) u100 100),Z1530,Z1530⟩,⟨Z2478,Z6474,Z2478,Z2478⟩,⟨Z3496,Z7645,Z3496,Z3496⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z5117 u36 36) u100 100),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1899 102),Z5991,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2743 113),Z6604,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3774,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z915 u90 90),Z5168,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2002,(R Z6024 u118 118),Z2002,Z2002⟩,⟨(R u127 Z2849 127),Z6640,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z4168,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R Z1177 u88 88),(R (R Z5454 u36 36) u100 100),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u122 Z2165 122),Z6212,(R u122 Z2165 122),(R u122 Z2165 122)⟩,⟨(R Z3094 u58 58),Z7108,(R Z3094 u58 58),(R Z3094 u58 58)⟩⟩,⟨⟨Z459,(R (R Z4562 u36 36) u100 100),Z459,Z459⟩,⟨(R u84 (R u76 Z1428 76) 84),(R (R Z5714 u36 36) u100 100),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2347,(R Z6340 u116 116),Z2347,Z2347⟩,⟨(R u63 Z3272 63),(R Z7284 u116 116),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z692 u6 6),Z4834,(R Z692 u6 6),(R Z692 u6 6)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5842,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2527 113),Z6515,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3591,Z7712,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3858,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R u84 Z1017 84) u88 88),Z5315,(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨Z2038,Z6126,Z2038,Z2038⟩,⟨(R (R Z2910 u88 88) u116 116),Z6675,(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨(R u70 Z287 70),Z4296,(R u70 Z287 70),(R u70 Z287 70)⟩,⟨Z1235,Z5503,Z1235,Z1235⟩,⟨Z2189,Z6242,Z2189,Z2189⟩,⟨(R u127 Z3162 127),(R Z7126 u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4646,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1480,Z5743,Z1480,Z1480⟩,⟨Z2380,Z6420,Z2380,Z2380⟩,⟨Z3322,Z7446,Z3322,Z3322⟩⟩,⟨⟨(R u15 Z730 15),Z4857,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5861,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2545 49),Z6547,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3642,(R Z7751 u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3886,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1058,(R (R Z5374 u36 36) u100 100),Z1058,Z1058⟩,⟨Z2084,Z6154,Z2084,Z2084⟩,⟨(R u122 Z2992 122),Z6737,(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨(R u79 Z334 79),Z4456,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u26 Z1296 26),Z5638,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2243,Z6267,Z2243,Z2243⟩,⟨(R u122 Z3222 122),Z7197,(R u122 Z3222 122),(R u122 Z3222 122)⟩⟩,⟨⟨(R u76 Z604 76),Z4700,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1510,(R (R Z5768 u36 36) u100 100),Z1510,Z1510⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6452,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3451,Z7607,Z3451,Z3451⟩⟩,⟨⟨(R u79 Z752 79),Z4890,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1812 u100 100),Z5967,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2636 113),Z6575,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4038,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z1091 24),Z5406,(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2131,Z6190,Z2131,Z2131⟩,⟨(R u63 Z3037 63),(R Z6860 u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u70 Z394 70),Z4502,(R u70 Z394 70),(R u70 Z394 70)⟩,⟨Z1371,(R (R Z5670 u36 36) u100 100),Z1371,Z1371⟩,⟨(R u76 Z2287 76),Z6302,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u127 Z3256 127),(R Z7246 u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4760,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1540,(R (R Z5784 u36 36) u100 100),Z1540,Z1540⟩,⟨Z2495,Z6480,Z2495,Z2495⟩,⟨Z3506,Z7662,Z3506,Z3506⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R Z5128 u36 36) u100 100),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u102 Z1951 102),Z5996,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2768,Z6612,Z2768,Z2768⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3797,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z948 84),Z5174,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2010,Z6106,Z2010,Z2010⟩,⟨Z2859,(R Z6646 u118 118),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z232 65),Z4178,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1184 24),Z5462,(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨(R u122 Z2170 122),Z6218,(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨(R Z3122 u116 116),Z7113,(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R Z481 u12 12),(R (R Z4570 u36 36) u100 100),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u84 Z1438 84),Z5726,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2352,Z6402,Z2352,Z2352⟩,⟨(R u127 Z3292 127),Z7321,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z697 u6 6),(R (R Z4839 u36 36) u100 100),(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R Z1653 u88 88),Z5846,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2531 113),(R Z6526 u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3614,(R Z7716 u118 118),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3864,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R u84 Z1021 84) u88 88) u116 116),Z5324,(R (R (R u84 Z1021 84) u88 88) u116 116),(R (R (R u84 Z1021 84) u88 88) u116 116)⟩,⟨(R (R Z2051 u36 36) u38 38),Z6131,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u49 Z2929 49),(R Z6680 u116 116),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u102 (R u70 Z291 70) 102),Z4306,(R u102 (R u70 Z291 70) 102),(R u102 (R u70 Z291 70) 102)⟩,⟨Z1277,(R (R Z5598 u36 36) u100 100),Z1277,Z1277⟩,⟨Z2209,Z6248,Z2209,Z2209⟩,⟨(R u127 Z3166 127),(R Z7143 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4656,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1496,Z5747,Z1496,Z1496⟩,⟨Z2384,Z6428,Z2384,Z2384⟩,⟨Z3328,(R Z7471 u116 116),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4862 u36 36) u100 100),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5870,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u122 (R u113 Z2575 113) 122),Z6555,(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩,⟨Z3649,(R (R Z7766 u116 116) u118 118),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3992,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1071,(R (R Z5378 u36 36) u100 100),Z1071,Z1071⟩,⟨Z2104,(R Z6160 u116 116),Z2104,Z2104⟩,⟨(R u122 Z3003 122),(R Z6761 u116 116),(R u122 Z3003 122),(R u122 Z3003 122)⟩⟩,⟨⟨(R u79 Z343 79),Z4466,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u26 Z1305 26),Z5650,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R (R Z2264 u12 12) u36 36),Z6274,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R u63 Z3238 63),Z7227,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u76 Z609 76),Z4710,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1514,(R (R Z5772 u36 36) u100 100),Z1514,Z1514⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6459,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3458,Z7618,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z757 79),Z4900,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1817,Z5978,Z1817,Z1817⟩,⟨(R (R Z2671 u20 20) u36 36),Z6587,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,Z3697⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4128,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u70 Z1110 70),Z5413,(R u70 Z1110 70),(R u70 Z1110 70)⟩,⟨Z2136,Z6196,Z2136,Z2136⟩,⟨(R u127 Z3051 127),Z7041,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4514 u36 36) u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1389,Z5689,Z1389,Z1389⟩,⟨Z2302,Z6311,Z2302,Z2302⟩,⟨(R u127 Z3260 127),(R Z7254 u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4789 u36 36) u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1547 u90 90),(R (R Z5788 u36 36) u100 100),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2503,(R Z6487 u118 118),Z2503,Z2503⟩,⟨Z3525,(R Z7671 u118 118),Z3525,Z3525⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5138 u36 36) u100 100),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 (R u70 Z1959 70) 102),Z6007,(R u102 (R u70 Z1959 70) 102),(R u102 (R u70 Z1959 70) 102)⟩,⟨(R Z2777 u38 38),(R Z6619 u116 116),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3811,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z952 84),Z5179,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2019,Z6111,Z2019,Z2019⟩,⟨(R u24 Z2872 24),Z6656,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u70 Z276 70),Z4188,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u24 Z1191 24),(R (R Z5468 u36 36) u100 100),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R u122 Z2174 122),(R Z6223 u116 116),(R u122 Z2174 122),(R u122 Z2174 122)⟩,⟨(R u63 Z3127 63),Z7118,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u76 Z498 76),(R (R Z4580 u36 36) u100 100),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1452,Z5732,Z1452,Z1452⟩,⟨Z2360,Z6407,Z2360,Z2360⟩,⟨(R u127 Z3296 127),(R Z7351 u118 118),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u70 Z711 70),Z4846,(R u70 Z711 70),(R u70 Z711 70)⟩,⟨(R Z1657 u88 88),Z5852,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2535 113),Z6535,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3619,(R Z7728 u118 118),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3874,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1026,(R (R Z5353 u36 36) u100 100),Z1026,Z1026⟩,⟨(R u102 Z2060 102),Z6139,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u122 (R u113 Z2943 113) 122),(R Z6691 u116 116),(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨Z300,(R (R Z4332 u36 36) u100 100),Z300,Z300⟩,⟨(R Z1285 u90 90),Z5607,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2218,Z6254,Z2218,Z2218⟩,⟨(R Z3198 u58 58),(R (R Z7170 u116 116) u118 118),(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨(R u76 Z593 76),Z4670,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u26 Z1501 26),Z5751,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u102 Z2389 102),Z6434,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3359,Z7567,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4866 u36 36) u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1765,(R Z5942 u116 116),Z1765,Z1765⟩,⟨(R u49 Z2596 49),(R Z6560 u116 116),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3665,(R Z7800 u116 116),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4008,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1076,Z5397,Z1076,Z1076⟩,⟨Z2109,Z6170,Z2109,Z2109⟩,⟨(R u122 (R Z3013 u90 90) 122),(R Z6791 u118 118),(R u122 (R Z3013 u90 90) 122),(R u122 (R Z3013 u90 90) 122)⟩⟩,⟨⟨Z353,(R (R Z4474 u36 36) u100 100),Z353,Z353⟩,⟨Z1343,Z5658,Z1343,Z1343⟩,⟨Z2271,Z6280,Z2271,Z2271⟩,⟨(R u127 Z3248 127),(R Z7236 u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u76 Z613 76),Z4722,(R u76 Z613 76),(R u76 Z613 76)⟩,⟨(R u26 Z1519 26),(R (R Z5776 u36 36) u100 100),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z2465,Z6467,Z2465,Z2465⟩,⟨Z3488,Z7636,Z3488,Z3488⟩⟩,⟨⟨(R u15 Z766 15),Z5094,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1893 u38 38),Z5984,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2707 49),(R Z6594 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3704⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4144,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u24 Z1130 24),Z5436,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2141,Z6202,Z2141,Z2141⟩,⟨(R u127 Z3062 127),Z7048,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4532,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1394,Z5702,Z1394,Z1394⟩,⟨Z2318,Z6319,Z2318,Z2318⟩,⟨Z3264,Z7267,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z657 79),Z4797,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1552 u90 90),Z5822,(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u49 Z2510 49),Z6496,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3563,Z7690,Z3563,Z3563⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z5147,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u102 (R u70 Z1968 70) 102),Z6012,(R u102 (R u70 Z1968 70) 102),(R u102 (R u70 Z1968 70) 102)⟩,⟨(R u63 Z2814 63),(R Z6624 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3760⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27125 ok27125)
